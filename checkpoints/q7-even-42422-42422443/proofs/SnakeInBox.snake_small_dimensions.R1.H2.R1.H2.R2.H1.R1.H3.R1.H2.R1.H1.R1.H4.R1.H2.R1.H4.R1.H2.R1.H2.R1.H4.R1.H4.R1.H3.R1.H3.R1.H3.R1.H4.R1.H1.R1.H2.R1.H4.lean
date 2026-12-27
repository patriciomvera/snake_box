import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s18720 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 7600896322462261133356) (lf 548869) (lf 548869)) (node (lf 3959808043) (lf 6936669403027247153164) (lf 3959808043) (lf 3959808043)) (lf 123709085556937) (lf 2072701)) (node (node (lf 13624369291) (lf 8486511179185817124916) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 8117288049742616723476) (lf 1482805) (lf 1482805)) (lf 104576584816600607743361050) (lf 3309863)) (node (node (lf 10256632912558071889926) (lf 1144016568390189114) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 68723570745373) (lf 990879885126254624) (lf 68723570745373) (lf 68723570745373)) (lf 15839592612) (lf 3539307)) (node (node (lf 1237135) (lf 1144031961552978006) (lf 1237135) (lf 1237135)) (lf 15638012103) (lf 8523735119) (lf 918828887084204060))) (node (node (node (lf 1335443) (lf 981879284820557868) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 747674508118507532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14698569923) (lf 8523817073)) (node (node (lf 13892722831) (lf 8265069186607118663734) (lf 13892722831) (lf 13892722831)) (node (lf 34638441930791) (lf 8560280123490093989908) (lf 34638441930791) (lf 34638441930791)) (lf 68725718491165) (lf 3391803)) (node (node (lf 5972893719) (lf 8486511192379956658252) (lf 5972893719) (lf 5972893719)) (node (lf 12685090977) (lf 7969840213335401267248) (lf 12685090977) (lf 12685090977)) (lf 1108016365787996326) (lf 3441021)) (node (node (lf 801734203301724323) (lf 1035951067651424352) (lf 801734203301724323) (lf 801734203301724323)) (lf 1679437) (lf 974965) (lf 100063074762780))) (node (node (node (lf 1171591) (lf 8264961095818015064110) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 8117504218126684389388) (lf 97318524510351) (lf 97318524510351)) (lf 48934106488855) (lf 3260681)) (node (node (lf 11879456911) (lf 1135007169977974838) (lf 11879456911) (lf 11879456911)) (node (lf 31339772813337) (lf 720660606935629850) (lf 31339772813337) (lf 31339772813337)) (lf 1843407) (lf 3457357)) (node (node (lf 50031738724379) (lf 981897975981359182) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459205866317692932) (lf 1044956066809086014) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 109412288176133264657432618) (lf 94566053412869)) (node (node (lf 100617059360931) (lf 139646433427568) (lf 100617059360931) (lf 100617059360931)) (lf 130306155323533) (lf 137455463973042) (lf 113257751363612))) (node (node (node (lf 1253521) (lf 1144009971320356910) (lf 1253521) (lf 1253521)) (node (lf 11879702697) (lf 6493947549655459119124) (lf 11879702697) (lf 11879702697)) (lf 9076770979996205891734) (lf 3326229)) (node (node (lf 10403111059) (lf 8265123232001670463546) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648923) (lf 972862187813453850) (lf 103916399648923) (lf 103916399648923)) (lf 6510321745) (lf 3391835)) (node (node (lf 33537319477269) (lf 9372081009808703979598) (lf 33537319477269) (lf 33537319477269)) (lf 8486466154191170060422) (lf 8389501005) (lf 9060679792)) (node (node (lf 3825606697) (lf 6493920523659648335884) (lf 3825606697) (lf 3825606697)) (lf 14027448463) (lf 17114783927) (lf 8053981212)))) (node (node (node (node (lf 155659) (lf 9371783753541599313964) (lf 155659) (lf 155659)) (node (lf 12550774955) (lf 8117261023746805940236) (lf 12550774955) (lf 12550774955)) (lf 941365585509941392) (lf 139104127525053)) (node (node (lf 81000833945388945089052676) (lf 9371954894725486215220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025196665124454420) (lf 8117360107336654782484) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 121510733439131) (lf 3440943)) (node (node (lf 10256777044238822162438) (lf 927853680941187148) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 139100906021045) (lf 8117540257918819696672) (lf 139100906021045) (lf 139100906021045)) (lf 57731273252903) (lf 3359091)) (node (node (lf 10625756950164750401552) (lf 1008926171352268890) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 14564335817) (lf 16040911055) (lf 1008900880973791260))) (node (node (node (lf 106501) (lf 1008900882047959084) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 7969786150348663422988) (lf 97318390243469) (lf 97318390243469)) (lf 14564352149) (lf 8389599329)) (node (node (lf 1187857) (lf 8486466144289054965814) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 720658407912374294) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101305037) (lf 3522875)) (node (node (lf 5972959257) (lf 9371954907919625748556) (lf 5972959257) (lf 5972959257)) (node (lf 12617973920) (lf 7969876242132420296752) (lf 12617973920) (lf 12617973920)) (lf 62129454243881) (lf 3359103)) (node (node (lf 10773132748219717271556) (lf 1135030259722092640) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 100344237589254090412032012) (lf 958515) (lf 102262634922012))) (node (node (node (lf 204817) (lf 8265069182209072152622) (lf 204817) (lf 204817)) (node (lf 131403384938639) (lf 666610814337318926) (lf 131403384938639) (lf 131403384938639)) (lf 14564384967) (lf 3244301)) (node (node (lf 14026940557) (lf 8265060181606887161914) (lf 14026940557) (lf 14026940557)) (node (lf 12416639145) (lf 8560009910810986151962) (lf 12416639145) (lf 12416639145)) (lf 17114554575) (lf 3457359)) (node (node (lf 981886983751221386) (lf 8486511193479468286030) (lf 981886983751221386) (lf 981886983751221386)) (lf 13758963909) (lf 1941675) (lf 117656804786262)) (node (node (lf 8486285992611741450374) (lf 720652912837263372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8707854109071898132676) (lf 2023543) (lf 117655797940252))) (node (node (node (lf 1646745) (lf 8264961099116549947444) (lf 1646745) (lf 1646745)) (node (lf 3959857203) (lf 7674539170375017906196) (lf 3959857203) (lf 3959857203)) (lf 12691900403601495359512) (lf 3277079)) (node (node (lf 14161240211) (lf 8486511182484352008250) (lf 14161240211) (lf 14161240211)) (node (lf 9224218816401005428890) (lf 747685503234785312) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332287299617) (lf 3539291)) (node (node (lf 51131384602653) (lf 9371927891819419615318) (lf 51131384602653) (lf 51131384602653)) (lf 4899528773) (lf 1941709) (lf 138547525812336)) (node (node (lf 11879653543) (lf 7674512144379207122956) (lf 11879653543) (lf 11879653543)) (lf 131405532684431) (lf 8121032793) (lf 139646433427484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371873825534146887724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 6789122472035066576908) (lf 11745452171) (lf 11745452171)) (lf 6107619411) (lf 1139548160517701820)) (node (node (lf 7527046280383705464964) (lf 1135006070466281524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916265447573) (lf 846758097967349780) (lf 103916265447573) (lf 103916265447573)) (lf 68725987057755) (lf 3178801)) (node (node (lf 14429642899) (lf 8265105227498765598796) (lf 14429642899) (lf 14429642899)) (node (lf 16980091053) (lf 6936768496512700645414) (lf 16980091053) (lf 16980091053)) (lf 131407277777095) (lf 3506547)) (node (node (lf 1319065) (lf 1035947769116541018) (lf 1319065) (lf 1319065)) (lf 5167996995) (lf 16040714415) (lf 1008901980485435420))) (node (node (node (lf 1155205) (lf 1035922480349102124) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488486540) (lf 8117396131735627300876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14564237461) (lf 3260675)) (node (node (lf 5435957263) (lf 8486511180285328752694) (lf 5435957263) (lf 5435957263)) (node (lf 135801968320663) (lf 8560081966206000955414) (lf 135801968320663) (lf 135801968320663)) (lf 1135030266232520908) (lf 3178821)) (node (node (lf 14563877015) (lf 1135019264605880396) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 7969930289725995352120) (lf 4765294659) (lf 4765294659)) (lf 893003) (lf 3473791)) (node (node (lf 12148121765) (lf 9372081019704308629600) (lf 12148121765) (lf 12148121765)) (lf 100344827939109294114897932) (lf 811091) (lf 1008918473160097820))) (node (node (node (lf 598057) (lf 9298122879135705120814) (lf 598057) (lf 598057)) (node (lf 1071953480082833550) (lf 720654009865863182) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 119311441649815) (lf 3211535)) (node (node (lf 1204243) (lf 927843785336537146) (lf 1204243) (lf 1204243)) (node (lf 34638710399003) (lf 8117360110635189665818) (lf 34638710399003) (lf 34638710399003)) (lf 1761487) (lf 3473751)) (node (node (lf 51129505521691) (lf 9371954909019137376334) (lf 51129505521691) (lf 51129505521691)) (lf 98530627489893313900199942) (lf 2056395) (lf 123153356161029)) (node (node (lf 1384489) (lf 1130506872374657072) (lf 1384489) (lf 1384489)) (lf 8707854109071898083468) (lf 8121147447) (lf 1135026961187029020))) (node (node (node (lf 1812045835) (lf 9371783757939645825076) (lf 1812045835) (lf 1812045835)) (node (lf 12148170915) (lf 6125039689778361270292) (lf 12148170915) (lf 12148170915)) (lf 14564384921) (lf 3178785)) (node (node (lf 29139004497941) (lf 9371954898024021098554) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 8560081971703559094304) (lf 33539064504349) (lf 33539064504349)) (lf 15101272273) (lf 3424615)) (node (node (lf 51131384569869) (lf 9298167937122211463254) (lf 51131384569869) (lf 51131384569869)) (lf 5436416069) (lf 15906480301) (lf 138547525812344)) (node (node (lf 12416524453) (lf 6124994649384040972300) (lf 12416524453) (lf 12416524453)) (lf 62127843434573) (lf 1024123) (lf 6862999537914772619308)))) (node (node (node (node (lf 1204359) (lf 9298122878036193493036) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 7969714092754625363980) (lf 1417261) (lf 1417261)) (lf 1728707) (lf 140204511772910)) (node (node (lf 9961593089371192508422) (lf 9372080995515052818484) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 846777897163571348) (lf 972858889278570516) (lf 846777897163571348) (lf 846777897163571348)) (lf 68725718605853) (lf 3506487)) (node (node (lf 1253401) (lf 8265123241897275113548) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 846773491130138672) (lf 69823216705591) (lf 69823216705591)) (lf 128108608413863) (lf 3219847)) (node (node (lf 11208532131) (lf 1135026961187274842) (lf 11208532131) (lf 11208532131)) (lf 13758980291) (lf 7584161873) (lf 98963563118620))) (node (node (node (lf 122887) (lf 1135001672419835948) (lf 122887) (lf 122887)) (node (lf 34637904994319) (lf 936825693676224524) (lf 34637904994319) (lf 34637904994319)) (lf 118761350267028) (lf 3383707)) (node (node (lf 3288604689) (lf 9371954895824997842998) (lf 3288604689) (lf 3288604689)) (node (lf 1107986675685179542) (lf 6125039693076896153626) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 15101255887) (lf 3162439)) (node (node (lf 12416458905) (lf 963883578008715342) (lf 12416458905) (lf 12416458905)) (node (lf 14161600707) (lf 990899676335603774) (lf 14161600707) (lf 14161600707)) (lf 909355) (lf 9060614172)) (node (node (lf 88858040197222780681601030) (lf 1135033558257041510) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 121510062301381) (lf 2023635) (lf 1144026463994478620))) (node (node (node (lf 1384583) (lf 9298167915131978907694) (lf 1384583) (lf 1384583)) (node (lf 26941189365777) (lf 972855590743687182) (lf 26941189365777) (lf 26941189365777)) (lf 16577650887) (lf 3195157)) (node (node (lf 10134659219) (lf 963872582355566650) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 846761396502233114) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1843297) (lf 3227993)) (node (node (lf 33537051025421) (lf 1135020364117442638) (lf 33537051025421) (lf 33537051025421)) (lf 127008023060679) (lf 1941613) (lf 1135030260460388448)) (node (node (lf 7046766631) (lf 8117206980551277395980) (lf 7046766631) (lf 7046766631)) (lf 12322920480632667160590) (lf 7986798647) (lf 1135030259721961500))) (node (node (node (lf 11476770955) (lf 927840487338524724) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 720657308400746516) (lf 12282388627) (lf 12282388627)) (lf 51133398212635) (lf 3260709)) (node (node (lf 99516071190675) (lf 102262635364410) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860061) (lf 8117414157129253093408) (lf 68723570860061) (lf 68723570860061)) (lf 843875) (lf 3391851)) (node (node (lf 1319063) (lf 117655798153302) (lf 1319063) (lf 1319063)) (lf 7047159881) (lf 7584211023) (lf 1144052852743716988)) (node (node (lf 15637881001) (lf 5903651734897633214476) (lf 15637881001) (lf 15637881001)) (lf 62127843434513) (lf 2072827) (lf 9297969755648862617644))))) (node (node (node (node (node (lf 90119) (lf 837764096207568940) (lf 90119) (lf 90119)) (node (lf 3959775243) (lf 693631312589963276) (lf 3959775243) (lf 3959775243)) (lf 123709085556881) (lf 8389566573)) (node (node (lf 7453250302387237781643) (lf 1008905280094470196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 8560009907512451268628) (lf 31339638464533) (lf 31339638464533)) (lf 12765696388194831515674) (lf 3375405)) (node (node (lf 10256777027746147745798) (lf 9372080998813587701818) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685107381) (lf 7969930276531855818784) (lf 12685107381) (lf 12685107381)) (lf 15570862244) (lf 3285391)) (node (node (lf 87971266216078) (lf 9372081014206750490710) (lf 87971266216078) (lf 87971266216078)) (lf 14027399365) (lf 8523735087) (lf 927836086473162780))) (node (node (node (lf 1597587) (lf 9298140892434703007788) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 7969741114352389636108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14698569875) (lf 8523817057)) (node (node (lf 11745222795) (lf 8486430115492035936310) (lf 11745222795) (lf 11745222795)) (node (lf 34638441930775) (lf 6125012669280108625942) (lf 34638441930775) (lf 34638441930775)) (lf 14832853197) (lf 3440955)) (node (node (lf 2214797333) (lf 1008918474234003532) (lf 2214797333) (lf 2214797333)) (node (lf 12685025441) (lf 8117414165925346115632) (lf 12685025441) (lf 12685025441)) (lf 1108016365720617126) (lf 3473789)) (node (node (lf 1351717) (lf 9298194964217533874272) (lf 1351717) (lf 1351717)) (lf 44535388872717) (lf 1007733) (lf 100063611633692))) (node (node (node (lf 1237127) (lf 819750797746552878) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 8560226075896518934540) (lf 97318524477583) (lf 97318524477583)) (lf 12618104419557713788998) (lf 3293449)) (node (node (lf 14026940559) (lf 1144014369366933558) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136309) (lf 7674566195271317061658) (lf 66524279136309) (lf 66524279136309)) (lf 2089185) (lf 3490125)) (node (node (lf 12550627475) (lf 981897976518230094) (lf 12550627475) (lf 12550627475)) (node (lf 1459208065542299652) (lf 8117540284307098763344) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1958125) (lf 100064618741814)) (node (node (lf 127005338427555) (lf 1144052852273938544) (lf 127005338427555) (lf 127005338427555)) (lf 121509793800333) (lf 8389599349) (lf 981902372551442460))) (node (node (node (lf 1384593) (lf 1135002771931463726) (lf 1384593) (lf 1384593)) (node (lf 797232803100295312) (lf 6789095454835348815892) (lf 797232803100295312) (lf 797232803100295312)) (lf 1777753) (lf 3162391)) (node (node (lf 12013723795) (lf 981886980865081402) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486450858) (lf 990876586591371290) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 53332555735073) (lf 3440987)) (node (node (lf 51129505521685) (lf 8265123247394833252438) (lf 51129505521685) (lf 51129505521685)) (lf 8486466157489772093574) (lf 8389500973) (lf 138546787516421)) (node (node (lf 7046832169) (lf 6789068428839538032652) (lf 7046832169) (lf 7046832169)) (lf 131405666967695) (lf 16577781975) (lf 138546787516444)))) (node (node (node (node (lf 286731) (lf 8265060173910305767468) (lf 286731) (lf 286731)) (node (lf 11611234443) (lf 8559982881516640485388) (lf 11611234443) (lf 11611234443)) (lf 1008921229322190992) (lf 139105000063196)) (node (node (lf 81000834017446539126980612) (lf 1035926877858742324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 8560081965106489327636) (lf 101716973740197) (lf 101716973740197)) (lf 9224362949183415074970) (lf 3457327)) (node (node (lf 10268893331) (lf 927853681478058060) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021037) (lf 8560280130087163756576) (lf 139100906021037) (lf 139100906021037)) (lf 108203214782563847118798918) (lf 3391859)) (node (node (lf 1297089471455658008) (lf 9298167939321234718810) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 15638077641) (lf 16040911023) (lf 94565516541980))) (node (node (node (lf 172037) (lf 1008900882584829996) (lf 172037) (lf 172037)) (node (lf 103915728511117) (lf 8117360102938608271372) (lf 103915728511117) (lf 103915728511117)) (lf 14832787605) (lf 8389533793)) (node (node (lf 1140973581) (lf 963870383869182006) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 8117288050842128351254) (lf 101717107859607) (lf 101717107859607)) (lf 16980386013) (lf 3350935)) (node (node (lf 10268893333) (lf 112158240014412) (lf 10268893333) (lf 10268893333)) (node (lf 12617908384) (lf 8117504237917893689392) (lf 12617908384) (lf 12617908384)) (lf 128108541313192) (lf 3383707)) (node (node (lf 11342749859) (lf 1144037459111051360) (lf 11342749859) (lf 11342749859)) (lf 100344827885064449117683724) (lf 974947) (lf 1144016568389681180))) (node (node (node (lf 335889) (lf 927837188803641390) (lf 335889) (lf 335889)) (node (lf 792729753094504590) (lf 8117234003248553295886) (lf 792729753094504590) (lf 792729753094504590)) (lf 16577667287) (lf 3260685)) (node (node (lf 14027071633) (lf 918836586081779770) (lf 14027071633) (lf 14027071633)) (node (lf 12416639129) (lf 747682204699901978) (lf 12416639129) (lf 12416639129)) (lf 1794255) (lf 3490127)) (node (node (lf 18143888236565) (lf 1008919573745631310) (lf 18143888236565) (lf 18143888236565)) (lf 1679557) (lf 2056431) (lf 119855828041818)) (node (node (lf 8486322021408760414342) (lf 972854491970469900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8117504253868195217548) (lf 8523817079) (lf 1008926169741606940))) (node (node (node (lf 1646761) (lf 8264979113515059462196) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 7969687075554907602964) (lf 3959873587) (lf 3959873587)) (lf 103972048137830297584074776) (lf 3293463)) (node (node (lf 7748434236364146507923) (lf 1008908578629353530) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 6936768493214165762080) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6510288929) (lf 3318163)) (node (node (lf 33537050976269) (lf 8486511197877514797142) (lf 33537050976269) (lf 33537050976269)) (lf 5436416071) (lf 1941677) (lf 139646903238768)) (node (node (lf 12416524455) (lf 7969660049559096819724) (lf 12416524455) (lf 12416524455)) (lf 8781587041621250719886) (lf 8121032761) (lf 1144052852273938460)))) (node (node (node (node (lf 1138821) (lf 8265105209906579554348) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 6936696424625011425292) (lf 12550758563) (lf 12550758563)) (lf 5839151171) (lf 2089087)) (node (node (lf 918828891447050372) (lf 1144013269855240244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 8117414150532183326740) (lf 101716973625493) (lf 101716973625493)) (lf 53332555816989) (lf 3309873)) (node (node (lf 118209782145171) (lf 963882477960216652) (lf 118209782145171) (lf 118209782145171)) (node (lf 139100905971885) (lf 846767993571999782) (lf 139100905971885) (lf 139100905971885)) (lf 131407277777063) (lf 3252619)) (node (node (lf 1319057) (lf 119854821408858) (lf 1319057) (lf 1319057)) (lf 6107537483) (lf 7584211025) (lf 95665028186140))) (node (node (node (lf 1220741) (lf 94566053969964) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 846753699920838668) (lf 1433647) (lf 1433647)) (lf 14832672917) (lf 3416479)) (node (node (lf 2214731789) (lf 1008906379606097974) (lf 2214731789) (lf 2214731789)) (node (lf 828762948696850582) (lf 972859988790198294) (lf 828762948696850582) (lf 828762948696850582)) (lf 15101288655) (lf 3195205)) (node (node (lf 10805780629) (lf 1144026463994839116) (lf 10805780629) (lf 10805780629)) (node (lf 97322144410151951708749891) (lf 8117504242315940200504) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 892971) (lf 3506559)) (node (node (lf 6641602578041397330052) (lf 126451891175526) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912724082829) (lf 811059) (lf 112157702848540))) (node (node (node (lf 79791760605869320014184452) (lf 9371909855430677545006) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071952929991475342) (lf 8117288046444081840142) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 135804250415255) (lf 3244303)) (node (node (lf 1543675923) (lf 927843785873408058) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115755) (lf 8560081968405024210970) (lf 34638576115755) (lf 34638576115755)) (lf 2089175) (lf 3490135)) (node (node (lf 15944730714125) (lf 1035941171509903438) (lf 15944730714125) (lf 15944730714125)) (lf 98531217785703672605851654) (lf 2056363) (lf 123154228772960)) (node (node (lf 2751782949) (lf 5460875833932270125068) (lf 2751782949) (lf 2751782949)) (lf 1695823) (lf 8523800663) (lf 1035951066443415580))) (node (node (node (lf 1812062219) (lf 918833287546896436) (lf 1812062219) (lf 1812062219)) (node (lf 12148170899) (lf 6493974571253223391252) (lf 12148170899) (lf 12148170899)) (lf 123709622509721) (lf 3211553)) (node (node (lf 83417800140907063963435012) (lf 1035930176393625658) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860085) (lf 7674674284960909033504) (lf 68723570860085) (lf 68723570860085)) (lf 15101272225) (lf 3457383)) (node (node (lf 85837127663781805736280076) (lf 9371954913417183887446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5973286981) (lf 1957999) (lf 139646903238776)) (node (node (lf 15637749925) (lf 675616914080448524) (lf 15637749925) (lf 15637749925)) (lf 44535523155985) (lf 1040507) (lf 8264952087519248678956)))) (node (node (node (node (lf 1204363) (lf 9371909854331165917228) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 8117288045344570212364) (lf 26941055082509) (lf 26941055082509)) (lf 1728659) (lf 8523849849)) (node (node (lf 81605370723237347941498886) (lf 8264979114614571089974) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 828761849185206420) (lf 990873288056487956) (lf 828761849185206420) (lf 828761849185206420)) (lf 68725987057741) (lf 3522871)) (node (node (lf 1677910037) (lf 981896876469731404) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 7231970450385677025328) (lf 69823216705583) (lf 69823216705583)) (lf 131407143297191) (lf 3375485)) (node (node (lf 12013838499) (lf 1144034160576233562) (lf 12013838499) (lf 12013838499)) (lf 14698520779) (lf 7584161841) (lf 918834384642424860))) (node (node (node (lf 188423) (lf 1144008871808794668) (lf 188423) (lf 188423)) (node (lf 34637770711055) (lf 972854491232059404) (lf 34637770711055) (lf 34637770711055)) (lf 120960373522580) (lf 3178761)) (node (node (lf 5436088337) (lf 100063612108854) (lf 5436088337) (lf 5436088337)) (node (lf 1107986125593821334) (lf 6493974574551758274586) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 17114603735) (lf 3342663)) (node (node (lf 14563942553) (lf 9298122896727891165262) (lf 14563942553) (lf 14563942553)) (node (lf 945866985711370435) (lf 972891874627551294) (lf 945866985711370435) (lf 945866985711370435)) (lf 811083) (lf 9060679708)) (node (node (lf 88859811120682653817520134) (lf 1144040757646000230) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 114912724033677) (lf 2023603) (lf 981897974504865820))) (node (node (node (lf 1646727) (lf 9371954891426951331886) (lf 1646727) (lf 1646727)) (node (lf 62125695688749) (lf 8117243013746342936596) (lf 62125695688749) (lf 62125695688749)) (lf 14430036119) (lf 3227925)) (node (node (lf 10403094675) (lf 963872582892437562) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 8117414153830718210074) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 53332555800657) (lf 3277145)) (node (node (lf 51129237069837) (lf 1144027563506401358) (lf 51129237069837) (lf 51129237069837)) (lf 118211393151171) (lf 8389533805) (lf 1144037459715145824)) (node (node (lf 3288670245) (lf 5682263784414951669772) (lf 3288670245) (lf 3288670245)) (lf 114912858300559) (lf 7986667575) (lf 1144037459110920220))) (node (node (node (lf 13624254603) (lf 981883682330198068) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 7305631310497920057364) (lf 12550824099) (lf 12550824099)) (lf 12765696388745191374922) (lf 3162407)) (node (node (lf 12147925139) (lf 1135009369001164858) (lf 12147925139) (lf 12147925139)) (node (lf 33538661785629) (lf 891800691847708704) (lf 33538661785629) (lf 33538661785629)) (lf 15906709669) (lf 3441003)) (node (node (lf 1319055) (lf 1135024762163953750) (lf 1319055) (lf 1319055)) (lf 13490512069) (lf 7584210991) (lf 1144052852877934716)) (node (node (lf 1400875) (lf 6125012663782550487052) (lf 1400875) (lf 1400875)) (lf 62128917192781) (lf 2089211) (lf 9371756731943835041836))))) (node (node (node (node (node (lf 155655) (lf 837764096744439852) (lf 155655) (lf 155655)) (node (lf 11745468587) (lf 7674539165976971395084) (lf 11745468587) (lf 11745468587)) (lf 1008921229322191048) (lf 8389566557)) (node (node (lf 42334217805837) (lf 1008905280631341108) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 6936768486617095995412) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14832853195) (lf 3457325)) (node (node (lf 84023517546404981246148614) (lf 8043708269816829296716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107373) (lf 8117504229121800667168) (lf 12685107373) (lf 12685107373)) (lf 15839297700) (lf 3375473)) (node (node (lf 53328528777233) (lf 8486511200076538052698) (lf 53328528777233) (lf 53328528777233)) (lf 14564270277) (lf 7449731119) (lf 963864884028997660))) (node (node (node (lf 1597603) (lf 9371927868729675431980) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 6936768482219049484300) (lf 95119232770189) (lf 95119232770189)) (lf 14832836819) (lf 8523751521)) (node (node (lf 13892968591) (lf 927841586850152502) (lf 13892968591) (lf 13892968591)) (node (lf 31339772698647) (lf 693636810148102166) (lf 31339772698647) (lf 31339772698647)) (lf 16980353243) (lf 3473723)) (node (node (lf 3825410069) (lf 1008918474770874444) (lf 3825410069) (lf 3825410069)) (node (lf 12416589985) (lf 8560136023695180660784) (lf 12416589985) (lf 12416589985)) (lf 1908841) (lf 3506557)) (node (node (lf 29140078370853) (lf 9371981940512506298464) (lf 29140078370853) (lf 29140078370853)) (lf 51132727140365) (lf 958563) (lf 1008908577555300380))) (node (node (node (lf 1368199) (lf 8264979110216524578862) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 8560280119092047478796) (lf 131403519221903) (lf 131403519221903)) (lf 12618104419007622332438) (lf 3326217)) (node (node (lf 10805715085) (lf 9372080996614564446262) (lf 10805715085) (lf 10805715085)) (node (lf 11511025036863824265240) (lf 7969714100451206758426) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 17114554583) (lf 3408207)) (node (node (lf 12550627467) (lf 9298140911126400680014) (lf 12550627467) (lf 12550627467)) (node (lf 13758931139) (lf 8560280156475442823248) (lf 13758931139) (lf 13758931139)) (lf 2056429) (lf 1135019265344110668)) (node (node (lf 127005875364007) (lf 1144052852273938552) (lf 127005875364007) (lf 127005875364007)) (lf 130305886822541) (lf 8121131061) (lf 1008923970718318620))) (node (node (node (lf 1646737) (lf 1144009971320422446) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 6936669407425293664276) (lf 1466419) (lf 1466419)) (lf 66526963769431) (lf 3211543)) (node (node (lf 14161207443) (lf 981886981401952314) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486450842) (lf 8117504225823265783834) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 6510321697) (lf 3473755)) (node (node (lf 33537319477261) (lf 981902374027870294) (lf 33537319477261) (lf 33537319477261)) (lf 8486466157489704943750) (lf 7315497005) (lf 138547391594608)) (node (node (lf 7046897705) (lf 6936642381429482881036) (lf 7046897705) (lf 7046897705)) (lf 16040714439) (lf 16577781943) (lf 139646433361948)))) (node (node (node (node (lf 286739) (lf 8265069181109560524844) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 6125039685380314759180) (lf 11745452195) (lf 11745452195)) (lf 1008921229322158224) (lf 139105000063164)) (node (node (lf 774698310208405636) (lf 1035926878395613236) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915996995733) (lf 828743699457835028) (lf 103915996995733) (lf 103915996995733)) (lf 1810525) (lf 3506479)) (node (node (lf 12282175639) (lf 9298086866831360507980) (lf 12282175639) (lf 12282175639)) (node (lf 12685058221) (lf 6936768495413189017636) (lf 12685058221) (lf 12685058221)) (lf 108203214782563847118798886) (lf 3424627)) (node (node (lf 1297089471455625232) (lf 9371954915616207143002) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 15638143177) (lf 17114718415) (lf 94566053412892))) (node (node (node (lf 303109) (lf 9298167914032467279916) (lf 303109) (lf 303109)) (node (lf 130303739076749) (lf 8560081960708442816524) (lf 130303739076749) (lf 130303739076749)) (lf 14832836805) (lf 8121098337)) (node (node (lf 2214731791) (lf 9298122883533751631926) (lf 2214731791) (lf 2214731791)) (node (lf 135802102669479) (lf 6936768487716607623190) (lf 135802102669479) (lf 135802102669479)) (lf 139103322218701) (lf 3547567)) (node (node (lf 10805780631) (lf 1135019264605814860) (lf 10805780631) (lf 10805780631)) (node (lf 12349472928) (lf 8560280138883256778800) (lf 12349472928) (lf 12349472928)) (lf 893027) (lf 3408255)) (node (node (lf 99517413499043) (lf 1135030259722158176) (lf 99517413499043) (lf 99517413499043)) (lf 100344827939109294114947084) (lf 974931) (lf 927853678659469340))) (node (node (node (lf 335897) (lf 9298086850338686091310) (lf 335897) (lf 335897)) (node (lf 1071953480082866342) (lf 8117261024846317568014) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 14564384919) (lf 3326221)) (node (node (lf 14027202705) (lf 918836586618650682) (lf 14027202705) (lf 14027202705)) (node (lf 12416622761) (lf 6936768489915630878746) (lf 12416622761) (lf 12416622761)) (lf 2089179) (lf 3178833)) (node (node (lf 18143888236557) (lf 1008919574282502222) (lf 18143888236557) (lf 18143888236557)) (lf 1630279) (lf 1958091) (lf 1135026961925505114)) (node (node (lf 8486322024707362447494) (lf 990868890479984652) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8707800064226900869260) (lf 8121147495) (lf 119854284357660))) (node (node (node (lf 7379454317793767374980) (lf 837768494254080052) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282405043) (lf 8117261028144852451348) (lf 12282405043) (lf 12282405043)) (lf 12691900407449987383320) (lf 3326231)) (node (node (lf 1220629) (lf 1008908579166224442) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 7674638256163890004000) (lf 1548349) (lf 1548349)) (lf 6510223393) (lf 3514795)) (node (node (lf 51129237020685) (lf 1008923971792142422) (lf 51129237020685) (lf 51129237020685)) (lf 5973286983) (lf 16980484301) (lf 139647037456496)) (node (node (lf 15637749927) (lf 8117234002149041668108) (lf 15637749927) (lf 15637749927)) (lf 44535523156041) (lf 8120901689) (lf 783720901215895596)))) (node (node (node (node (lf 1204357) (lf 963864885774172204) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 720652910354235404) (lf 12550758539) (lf 12550758539)) (lf 1761491) (lf 14093884496544902529086)) (node (node (lf 918828891648401540) (lf 1135006070466347060) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996881045) (lf 891794094777942036) (lf 103915996881045) (lf 103915996881045)) (lf 68725718605901) (lf 3424565)) (node (node (lf 14429905047) (lf 963882478497087564) (lf 14429905047) (lf 14429905047)) (node (lf 1135011022429913260) (lf 972868784883220518) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 135805324288199) (lf 3449251)) (node (node (lf 1843361) (lf 1135026961187209306) (lf 1843361) (lf 1843361)) (lf 6107553867) (lf 7584210993) (lf 95665565057052))) (node (node (node (lf 1351813) (lf 1135001672419770412) (lf 1351813) (lf 1351813)) (node (lf 34637904994343) (lf 7674692288364302270476) (lf 34637904994343) (lf 34637904994343)) (lf 120960776290500) (lf 3514795)) (node (node (lf 3288473613) (lf 1008906380142968886) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675685277862) (lf 8560226081394077073430) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 17114603739) (lf 3260741)) (node (node (lf 12416393365) (lf 9372081008709192351820) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 8560280143281303289912) (lf 13356277955) (lf 13356277955)) (lf 909411) (lf 3539327)) (node (node (lf 1368103) (lf 1135033558256975974) (lf 1368103) (lf 1368103)) (lf 112713566560397) (lf 679987) (lf 112158239719452))) (node (node (node (lf 1187975) (lf 1008901981559586862) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 6936723447322287325198) (lf 1450033) (lf 1450033)) (lf 14430134471) (lf 3260687)) (node (node (lf 1812111379) (lf 9298086856935755857978) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115739) (lf 828746997992718362) (lf 34638576115739) (lf 34638576115739)) (lf 2089167) (lf 3178841)) (node (node (lf 33537051025429) (lf 9371981930616901648462) (lf 33537051025429) (lf 33537051025429)) (lf 98531217821732469624815622) (lf 1663147) (lf 123153356161031)) (node (node (lf 3288670247) (lf 5903597691702104670220) (lf 3288670247) (lf 3288670247)) (lf 44535523106831) (lf 8523800631) (lf 123152819290140))) (node (node (node (lf 9597722763) (lf 9371864822732938641460) (lf 9597722763) (lf 9597722763)) (node (lf 12550856883) (lf 6789122476433113088020) (lf 12550856883) (lf 12550856883)) (lf 1008925627905540248) (lf 3244321)) (node (node (lf 10182728842672787832836) (lf 1035930176930496570) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064438813) (lf 7969822190140798730272) (lf 33539064438813) (lf 33539064438813)) (lf 123709890896033) (lf 3506535)) (node (node (lf 1319067) (lf 1035945569556414550) (lf 1319067) (lf 1319067)) (lf 5973352521) (lf 7584211047) (lf 139647037456504)) (node (node (lf 12416589993) (lf 7969669056758351577100) (lf 12416589993) (lf 12416589993)) (lf 62127843434569) (lf 1007707) (lf 810742498443296812)))) (node (node (node (node (lf 1335435) (lf 8265123224305089069100) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 8560009903114404757516) (lf 59926403915789) (lf 59926403915789)) (lf 14430134467) (lf 8523849841)) (node (node (lf 9961593105863934074886) (lf 837769594302578742) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 846776247694688404) (lf 8117504222524730900500) (lf 846776247694688404) (lf 846776247694688404)) (lf 53332555702301) (lf 3309881)) (node (node (lf 2214797335) (lf 981896877006602316) (lf 2214797335) (lf 2214797335)) (node (lf 69823216672815) (lf 7305757426680649449520) (lf 69823216672815) (lf 69823216672815)) (lf 135805189808295) (lf 3391869)) (node (node (lf 11476983971) (lf 9372081016405773746266) (lf 11476983971) (lf 11476983971)) (lf 13758980235) (lf 7583965233) (lf 963870381587218460))) (node (node (node (lf 319495) (lf 9372080991117006307372) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169894) (lf 990868890009976844) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120960776175764) (lf 3211529)) (node (node (lf 9731956877) (lf 1135007169977909302) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 6789122479731647971354) (lf 1515577) (lf 1515577)) (lf 1843415) (lf 3375437)) (node (node (lf 14564139161) (lf 9371909873022863589454) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 990906273405468734) (lf 1613893) (lf 1613893)) (lf 811051) (lf 138547525812252)) (node (node (lf 88859811120685952419553286) (lf 9372081023002843512934) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 130306960662733) (lf 2056371) (lf 1008919572671741980))) (node (node (node (lf 1384581) (lf 95665565597742) (lf 1384581) (lf 1384581)) (node (lf 11216124826914795094032) (lf 5903651739295679725588) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 16577650839) (lf 3277077)) (node (node (lf 12013707411) (lf 9298122885732774887482) (lf 12013707411) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 882790193923866650) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6510321753) (lf 3342681)) (node (node (lf 51131384569883) (lf 1135020364117508174) (lf 51131384569883) (lf 51131384569883)) (lf 7896134315035445444742) (lf 7584194637) (lf 126452897808486)) (node (node (lf 3825541157) (lf 5903624713299868942348) (lf 3825541157) (lf 3825541157)) (lf 14027448519) (lf 17114783975) (lf 126451354222620))) (node (node (node (lf 11476787339) (lf 981883682867068980) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 7674566191972782178324) (lf 12550824083) (lf 12550824083)) (lf 12765696388745191374874) (lf 3227943)) (node (node (lf 810731505810817156) (lf 1144016568390123578) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810925) (lf 936836688792502304) (lf 68723570810925) (lf 68723570810925)) (lf 15637979301) (lf 3457387)) (node (node (lf 1269911) (lf 1144031961552912470) (lf 1269911) (lf 1269911)) (lf 14027399367) (lf 7449927759) (lf 783720896249823260)) (node (node (lf 3154485291) (lf 6493947545257412608012) (lf 3154485291) (lf 3154485291)) (lf 101553901283135817486237712) (lf 2056411) (lf 8264961094718503436332))))) (node (node (node (node (node (lf 548871) (lf 9297996777246626889772) (lf 548871) (lf 548871)) (node (lf 11611234467) (lf 7969687071156861091852) (lf 11611234467) (lf 11611234467)) (lf 8265082710607389065360) (lf 114852565098911132447113276)) (node (node (lf 80999653353768227677749252) (lf 9298167918430513791028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93091568025198314593337364) (lf 7674638249566820237332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832853147) (lf 3506477)) (node (node (lf 10256777044238889312262) (lf 8265069198701746569292) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091067) (lf 8560226086891635212320) (lf 16980091067) (lf 16980091067)) (lf 1892455) (lf 3482023)) (node (node (lf 1297054836503805968) (lf 1008926170815397978) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 15638012101) (lf 17114718439) (lf 981879282806915100))) (node (node (node (lf 7158066364012550996100) (lf 8486511174787770613804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 7674638245168773726220) (lf 103915460059277) (lf 103915460059277)) (lf 14564352197) (lf 8389599345)) (node (node (lf 7600842263877932630150) (lf 9298086854736732602422) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638307581975) (lf 6125039690877872898070) (lf 34638307581975) (lf 34638307581975)) (lf 139103053766861) (lf 3506491)) (node (node (lf 5972893717) (lf 9298167931624653324364) (lf 5972893717) (lf 5972893717)) (node (lf 12617973936) (lf 972874282441359408) (lf 12617973936) (lf 12617973936)) (lf 66528037642343) (lf 3539325)) (node (node (lf 88253503491431971867082756) (lf 123153356292192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 100344827939109294114947140) (lf 958547) (lf 102262098051100))) (node (node (node (lf 1630343) (lf 837765196256067630) (lf 1630343) (lf 1630343)) (node (lf 96218744414351) (lf 5903624714399380570126) (lf 96218744414351) (lf 96218744414351)) (lf 14564384979) (lf 3195149)) (node (node (lf 11879456909) (lf 7600977394952135344186) (lf 11879456909) (lf 11879456909)) (node (lf 12416639157) (lf 8117288053041151606810) (lf 12416639157) (lf 12416639157)) (lf 1794263) (lf 3440975)) (node (node (lf 14698373275) (lf 9371927887421373104206) (lf 14698373275) (lf 14698373275)) (lf 1614019) (lf 1941707) (lf 113258758275150)) (node (node (lf 6715398561535624495238) (lf 693631315072991244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 130306960629901) (lf 8389566517) (lf 117655261069340))) (node (node (node (lf 1384601) (lf 9372080992216517935150) (lf 1384601) (lf 1384601)) (node (lf 3691421747) (lf 693635710636474388) (lf 3691421747) (lf 3691421747)) (lf 12691792317210438467608) (lf 3227927)) (node (node (lf 12013756563) (lf 9298140900131284402234) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486385306) (lf 8560226083593100328986) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 6510288977) (lf 3490139)) (node (node (lf 51129505521677) (lf 981902374564741206) (lf 51129505521677) (lf 51129505521677)) (lf 1646665) (lf 2072813) (lf 138546787516423)) (node (node (lf 11342766245) (lf 666609714825691148) (lf 11342766245) (lf 11342766245)) (lf 13893165199) (lf 16577650871) (lf 138546787581980)))) (node (node (node (node (lf 548899) (lf 927836089292013612) (lf 548899) (lf 548899)) (node (lf 12550791339) (lf 6493974566855176880140) (lf 12550791339) (lf 12550791339)) (lf 1008921229187940496) (lf 139104999932092)) (node (node (lf 918813498284261508) (lf 98964100481076) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447589) (lf 8117396136133673811988) (lf 103916265447589) (lf 103916265447589)) (lf 53332555817037) (lf 3522863)) (node (node (lf 14429659287) (lf 9371873843126332932172) (lf 14429659287) (lf 14429659287)) (node (lf 16980091061) (lf 846766894060372004) (lf 16980091061) (lf 16980091061)) (lf 108203214782563297027211302) (lf 3473779)) (node (node (lf 10625756950164750401552) (lf 1035947768579670106) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 5302231115) (lf 17114718383) (lf 1135001672419213340))) (node (node (node (lf 565253) (lf 9371954890327439704108) (lf 565253) (lf 565253)) (node (lf 8707709976289488486564) (lf 828739301411323916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832836757) (lf 1729451534196801632)) (node (node (lf 3288473615) (lf 8265123229802647207990) (lf 3288473615) (lf 3288473615)) (node (lf 135802102669463) (lf 7674638250666331865110) (lf 135802102669463) (lf 135802102669463)) (lf 16980353229) (lf 3424579)) (node (node (lf 12416393367) (lf 1144026463994773580) (lf 12416393367) (lf 12416393367)) (node (lf 103366442483872) (lf 972878680487870520) (lf 103366442483872) (lf 103366442483872)) (lf 1007725) (lf 3441023)) (node (node (lf 99517413531813) (lf 1144037459111116896) (lf 99517413531813) (lf 99517413531813)) (lf 100344827939107644646129676) (lf 974899) (lf 981896874993221660))) (node (node (node (lf 598041) (lf 963865985822670894) (lf 598041) (lf 598041)) (node (lf 1071953480082866318) (lf 6493974567954688507918) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 135804250415303) (lf 3162383)) (node (node (lf 7674638256168252850316) (lf 8265069188806141919290) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 833265998702641304) (lf 7674638252865355120666) (lf 833265998702641304) (lf 833265998702641304)) (lf 17114521807) (lf 3424599)) (node (node (lf 33537319477275) (lf 9298167932724164952142) (lf 33537319477275) (lf 33537319477275)) (lf 56630687948871) (lf 1958059) (lf 123154362925152)) (node (node (lf 8486322024707295297670) (lf 846773493613166640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8707854109071898132620) (lf 8121147479) (lf 119854821228572))) (node (node (node (lf 1006739467) (lf 9297996781644673400884) (lf 1006739467) (lf 1006739467)) (node (lf 12550840499) (lf 8559982885914686996500) (lf 12550840499) (lf 12550840499)) (lf 14564384969) (lf 3375389)) (node (node (lf 29139004465171) (lf 9298167921729048674362) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064504365) (lf 8117360113933724549152) (lf 33539064504365) (lf 33539064504365)) (lf 15101305049) (lf 3408231)) (node (node (lf 51131384569877) (lf 1008923972329013334) (lf 51131384569877) (lf 51131384569877)) (lf 7047028807) (lf 16980484269) (lf 138547391594616)) (node (node (lf 11879653541) (lf 8559955859918876213260) (lf 11879653541) (lf 11879653541)) (lf 53331750412365) (lf 66527500640313) (lf 9371729710346070769708)))) (node (node (node (node (lf 1138823) (lf 963864886311043116) (lf 1138823) (lf 1138823)) (node (lf 6862972516324592599178) (lf 7674566187574735667212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1794259) (lf 17114783983)) (node (node (lf 9961448974183116652550) (lf 1144013269855305780) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 846777897163571364) (lf 936830091722735636) (lf 846777897163571364) (lf 846777897163571364)) (lf 51133398229021) (lf 3424567)) (node (node (lf 7896026202252887867526) (lf 9371909871923351961676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576148527) (lf 6936804530807277813808) (lf 34638576148527) (lf 34638576148527)) (lf 135805324288167) (lf 3187075)) (node (node (lf 2617548835) (lf 1144034160576168026) (lf 2617548835) (lf 2617548835)) (lf 13893214411) (lf 62129722695761) (lf 1135002771930857500))) (node (node (node (lf 1613957) (lf 1144008871808729132) (lf 1613957) (lf 1613957)) (node (lf 26941189316623) (lf 8117414146134136815628) (lf 26941189316623) (lf 26941189316623)) (lf 120960776290452) (lf 3547567)) (node (node (lf 5435957261) (lf 9298167919530025418806) (lf 5435957261) (lf 5435957261)) (node (lf 1107986675685277846) (lf 8560280124589605617686) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1843419) (lf 3342661)) (node (node (lf 14563877013) (lf 963883577471844430) (lf 14563877013) (lf 14563877013)) (node (lf 13624729795) (lf 8117504244514963456060) (lf 13624729795) (lf 13624729795)) (lf 909387) (lf 3309953)) (node (node (lf 56628540203047) (lf 1144040757645934694) (lf 56628540203047) (lf 56628540203047)) (lf 121509793849485) (lf 111830139851395718072385586) (lf 1135019264605519900))) (node (node (node (lf 1253511) (lf 1008901982096457774) (lf 1253511) (lf 1253511)) (node (lf 26941189365801) (lf 6936768483318561112078) (lf 26941189365801) (lf 26941189365801)) (lf 118211661586583) (lf 3178773)) (node (node (lf 1812127763) (lf 8265105217603160948794) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665770) (lf 8117396139432208695322) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1144037465285902542) (lf 3211609)) (node (node (lf 51129237069845) (lf 113257751642190) (lf 51129237069845) (lf 51129237069845)) (lf 98531217821735768226848774) (lf 1126030764565676202) (lf 123154362990688)) (node (node (lf 3825541159) (lf 6493893502061884063756) (lf 3825541159) (lf 3825541159)) (lf 12322920481182758551622) (lf 7986798679) (lf 123153356161052))) (node (node (node (lf 10403029131) (lf 927840486801653812) (lf 10403029131) (lf 10403029131)) (node (lf 12282388643) (lf 6936696429023057936404) (lf 12282388643) (lf 12282388643)) (lf 1794139) (lf 3277089)) (node (node (lf 10182836929063844724740) (lf 9371981919621785370682) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 8117396142730743578656) (lf 68723570860077) (lf 68723570860077)) (lf 123709622460577) (lf 3359083)) (node (node (lf 10805764239) (lf 9298194958719975735382) (lf 10805764239) (lf 10805764239)) (lf 7047094345) (lf 8523751535) (lf 1144052852273938437)) (node (node (lf 15637815465) (lf 8117243009348296425484) (lf 15637815465) (lf 15637815465)) (lf 62128917192783) (lf 1007675) (lf 810742498980167724)))) (node (node (node (node (lf 1597579) (lf 981879284283686956) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 7969732107153134878732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14430134419) (lf 8523849825)) (node (node (lf 9731956875) (lf 8265060179407863906358) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 8560226080294565445652) (lf 1499191) (lf 1499191)) (lf 68725987057693) (lf 3359035)) (node (node (lf 3825410071) (lf 9298140910026889052236) (lf 3825410071) (lf 3825410071)) (node (lf 12685090993) (lf 7674692308155511570480) (lf 12685090993) (lf 12685090993)) (lf 1108016365787996358) (lf 3416479)) (node (node (lf 12013854883) (lf 1035951067114553440) (lf 12013854883) (lf 12013854883)) (lf 8043708269824413548682) (lf 111225344864161882050265136) (lf 1008906378532012060))) (node (node (node (lf 581639) (lf 8264952088618760306734) (lf 581639) (lf 581639)) (node (lf 97318524510375) (lf 7674737324360576057356) (lf 97318524510375) (lf 97318524510375)) (lf 1761367) (lf 3227913)) (node (node (lf 10805715087) (lf 1144014369366868022) (lf 10805715087) (lf 10805715087)) (node (lf 31339772813353) (lf 6936696432321592819738) (lf 31339772813353) (lf 31339772813353)) (lf 17114603727) (lf 3440973)) (node (node (lf 1269787) (lf 8265123242996786741326) (lf 1269787) (lf 1269787)) (node (lf 11953832472922519257092) (lf 990910671452045374) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 614443) (lf 139647037456412)) (node (node (lf 127005875314855) (lf 138546787582064) (lf 127005875314855) (lf 127005875314855)) (lf 121510062301325) (lf 1728691) (lf 113257214492700))) (node (node (node (lf 1646725) (lf 1135002771931398190) (lf 1646725) (lf 1646725)) (node (lf 11879702701) (lf 6125012668180596998164) (lf 11879702701) (lf 11879702701)) (lf 135804116066455) (lf 3293461)) (node (node (lf 14161191059) (lf 9371909862027747311674) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 936833390257618970) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 53332555800609) (lf 3359067)) (node (node (lf 18143888187405) (lf 1144027563506466894) (lf 18143888187405) (lf 18143888187405)) (lf 8486430125394151096454) (lf 7584194605) (lf 8926462064)) (node (node (lf 7046766629) (lf 6124985642184786214924) (lf 7046766629) (lf 7046766629)) (lf 114912858267791) (lf 17114783959) (lf 126451891093532))) (node (node (node (lf 11476885643) (lf 9371927873127721943092) (lf 11476885643) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 7969714097152671875092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12765696388745191309338) (lf 3260711)) (node (node (lf 1237015) (lf 1135009369001230394) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 972865486348337184) (lf 68723570810909) (lf 68723570810909)) (lf 15839592644) (lf 3506539)) (node (node (lf 1269903) (lf 1135024762164019286) (lf 1269903) (lf 1269903)) (lf 14564270279) (lf 7449927727) (lf 819749693805658140)) (node (node (lf 3959791659) (lf 6789095450437302304780) (lf 3959791659) (lf 3959791659)) (lf 123709085573265) (lf 2056379) (lf 819749698234925100))))))
set_option maxRecDepth 524288 in
private def p18720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc1a141bd807a06f207ac02b01e91ad62fb8b4e86a700fc1a94355807e0d521a8c03f06a10d5e01f83568a1b13e428646af8e561aba008c70300211ab638186b48cff1c0c33f46798e0619e2325c7030c95195638186548cfb1c4c33e46678e26199a32dc7130cb51a6e356869a8da71bb436946c38dda1b0a35bc7070df90cce38a83328d2b1c5434a46ab8d561ada36ec6ab0db91aee35586ba8d271bac34946818dd61a0237fc6eb0e6d1ace38c86b28cf71c5c33d45b78e2216da37dc70f0b6d1abe38485b68a831c042a046458dfe1502321c6fb0a810cce357833280a71914029463d8c86014a31dc63d00a518c631d8052802318c40084b698636160c2f9814104022da216bc5f705ad0b7e2fb82de85b317dc16c42dd8bee0b72303c5f10c0d18562f9861488ff17d423f44838bea120a23dc5f508f511f62fa847c890317d42404ba183ce2e82046c0c701192e7e0238b9e895b17e42564b998bfe2e625c6c03317192e2e0f68b8a971f00cc5c7422d819208b20e3c045038d072602281c8839701140e541cf808a073a1b0c04706c10d7e023835e86bb011c1ae4363808e0d8a1b2c04706c918662fd8618839b01140e64b4d808a2d32245c5fd0915183e2fc860e812700c4049408f8062023a07ec03301f9029e02080a6822f010c08b40918062024204ac031012906ce01a81b285c717fc17142e58bfe0b92174c5ff05d118462fc86108c1b17e4306460b8bf2182a251c5fd09452ffe10a82130b82107620e841f004d2ff65888b17054a2ab25abc02300360e7a580c41508712bee51e8a9b02be2c0255dc14b02be282253dca7d148e0f5453d4a95942a29e40b68b009493292454b83d51529294657d8a5107aa2bf234fc4f90afe17640db850c8c7318e434f46858e0e1a1255ccabb14e6054c5074a7184022d5a506cab9141a054c5384bfb882211f2364c7070d912fe65fb8a1302a62afa5fbc14b02be28025fac5f704020c5c16b4bf38d161a925f8c20f04a51bc637887150d8d026601c80988c7f1c4c31f805297df1b54331c7170cc51c7e37986e48e171c7c38585b697d306245f4866697db1b5c32cc7190cb12fae06981028d2f1c5434b470d8e2a1c342db464f8e2e193a36cc6d917d31c4c33a4be78de61a925f2c31711891b462eb84430da2142a323c7190c8d1b6e065806c8c83014c32086da97c704f403646e78ba6104423e86e70dda1a9c39982db0a7218525f0c27d04f60e625b2c5fb16c91aa635486ad0dd12f7e2fd85dd0b0e18625d4c5fd17512e9e2fc8ba6979f2f3c30c46cf8e2a1b3a37cc57907e2150437c83d68d971bb4365466f8bee050424b866e97bb1ab43544bdb84be0932379c7070de52f66208847a976713e45d94bd7869e142a5b6c49d0aca02145b64b5f8bfe2d7a5d6c27517592f561c3806c89470e6c20b84a309152f4e33b8bd18c82014a37cc6f90e3e1b1234ec6eb0d3918e631c8682979f16ec171471d89560c1c38e46fd8dfa150238ec5ff0c1d18ce319871c85cf17fc10782e6979b083c2ab4bcb86960f2236fc72b0dbd2f262ff827505c52f1e2ff827505c9106620c841b004d0bae2ff82ea978b179c08a82ba8a1f13e42874bc383da079c28046f78c721bdc2a04bc18d861bb43434bbf8bfe0b9a31ac6350dcd1b8638f86e087330e741cc80268817102c3704b5f84ea0baa360c7070d8112b62568b5e977b157c1f8838f010a0eb25ddc5670a011a3e2f38115056d18de31b868e8d131a245dcc7150de12ede100823c976b07f412d823c96a32d442a04bb3869e143a368c6f30e0e1b42398c6150e6208f25d8c47f175f150437287070df92eb62a7854b05c52da65b486149757080413582de975312943054ba78956182a5d2c47b075a1b7c39586bc97471b7c395871a8d171c1c34547318d161c1c3984ba1808a071c2c58b7e8c831c0c3204b9f866a0d7a046c031045602325cec6590e3219ca5cdc0df01ba17025ccc26f05c52e5e13682b6972b00cc136827901f92d2e2f28b4a888f111c22585c0971714641c08b8a9727011c19b839706b9081e0228205040e07225c8c589072e155a116c031045a0f040484b8b808a2e2a5c7c0db01f92e3606d813501f92e2e0e5802506c1115622c84550b812e26023838100d92c1e2cd859d160d2e1e2fd85dd0b812e165c1808f0ae208ba5c1c03101192dfe0f38b7e97030c941908b1896ff01140cc81ca96fb01140f481cc8d731c5c35c4401880201b25bdc5f116f211fc16c86df0b5218e438d860696f317c434f86a70c7218d438d86e708fa11fc2d385310c0d2d962c7861882e717dc1c9814102e618e434f86df0cdf0b742da848082e719bc35e8b6502e52dde2fc85670c192dd65b986070e3618e434f870905ae14f42db4b738a5a14cc2db82d70e1a1c543514b71828e2daa5b7c72b0d3d102e319872c880b1014032840a96db0fbc1c783ac96d717fc104830505cd088e2b2822296d32d6416d4b678bfe0c1c306854905c52d9627683ac96c717e42b783110c192d862f385c096bf15b43084b5d83622d6e1a5850496b31cb4350c71f0d41088e042822296af09a416b4b55870e14aa5a9c5410e5a2d4638f86f8969f09ac16e4b4d84ea09ec0e547298e561ca25a5c58b038a148a1b2c33706c92d261c7834f07ad2d1e10081ff0fd9) (ReplayFast.packedGroup 6 0x90612082450aad347e06a8157195132d61b380650d6232d41d0808e9a3b11040814d1b81aa0a0c07946d98db2119a162c1dd05460b121f3c3e706b906a60e981970351321664280f499df02e4677407d80fa09040534b9d83122e7407a4d1986f60f9c60e4d17805e0dcc5e84d1580e6025a384c70913b6053c4f24d1381a60402155c2ab039534465e8865d01e9343e1df808e9a1b01d40534d0b8d6e1a9416e4bef82062fbc2334d078256341a684c64f012d341e06c80fc9a0b006c0474d0387be0d7a680c11d020533fe356866899fb104423e4cfb89aa134c1c48caf081933e635082d899df18fc6774cf78192101a33dc67b0c6133d61ca847e99e70e2c066840c8c8319042334cf18a861524127445f8ad613fa22bc45708be1702677c675031933b60f581ca99d706640d94a5594aa08e411d8b1094ab295411a817f14ad29560bf8a549923104464842e384f6084c1714c178a46305c28f4ce98a0a07cc27f4ce7826e2e3a672c0c7019a0f32671c5e319bd3386184860c99bf10542e0471589f21c5266ec59907ad336e257861099b3051c1724bc9860e2f2266bc1b119ab0c3414b46fb8d6e1bea669c30f0c1d168e2d285a30b4e191431a847a99a31b241eb46d1869e1b42667c5fb0bc2333613685c0999707fc16b4c678ada319a3bec1ff0ef933262f285c096bb15c45ae4cc789fa10e2662c1b10ad608ba661c41508e931762ff8c5c8ca3056c3284c83847606e25c9c36106ba2e4c6414cc1822e32fe07280e30b8132f62c5824c87a3034c07b43cb87a2151c1e543c7878e0edc2ab42e984f6084c1744ca986d20cc407a8ca9067d32ee2b58500997304bc0f582ab059d32de15385090375144601480b70c610fa628883e906bd113e28a844f06c11aee05980290076034c31d86590d750f3e2a48555079d1aee0af80f486a303540a580f4820f014402683d506a2041c35d866c996b0cc419f464d867e1aac3264cb38a5632c60338474995f018423a400d820200340dc4cad8b7210da655c5430a9a0f3a654c6ab0cc1329e09d8474994b01ac031840c87830dbc31f43b38bca162c0e2852085730ecc1e0855685670ae42dd82b29947049c06984410209109e21385c08cb7046c06980f50cb60262650c3df014d0b86073807705c2052264fc27904e60b3a32dc65b0ca5327607385c099370f7422d835c993301dc047465180de026404486470ca1026e037809a992f01e464ac0c9011d324e24a84990f61035e08e8c8d01ae194c333810297ab00dc5ea4c918b9e11942214c8f883210e2646c07301312ca61ba837116510d361a68444991717fc13a8b609913083c5af4c87818a0252642c6590cc9320e2c485569903068c1114c7f8b06185263ec20f16ca16ec1754c7584ea31d463b4c7b85ca2efc2dd854f0c3131e610782ea875f0e4c1d7430b8ade0c2c30642bb838a0aea465c8d107de232a63bc5e10c3131d62a782ea98e715bc30647318b061cc2638c2670e1931be29f82de98db0b1c62b4c6b858e0ca2615c30518551c4e18387130c1931a62f08b6498cf0c3c3064c6584ee0722631c53305b93186102824e98bf0d141e64c5d84de2ffc5cc4c5b872a16141ec4c4185f205046204c498c36312262cc53b08f50bf62e3856305f9315e181832898ab097c1954c158b8e3052629c5630602087a628c5d90bb625d217ec2fd0c0d313e13782e4989b187c31489c09897312c314861b1355312e4e08c498c3e269a39bc5850e6d311e1078c228d5f1abc38d4bd397a6061a622c63f0ca5310e13582d898832de416c4c3f987e224417888fa987f0bfc17c886c8e27150c2a48712987b163c1078712987730ec17f82fb106930ee44883010fe930e60db8b12986f0e342954c35882a10da5d1cba308fd30ce030840e986307fc13482dc985f10ec616c13b070a11d2615c20905c530a61048c22984f084c10a8418984b01e45c14c2386062e62610c01d04fd307e2c5851e8337066c0d94c1d866a0d7260dc5870bba0dfc1c6851e983312ac3074c1783da071a60ac2ff0c0d304e5d786fc98230cfc3558052981f159c30543498ad20d2427f4c0d894a183a605c56709fd30260fc852a980f1c943034c05849e094410681ca9807110c36786e2980304d407e4bfb841e0b8a5f5cbeb08fd2fde5cd80fc8d2718f4349825c97d72e8c3034bd9820a198c3184bcb8ad22f2a37ec48f07261bf25ebc569069613fa5e7c56d094e182a388c3ef0e212ed62ef8b6497570c1c5bb4ba58ace2e9a5c2c6c90dc92dd6224847496e710145a7c56d095e182a5a4c39308f52aee1ca847a94e307dc29546c78d8e1b3c221473783fa1ada0b9c49702e51be61c786f88e6317cc398472b8bea2e9238cc5f116e91b4627c86d08cdf0e4c33746e78bee1b9a38bc031170914be2978b728e2b175c5eb47138bf62f3a388c57d16911c3e0b18aba8e1305845fb47078bee29c2381c03b17d51c062f98bfa8dfb17d45ec46ed8af62ed2375c31717550b6e2fb82da81e700ac079450b89f2142a0d4c02d0351069e01681a6867f00bc19f4341805e0d02045c0290115021e0148086811300a4044410580760412081c03b0205042601d8108820f00ec08341018076040207bc02b01ed025e01c8096813700e404d409d807202720ddc03d037506e601e81b88687)) (q (ReplayFast.packedGroup 6 0x22c10c81df0365041e00d8019002a00844e881071aa20a7c20e828b059d024608d803b0056012c00a802317120794334809117a1079609d8aeb027a077606880ff1a02040421f829f17162ff2048c13b15d60e0405d80ad163e295c1ef835d08e61032029c051163a13f458d8381150a008459080910366077458b805309f60e0408d803b0056012c068801b004627440f283430d621acc35586630dae18ec33083d1048e08940478b93087e04141618468848f289411880b70156081458f8ca114ad07961c0801b0742023c51283a3163e0f742044053823600ec015804b01a20064054863100a62f4468886630dba1aac32e834307a20a64575815f144a032458f810109d20b0c23641dd804206cc08d803b0056012c0ee863100a6198c35583430742079403082468533018401880cb144a0e8c58f424782360344080829f059d079608d804b003600545c4808f0272289435d8aea83bb0e0400a802313a202a45c4813915d602cc05d80ad144a2c7c52b822507be0fa40d8c2b9081102465428051163a13f458d811b007600ac025801b002a0a0413981b107a20a6432e86ad17a20d0c05483a11712024409c8a2501662baa07cc01b003200540108c8e80a32a140c380f91642014408d80d106620d040e886b083b3034432b81d18cc6347207cc18701f22a141c684fd163607440ebc019002a02a4036813d162e074e1518b1883a30cc408d803b0056012c0e8418786d2014207cca85023600ec015804b01f22c841c684fd16360cc40c381d180a61aac1a0418780320054054806d02762bac05980bb015a289458f8a5709e20f8467b817f07420efc5668d1f1645041e1c6803b0096034409e8d2b1aa202a421f8bd881f30d44028c4fd1635013608d803b0096006c1c58387163e2c6c2888cb51449012e0288187155a074c58b81e5164a03e41c0838d070e2c745908b1b00962a146ae82bf06a1012e0c38aad03a62c5c0f28b2501f20e0458e838d164211041c38b1b06620e2c58f81d71622013402581d101a200844e88b9b0a2e072c14f81050cc6041c3388a5702f62bac274818c81f3074c58b81e5164a077458681d71622061c5568051009a012c0e880d10042008c4e881d901b6037c5cd8acd0a2e0ab40e58233053e179c1b084fb09fa2c7458d83310202199433486b30caa0cfc68a83a114ae091c6988a2504620e8c0d98b1f01f2030c69543518662328c67f8340840f04ec01841d983a607640efc2730531076600c80150042006c20c8a8503a62c5c0f28b2503ba2c340eb8b1103a227440d984fb09fa10e421d8d2d040e08c41a881cb04f217042f381d9195e077a1a8cd2d03a62c5c0ee8b0d03ca2c9427e8b1b00320054010801b0832075c588805113a2141c28c8517163a170419880e706822b3435886ab0d7219841aa8351087e329c57542ad8042071c0e482791991081e0108207040a145c0e382790b81077e11283c7011d0766289852a83a7074c59281df161a00840e8851d036615ac15681d91622071c102823117ae006c1678061011d14760e882ad0042074c59281d91622072c0ef8b0d0032005400d841900a2013406889d1050209cc07d828b19c62a1428e80f7163a195c32e86ad0db22c8409e8d2d08ea01941c2838916362c7c198833f074234d469f46d98cc6061c556804d01a234720e9c019002a008400d8419055a074401189d1193e2a1436c8b1d0702355c58881d3161a3554145844f198d35566ac8cc6993f03ec6ad46d9855a061c55681d1193e0a046ac8b21088207441568051009a012c6ac8b21059e04e436c8aea993f03b41568187155a01340e880d101ee195c3318d551636327c68e8b20993f04f46ac8c9f09fa0a726aac0d1009a03dc32e86ad00a235526aec33100a201341e8865d0d5a0d026adc135059d356609e82ce9aaf14640e546d989d61b640c64d5389d22c7c1be83dd06b9106e0e38b10855b354c58681d316220ab420d4d53853e061c556804d01a2008c20d85e5055a179c58881d9164a35445908d53163a110408286650d66014427e8b1b1aab0cc41a04d5387020d826a8c13d071a353e6968474883709e44e8841b0b81351e2f4846888bf117c0d942b182a6289406282af8786023a0c3c9d1030e0ac458b82af197d0ac60c389d103ae2c441588cbe830f07446a38b17025e061c16746db803200541c186da9a9b0cfc5128d4b87423526062808e9a8f074401089d103ae07945888b250396145c65f4d4582962baa0c3c28101b22a140708acd01a2061c6a1c17915d5061e026804b029603cc32c8673030d35061d083a31a7f023c5124d3d83962c42126cc690b1e2f7c676824c9a7702dc1d180889a7301c40444be9823a2fa40814d37882e122a69ac3a507462c8c699c42d1635344e08d8c851a25062627681889a6301d405e808e9a5f0eec0474d2d832a0caa27bc38909ee11d21e0c03f078134ae00a801900d9004e009801700d90a2e14585c0998701840328cc29a531c2c377850e9a4f0e241ee844906b9304601f833118210d46091835080f301e403d8556800b00ac0c786730cea196431f800501e9349611d809699d7079c6754d2387aa0262688c02b1a213486015812706ea34421f1c3310a120d4a045c06f0746022a1edc0bd170500c601880c500d909161ed83e30aad) (ReplayFast.packedGroup 6 0x2b4011801b024a0dfc068865b07a60d7421f80e3990a3402029c06106fe008c2288052809302645758011001e2c94542804b01a2006c01f836f02162c7c1c4812501c62ab409880491a55038e00d8a8501322bac0858b1f024a0e24008800f164a012c0688019002a00844e880e3015202cc0eb80ad00da28940808a57027a19ac3328b170d021964079828105062c3411681b3044a09146868233030a092408c4185871206c2071c09915d6042c58f801b150a038c092c15f02c6289459180c91a1d046658885090379042e025800f164a0044542802b01322bac05d83c10cea042c55680e1159a052c0c4410b807e003c592836f150a00ac008804b01322bac05d86310cc60f0432980d10042040414f80e302962b340bf8a5716320f5404e8233038e2952071c03f0096003c592836f00222a14015809917a62baa04cc011001e2c94542802b0096022c58f8051163a05d40bd8acd14ae02c403983d50782194c04c405186fe04ec22484f308e901260548d1080232a1408c804f0246046c0938aeb155a2c840708acd002228940a9807100a22c6c0718b1d0662012458f808b8712022a071c37f030d014607189d1070a109c2298d4e80930e8c3268d3a80232a1408d8aad024a2c5c0938b2102462bac024804f0232003c592801b00320084018837f070a0e2458e8b1b163e00446a580510d721b342cc83fc80a30cc41f183531622141c155401187aa060452b400f950a0064008800f0246049c57581851641003e008810b001e01445868a850056012c0688019002a0634590838d031e01b46a780a9017a032421f8a57163e32143818aad01c211445668b1d00e60dac6228d22831f0344098813d155a2c5c14180f30cbe1a740ec418d8022003c54280d101ea1974356818f0742063458d83730685063e542800f02160044682804b01a202a40648d21163d063606880f50cc21b74085804b00320f0c1dd8b23163e34841ba80b109b602a405d8a5708ce2f54575843f025a2ab42208d191639061e2288d4e80232a144e880110236049c0928187155900465128011016602ac575808782f6295a008ca25001e034454280f50cba192c32b866302160144586802b0096006c00c80150042008c4e789d11a220d9c0c6818f08c634841b9836d163e2c7420c8437091a077465f85c1155a039c13c8acd1aae01c45888087032e08740088391074e1afc1998413020507764e885bb0a2a0d841af845707a60f7c5568a5700de196a0c7ca8500a22c340078a25031a042c068804b1a220d9c07a86590ce6195c3318b2103ba2c6c69a842d163e2c8c0458aeb09ca063a0eec36701a2008c4e8836906e22c7458f844f011632fc5758aad03ba340421f8d50831b042c068804b1a220d9c07a865f0d3a19743258019002a008c4e8808900e201bc5668a5701c203a40738aad0b820634590844f163a0dac58f80c300da04f458b828303b30b1458c418d81a2012c688836701ea008c69081d9163e2c741ef851506bd042e01d810b155906161c68206809b03241df8c970e2d003e542802b0096034400d804d016e2ab408d800f15d6052c0af8163159a289459180e901ce077c5908185163a07940c6837506e62c7c58d83b91929063608d803b0056012c068802317a219dc3348d01087e354c0c641e5815202ec64c83bf163d061601d836d08823474334866d17a21b740c2846683bf2bac08d803b0056012c068801b085a2c6c0ef8b1d06d20794047806101522f44696866908ea10fc68041e586d20e841df8c1101762c7a0efc9d10046069e22785c0801f2a140268051161a003c0ba8acc820f0ee427a840e801f02dc556811b0096006c00c815302ae28945918031018a2e0c04783bf056204ec09c821907422c7c58d8b1716520a0c1e8865d0cf21ab40d3800f067d02de00c80e1159a052c0a98aeb144a04b4018404d80ca0d9c1c0838b071a0e1c58e8b1f16422c6c093804d155a03840488d45159901361c68b21024e0e0458e836701a2074402640918056012c00d80e1159a054c5128177011e295c1d081e480a32a14015804b003600640288aad01c22b34048810715d604b40ef80b702a6055c5128b23006203140bb808f077e0ac41c08a5707422c7c58d8b1d03cb02c460840b7950a014455681df0216041c575812d0122012c068801b0032005427e8d11163602a40368b8907162c7458f8ca9016e0e8469f41df93a2049c092818796422c5c65f84531aa1042e0108023007e00f40ef8b1d1622044c1c0851906c1041e0288aad003200540838187163e0e2c085806c83bf00fc01e8b1d1aae2c420c3c051155a03845668a850176077c5908131071a061a0efc0bb0296048c06881de820f2a140288aad01c22b340a581230122034403280610152041c58f81871642077e2748b9c830f2a140288aad01c22b340a581230122012c0688d2d1a2211d401f84511639041e05480e1159a052c091804b01a2030c52b80391a2102460288aad00460d9c0c38b1d09fa2c6c1b9837116422c7c09884511a56014e1ae83ff08e901460118051163a13f458d805306e60dc45908d27163d022e09d80cb1a55014e0288b1d09fa2c6c1c08a85023600ec015804b003200840118053089e024403080a90c6218fc3318649020e07745758031019602fc5128b1f14ae))) (q (q (ReplayFast.packedGroup 6 0x2f4433283770cb22c940f981f9001d00a60588a57000a05ec575400f962e2c3414180f6800b00ec0258023023a001456680e901ce036c542802b001e2c7c05d8003014100563348702801f001456680db150a0474068801b024a038a002c11d0076034468086690cc619c40028a57001e005458f802907c202cc512811d005e062a018c197037100be26c800100c601ac20383bf09ca2c8a014c015163e00ec08e80d11a0219a4007800514ae1994323800100962fa426c8029163600bc5e88369163a0f7c652402989b20004031806b07c2101c1d083bb1a72289200ac03b023a03446808669001e012c05d8be909d2138c5908b231a660046017837117a1003e00080630096006c011814b029a05445428a251646037406f800f011e2c6c1df802f163e02ec008400581a23404334811d00760004031804b0036008c0568005029605340a88a85144a2c8c06e80df001e023c58d83bf005e2c7c008c00317a1001605680d707a6034468086690caa19943598647023a00ec000806300d6012c0118be909b2001458e835d08922c842748d1709be2c7c58d8b230772101a002c4d900e6018c0358005163e101c1d08089144a0eec58d833106d20cfa007c151055e2c8a003c37f00d90006000832a800b01cc691400386ce0ddc1b58b25163a27441ba81a71641000600180df01ba006401189d10266001c58f80011a5600c4512800506ee0dd41b58b251642069c58e400581b62b3406c8aad017e295c0388029015200ec025800f163a0f5469180050ca62c8c31f8121085e2c82007c0db159a036455680290076012c068802300a22c8409086310c9e198c646810307a610fc1ae4005874a1942000c00116420e341c28003004203ec22f850280030d9c0038b1f00060364556803b01b62b3402580d10042008c0908001163a0dec58d802f000a10fc04e86310c9e198c080829f02f6295c58c8d150466071c0398d251621001601780d9155a048401d804b01a2040c334808717a1000600180d9155a04840038b1f01a2001400081d101b22ab40908367001d00160018007163e004458d8387164a0364556844102420d9c032803b0096006c00286d50a2228941578b2309b60612008c0d9155a04841b380d103a200bc06c8aad0242003e01d804b010e18c2003c003026603645568019002a022c06586db164201b458d812106ce0e2c1be8b25163a110419880050d620d02002c00301b22ab406880210d72198c1aa8105053e026a001c04b01a2006c00c8015150a00ac0078b2500220124590837901320384566818d000a04b40018b1f01961b6c0368b1b06fa2c7401f8c111a220e840a98d3e800700140c6809901c22b340078b2500922c841bc8011150a00ac025801b000602dc0a9815700ca28945918d4902ee0abc1d08a57163600e408c400381320014096818d001e2c940248b2106f20044542804b01a2006c00c80151a2203d401f80390006001c32e8b1d14ae192c35680bf00da0dec58d8d3b1a9900160c6809901c22b340078b2500922c841bc8011150a012c575814b031e2c7c2748004831f2a1404c80e1159a2bac0a5818d0132003c592804916420de40088a85009603440118d11007e2c741be8c9a831b02640c4c18114ae042e0568d42820f116c04e4099801e2c940248b2106f20044542804b01a2008c556803b01323444083843f08822c7404ec09d06fa062458f410786f217a4061c0f517da11a204dc5070a1234f204ccaad0076003c592804916420de40088a850056012c068802101322c74220810b15d6041c58d80c30152031405f80cb078218c45128a57163e194c35c866307aa026c1ab81050466142414f841a820f01245908441001e2c941bc801106620d0435986d71a8d030e542801b01862c7c1c18d2f144a05b40838b228187003c59280491642004454283790096030a0c2c5e908d5042e5928b2106f2042a04ccaad00360264032837d06f62c7c58d8d41030a062605d808715d506160248b21150a00ec0078b2506f20044015804b023318ec3598342818700ec01580c302322baa061c0bb0185046601d802b010e028631886630e05021e058808681332ab401d800f164a0124590837900222a14015804b0032005404c843f02162bac05080110e062a12085c02b0096006c0a5815f02c604945668a2516462c7c0f280c389d21902050c6690cda2f4436e80a9014201b204ccaad0132008c01d800f164a0124590837900222a14015804b0cd202745e840a182722c5c2f78468813b0d741ee83e7163e02c452b409980460d741e98aad0076003c592804916420de40088a850056012c068802102020a7c1ee83e7163e295c05886310c9e027411981c700a72c441538b18809300440078b25150a00ac02580d10042008c04c8aeb00922c741bf8053163e02ec1bb80a1016e2ab401d86310c9e198c0818101087e0a7c1ae83d30186071c119809d014a295a061cbfd027a353a050c00f164a014c58f837701322bac05d8049163a0dfc0088a850056012c011844906ba0f4c0618aad01c204c45668d2b014203ce52b8039188a3232061c0bb0096034401d8d1080a7012458e837f0132006400a8053018601b409e832880a72a1404c8aeb00922c741bf80110032005452b805300da04f4197405380a62ab40648a2500de) (ReplayFast.packedGroup 6 0xdde17882f50fe50dd60ff86b686e7157c2ae880a86db1554127436b84da0b1c15a43698b0a0e3c37b42b9872a0ae21b3c38f16a109ce27c827286c31784181802902fa2f1a1aec26904020b720dec20504be06f21abc1e904c5097613b825c862715bc189860c86ab024c0bb807b091500ce01a803305390d4e0a38c7885070a0c245435188162aea1a2c3950e6d0d0e2fd858f17990a0e21084230506155a1a0c397079906c602981b082d705ac4fc433f8ace1412199c037006a1412198c4f90afa0e5435b41138226107c07540f98bce03e2197c07901250b160428a3c8497092c16e42bf8b12147a15dc15314350ae62c286b6856315e445142ad808a011c29141b9837219fc33442ab836e1bb214cc13f03f60baa145c5750a4e173428641898bae13e41ca834f03121912141c211041a009a139c57d0ded09c60128345030d097613c802684a333ac13b8bc4845f01dc0a441b1802205220d4c6df090102a610281b1035202a4117424b8b661ada124c5d118e1091e0428565044109165498a3702be2be2118c5650d6d08b60b5816d15f108961ca8482843b2a2456881531455082e1da83c50aad081e56b8af7029a28c20f2c3930901023e03c808e83bf031c04a41dd8a8615341e441d995f62a540b1816713cd075e5478ad702a628c20e9c1eb039107465d784808193032400a41bd838a32f20ddc5e5057506c61188d31007d06a61188d3118c1069e674852b09fd065e0c3806b070e06cc280418f8abe08820c6cbc30a022d54282418b8bb613e41a781050b6e0a9c0c4c6d30889061e2828ce9036506161c985410d6e2f74372866e82ef01dc0494133841e2e62096c4030801049e2fb8d0a824b2eb463b412396960ecc08ec38106b904661c9849517d504461c9814108fd042e2f9858304020c6c35b86a50dca0b7c2da8480821309a41778cca820f0af4193410589f234a2081c123173903e62ff8bfe81ef157437c40f587261caa079c1f9186d03a61c68cb281cb1264620409d84d60272026c2c70099038e2488c9281c30c1462a40df8c56313206bc61d1891034e09d84f681a303ec07c40c38afa1c5205fc5f70dd502f6057825d1a121a4203ac07507b501f6060807c817702f468640b78ada336a058c37b183902a60cc8ba081430dec5cf409d83fe0c6416b405184e6014204dc6a905b902662058614812309b41638cd6811722f447d831710bd02260fa8be2810f07bc0d940818192025201dc03b024218fa03fc59107d501c6063801480a7020403f855680a309c4013404f8a7e14e436486f307ae1664285404d84da3352025cc1504ce1aba024c065195d00fe128854f049500e631089a8805f09d4615402b84ea2fea014c2c7172d005603b8b82801f082c041400381a6344a000c029087e00040358067002a000c1b680391639000e0078003155a0364542804b01a200ac58e803f005e0624688402f80062ab406c8a8501c22b340a58d42805700a421f800f00062ab406c8a8500560384566800100d6012c011835d07a600bc0798023000201ac014843f07cd00be0118003020e2ab2014c00f00062ab406c8a85000203440148b1d0072012459281f303f200bc5868b1716420a0c07b86610dba17b42344049809a2c6c0278049164200a458e8039001e000c55680d9150a00ac000804b01a2008c07a80c30cba17bc58b81eb162200f40838bd0809f000c55680d9150a0384566800100c6006c0ab815316460abc512404d8092000c55680d9067a039421c4049805200bc58e403980062ab4000806700d600e45928379030e2c8201cc003155a003c06c8a85000203440f681f303f22c445868b17050603dc32e8679035100be0018aad0002019c03581868053000c556800100ce01ac4e8802906da2c846a78453197d00a60078003155a036454280e1159a0004031801b00522c440f3802f0296055c0a98aeb16462894158804d1636024458f402f80062ab406c8a850056012c01f800f000200a458881e7161a07ac58b80e1159a346c32e818917a100a60148a5700060604556402980062ab40858003155a03845668073007e003c06c8a850056012c31f86531a4a2c62007c003155a0364542800100ce01ac0938b210222353a001c00100ce01ac001843f001e048400a400f800610fc000806b00ce003c00acd4f164100460748c9c801f000c21f803b000201ac02580d10046110458e835d013a0f7458f8375001e2b3406d8a8500562f443348101002207ac0294011962e000c2208b1d00460004035843f06ba0f7458f8375009600ec04e800f159a036c542802b17a219a406881d30201003e0018441163a008c000806b087e0d741ee8b1f06ea0f9c52b83d3013a00ec07f804b01a2323432986670c7e04040168b0d03e2079c5fe40058ad22d6a001c327000a2bac5c0800103d62c440f88b0d032e07e4592800300d6012c01182a7001e19ac34081bb196e320c2838b1d1a06295a007c0d10211000e0028aeb0002034458f8003009e046c08f8121150a2c5c59081eb1622003c5c082a70211003e0008063003619943598431163635041a1400380760004031804b01a2006c011800f150a037406f80030052040c334866d0cc6004436e8511163628941578b2308622c8426d8466801f00ac01d80010096034400a80290e06)) (q (ReplayFast.packedGroup 6 0x8540c38c17066a009a0c5c147060e26b40c58c7d0a0d062e1b087210d2e1c8c379868b060622140a380f90a1220ac3aa875110ae07f40c589af18ea2f7c45a89a104ce06dc2bf869f0bb21bb411e82a90a1e078c1b7862f04b20b0437f863c86c30c0c4428307135a1f5c0a385091056144c17e89250932128c4c4434584f6084c17542c580f202320c5c30706e9051e0c581471311062e0c589af027e14244158713135a0b1449287d709320d84181888505fa1c8c38d86df0e2626b424c85091056158c2fa834509aa12041ca894c86c31c4c4d6850910561f5c18080f90eae1d4c171851504de0d846238c23116a215c6138b871342073c61c451585c6142426fc5690696061a162c18b135e1c4c4d68477092a0e8407c850910561f5c0bb84b1058911ce5a7892483171f5c09f80f908e626b41838b4f124a125c1c9847f0c6a1ccc30689a70a9215dc5e4818b0c2911ce07c85091056158c180849908e61c6c30382fd0b4e1684442847d188e18d442b873318fd11ce36f872908fe11f429b85ad0c2904ce5ef89a081f314544428c4710ae269c2bd8509105609bc09989ad0ac611cc07c87d7131222d41808499063a26bc269896f09be146626a894c89bf09bc2f8839508ae137c31a85a5180d03e63eb826f08e6262424c8469027e308c0fd83030a1220ac3ab875306c20b1c07c89af052e25bc0d187010dca0c9c342825518a5145609989ad0a2a145e4c484cd0a0d14563eb8509105604cc4d685630be2126417e87230e361b7c06b89af09aa0d1455d894c868b10444b785b1176a133c42b834512990a06269896e82671d5c3a983070e260b8c4d7813310ae0c7445a8bc9178e05142a48143004e0c24442850905021452099c30705c614243ab875302662fec173827d028a009c2b38515868e061a284c509061626b2289c4a10ac23052288c58f17b514263eb8c29110a00bc45a8b711312141c24c85f117be134c4d0896f134e13e42ec84110ab6012a283c9af0c3a269a1bac0d713590a2624c87d68317175445a40ed834603b414441898bee2f7c4d084f9099a134c26a898912de25341ca84110afa141c45a831704d6215c0c58189135a180c2e38605110a2aec1dd86e506ea20aa0c4c57d069e175c208839509f217dc5b1882b03fe1424321818917720a9c287450996c620ac2af89a68a0f13544a684cd13120e54269896f17be26842fb8c6910ae269c10084fd0ab6157c4d6850196c620aa27ec57d069e13e43218b5117721b1427dccdd0185119e136846689ef18b44bd43698bee0da227ac621117913a6100873089c707fc35a44df984611a40fd813f1761136e17c87d68973210c18c88468967080415c449189320be45bd4489861a0c9a239c30319b111b6163832688d712fc264898888d30c0c1724467858e1a3a04cc0990e0103d624b80f483d3119c47481e9098623da07ac565010a03d2233c8f50c5a23ca11fc49908ad043608682cb056d07a6479862111e9071e00e8021029106760f4819d047e071a006c6670cfa00321d7c5c1002212240a443ad845601c21b8c3930aca02141d68371075d116e508816d14e9115e2088aba82231a9c31a849d0221114e0a0849319e90ebe24b83ae88a30e4c35b422d82be08b2138c56904e10eee18683ba889f174c1f3404b8b8e012a220c92d07de2562213c2f105ea1fea1d2c41317ce0e921e6c26b079a104a139cb6d04e61af2211c5dd16c90f7618683dc884308043be441f8dc61ba43868bdd0a7a0b7220ec56d08390cce2b38332883b0c3c308441b83fe0bd4640441384d62fd2205c20105ad101e35086e1080d08c62c08230824304845f743f987f20f5a203cc6f0905100e1c2843a86a30d441f342d98806188c30980390806186c31082d906321f8c25b89950282101c30d86210ba22f7439a83e709822562203c3d1017e20d41ee885e85df0bbc3fa82f10f150bbe17782f50f31100e5bb82d98c460b621dac0a504be164463042d98806184c01c82d90c36188420183190ba2101c25983fd0fc60ed40a0840b07d32f7439a86a70c6a104430a853709050ed6176809d061a0fa43c742d98c36188420189a90c42186c20184070966265444885c505da0c642e8826b0bee1f8c0a082d9076a102e25c897a876b2f7439a86a308220ed438644078806186c31082ed0632174413587e30c3618844ac84b7132a101c1f344098a4e030a203c72d028233e2201c3110c42188c17683ff174a261c41487d5013a2d3c35389230c6a050424b839308fd10060a081e5892e07921ffc4a5181d0ff6310899487d30c64621809d0282208a1f3c5810c290f8e2c183e280c7018c03082ce844318e4110421b9466086c58743e38b0221321eec25f1a5904ae15e83dc822f04ac08b43df85f607f412d824687bb06d415443db80c2098a01cc3c1007226c21eac0430082060a1ddc25f077502a62b780a887a30bd404e40a984be02a21e6c1b70d461a5c15443c58e421c6c38686df18b1062e2be818a87730ee447743c18c4e312a1b4c20106d10eee1028cc48773186c47843b58a6a18521d9c4d5129d0e9e2fb81ff04630e3c11843a5836e0a2a1c8c62111d509462828251030d0c261848b990a9233821c5c05302910e063ea837d8c421f6a125c2f503fe157c12542bf8bca0afa1bcc30f16ed) (q (ReplayFast.packedGroup 6 0x12dc4c9802b11f205045d289bf0932096431a8cf5041104ae1878c18805712dc4c9812b0056217426089570fc206540c5802f106607f42fa84990ac631b444782fd0e461c6c15c86df0b622aea0c5c71d137d00ae095818b138212dc4c9802b191204fc3f08307188e00bc4df888f1066126417e871b0dbe1c0467a897909a2255a095c1af0e3a26fc0ca84b713261f840e782e7027e04ac10441cf8e3a26fc25b89930fc212640e7888f060a20cc17e871b0dbe13044ab8457044712f44bc42098982255a0e7cc47035f03e40d789bf032a0c1c194832b06120c2c0e7420583ea098a0d7c1af0fc1073e0fa806304c506be42e88bb063a160c2ea84b7132612640d785a70b8e0d44447895704de1d843af8303184611a41718555042a309c09f81430132009c4bc835b068e0cea0d7c4b71326217445d831d0b0617540ca861509320c742ea85ff0e5e1cb434b86e10c66063c4198209060a30ac5b58c290652099409f888f057a0aa467a8513182a06dc4ab892b0ab22e444d9418f8ac60c04303418b8c2603e2095cc47111e126467a863501c21c9417e883281af13544ab80d70b0a15f442e84231365035e0c589930b4213544ab83950c0a04ac2d3818f10ba2ed44bc8bdf0986115c4d980d70dca1b8c1a786c90d9e110c27383d6831f0e5410085a28317133425b8c4a8257171c44785630ac220cc5ae892a821310441f4840705be1cb429c8614820f0c5c1358bb708260aa412a82ed020d03e626189c0813b1044112404d8256262402684cd135d01360c589ad169e1f5c07c88ed035e20ac17a818b135a04ac4c4804d0d8624940428565094a105c265894d071e269c20283f107560cf421a809d061e131c51a80490129027604e80f911da0c6445a812b1312062c4d684a5082e1f5c0d7882b124a021402686c30aca132c4a6838f134e0fc41d5833d087610d409b8b95080a0c6c42b8d07171e03f40dd84c70916006c4d0836512de024c1a78a3e813b062c4d6812b13122f3c4d38925031626b40958989035e20ac04e8885094a334a04ec7d7010a03e447682f503fe062c4d6804d0d8604243528685031e088c2ce81a30ace1414607833d091a02720d7c18b135a04ac4c481ad8ade2ea20c5c12b0a2d06262ec83cc825706244d780d7135a062c18887d71056269c2bb855f025611ca0c5c0d7135a06244d780b7124a269c2bb855d0fae04ae1c98189135e03e447685f7009a18d40a08401092e04ac2d8882b03fe0bd40c2418983120a04026863501f223b4208818b0905062606b89ad072611ca06bc28901f223b40c480d7110a0bcc2e382690fae05040d78bdd0e4e06b20d7c04d0c6a03e447682dd0a6614fc100812b0902215c4d78411176a25ba0d6c6070ab6269a0c4c82b0fae269c283856301f223b417b81ff009a18d40a0849909aa25341ca8579090216c42da8126826716c42d285ab0b661c62095c04d0c6a03e4476848119ea16c44a6810b076a215a06bcb5d124a141c24a8281009a18d422b8518813b0ec429883a8809b03e447682d3135a0274179888505ee20ac06b89af025604cc45a826d058e01342f082b5035a06bc5ef81c8826703e4476812b10ae080416989ad01ae26bc0c489a70dea1a34099857b0d3e06dc2cd823c825703e447682d3135a035c4d78189013a0bdc41582ed039e1a6412f820516ca31a419385110b9204ac45a409d85a626b406b89af013a20ac1748857040a14440da82d5039e1bd435380f911da06245b28bdf05ae17244d08b7f0a7214342928cba85ab0ba416a885685d3073c35380f911da0ba4205409d839e1a9c07c88ed03fe0b5c04e885705d30c6c19b409d8d4e073c07c88ed03fe0b5c16a88b5013a0cda16ac2d3135a31a428342d38fae073c35380f911da0b5444282f107fe0b4a16ac2d5135e03e44768313063222d43eb868705d10c4e3eb82d5135e1a1c35380f911da0d8418982e910560f4445a43618d4e03e4476888502121402174c0f911da0c3c13682c70626319c14b882b0836249216dc1ff05ea088a16ac7d701f223b416d8885062620ac17a82d485b703e447682f105ab073c35380f911da1334169c98902820b740ff8500839f03e44768269110a073c1bc89ac839f03e447684db01f223b40e782d3135a035c19b42d3839e0d8441580f911da0b4c16a82db04d2221413588b504ca1a1c353830f058e0a5c0d1821f04aa0ba21b0c0f911da09a4189888485b703e44768269110a269c2af855b10560c4c4d641cf81f223b413588b506c226bc2f08269110a16bc2d985a9134e1bd435387250bee31a442b82010af60b6c0e789ad0ab6181c3228479131211ac5ef836b098a25344d081b5176625ba0e7c9a701f223b413588b518d2215c2bd820104d222142d985f7062620ac2af8645039e249420e84a70fae05044c441cf87260e3c0e743618b5e269c39985770c290cde0c489ae85d303e447686b508da22d212cc2f70ac607fc35387250932050430385a905b9078e1638488839f11ac4a6411d8a46148419b811c831705043eb4147862e104c0db8bf3047903e60a3818b189e078c442814703160b9c42b8bc7116a26840db82e9039e03e4284882b04b22c4a160c1f9059d096617d87d683c7051c0c58bc705ce14243ab875305ca09bc17482e5177e16ec13e85490a9e) (ReplayFast.packedGroup 6 0x6e60dc87a88a3b15f436845198f92145e31687c68a2b18b43e745138f2a1e4c31687908a230e0c207450f8822300c22b4205818e0812286c5e519990f6e2a5855107d5019e03383da8a170fc407a410982820422284c14105ba1aa4380450794ce2b040af8a0284ff013c27e401d803a09fa0cfc19f03951406035840e854f05241ea409b83fe0e4c208847b0dca0a9c27c85b301361f4a275c4a51752151c69b409b8282026c20044ad84d212b21d1cadd15be0e8c50144db84b604ca1d3c153029a29e2153c1ff0aca0e9c1a4893e83b70304036402d83b60a9c01644b989722bd42738af2897313b42758b30881b07fc20644b3880a033a021c043008a0aca13fc01b04fd12b6133889a83db01140f6806c894f00442e08c210291126e26b817b08390fbe1fd83ef0f7d12563ea87b107e21ef2248c06500d6098a110c221119623aa110c22111920fdc463448f891e16742cd8ae6891f2b3c2cc8ad2830b0bd40c242e38a92150c1714489891223c445c831710b512262448845063a226a244c31b0632210223fc47f09d613b459d447f95fe139c57e4013802634ac0a4418583fe15940c244798a922efa05dc0bb030511ce17d8808886f18b444942e584fa050c172440b8c5a265a0e8c5f503a1100e41b862d107507560348c328203100c21b40f7891a038c48c83a10816128401a403389f20d3c07b400d860600ca005c6e50dd22f74125400983aa003432980970012002c080446d863631fa228c32703de0a5a224c44909ad0b7e135814105bd06be31281ae881b1bf40a0809a8223050408882dc869317d4228403d819a33cc1a4840c8063106419d402d805a00f433d803088d7175c1a7857d072a104436383d6806b038c173898a800f00d40034223806a088a12ec03504b90a0e01a8282825b00d40964051806a0142044c03501110e6601a8398883300d420c4027806a009a036c03500d902662c18098879b12e418e831b113900ce13780328213174c08440998ba602621b8c5f509650cf61f883cc8503184c14042e789260b9a08ec54d023909e624b837083130c5c0c4424384860cf2014c5e10051044e13c8112849717dc12542518ace0942025c5f100950f162fa83c487f315e41fc42318be608c2124c5c5049111a630e87588877188402644358c561dea20ec5430a8e0faa20dc6fd170a1c42209c03504ba2f1211ac26d0469102e0718d370f9508d62f38cde80bb01743f38999092e24c202ec05d094212543e7403183b608d401844078bce045423043e9869e32421e8c5cf0af20d3c293850b0de20f5a1e7c2b318ca0ada052c0a50b222fc21e6c38f0af20f5a10fc55f03fa096c10f43b1806a16f45f08bcc8667007c011814884430fec1f888ce80bf2cf451e83a3167101763da8499123900de0ff8221082500d602e8035006e140a02ec33300ba017c5ef852a86c318ac313804c86670ec41998360878318ac31480d6877f057c0a589fc8267080409941858bea06121d8c33300561d94199802b0c421dba1d5c11505650d861b0876a875329fc50c8153158904662b0811886eb16fc21d436f8b7210ea15dca8105762b1a1b2c9e514ee053453243618ef2189c3b9435b808a01042aa854d04a50cf60608356866f050c13e8c78837318b43d3410183720402189c313121a12644824313892e12844a240cb8196103205ec23901790c2e09b838908e9038e071830b0926125c493430b81c61f6424787b685ef0efc04042e98fa2126c3d742e7893a127c48f42e38082011412942d79186189c45f42d385a623f216ac2d505fe0bc448142d58fd60bcc3d542d38c4e240215cc5750af22552156c2ad09da13ac5a142ad9612139c582403380663172154c7e90c4e1faa144c8990c4e225a13bc4d301bf0a2401cc0df078209dc01c40df81be0132144c281009a189406b42818c4600e213bc62d1385037e06f89c484bf08540a28b5e8057186c30f861d005508f620a8c8a844b029c0c1422384ba2d82104c5870bba0ab20f1c5e704ee17020d7c62301ad001e02380068317031c06683ce828f09bc23440f989ce2cf206bc0d7132603e41ff89be81f3078c06b84cd1325035e3f0820901ae1c4c47c814101f1035e4df81af0c6a1c9437286f30412088c4bc80d711f2062c5ef8125187a26cc26a88bb10ba175c4ab8585036e2eca06bc979082206bc31a87250dd22f74371820900561f8424985f502820be412c883317be26cc27c85d7028e035c299870d0d6a09a445d8091111d088e2698208835f082401587e1092606ba104c7e1041223e40a0802b01be26fc07cc0f90dd22f745bb82ed06220c3c4198c31111d082601589c10412037c5bb89be841300ac183861f137d03e601587e1092611fc1c980f883c7037c01541af89a613544bc845712ad062e176830706060c144df888f10661f842b185c70932181a0a3c0d70c0d04ce2bf81468057013401587e081f32d3c495402b81f212dc4c9802b11f205040c58833035e24ac1c9849716c626fc17c85610266217412f84910232171c18c888f03c622ea099c31b0266042a0d7c18b106606bc4df8311095906be0c58833096e264c01588f90282126417c81af06320c6c45d885d0982097c4ab8cf516f218d439281e3111e09a40e7cc63182906be25b8993005623e437382228317))))) (q (q (q (ReplayFast.packedGroup 6 0x17d419842bb86c2312a15cc95107e224a2157cb4f06220252141cb4f0505014619d8050853b11340c14293981e0a0e269853084fb27540b68a4684f720bc12d885a83b7076c21a875a80ff16441b6807e845b0db41414229879a08a44808317118508a61e68864844f03642868d0682c30e5c20e83c882ab01c40b040b982aa02e411389f902da2972113c15b02ae2772028c051062a0d1413e41f7972a0ada0e5c2e5028e03f20e4ca4b13b2054c52641a7871a069a0b8c38d14e10496316895c8203128458582b9150502d61c48558815702d405540f38aee05340a589e281ab035453485b51585035606a85b5029a27a206ac5a314f902ce1c483ca80ef03542ee8077071a29c4279853480ef03cc0598077086205d42818ce705260ca2079c077086202cc06d813708be03f206ac4c300ee10c409b853f0c32150c27f4077816603cc03b85fb0202121c277804900d603540ba82af084a326400a83b709aa2f7c1b1833b02e20eb411481c904f6356409285e104ba0eba0b8c17106550726028829c82e317ec17082270c2e1702080c0b302ea130c67d8171020202cc079838508ea04f413d4171898602cc0248c9901e5040e0e58c69039103ce26180f3020505a619f8aae8207130c059817508c2040c607842d1815040e059817508c22f7c173806b09e205f426a84cd02fe0d8c1b78361057614ac1b081f717be08b40ec8245063e040c071817102d114ae5858599160911865ef838d14e214d213dc461065105160a2827b004d11861d6832c823f047c57e40b3898602ca1dfcbdf18d2160a113c571044e155a185c3bf15710b461858431079502e6387815502a2059c4ed40b5817202d20eec34b0ad23392080c1dd020103ce5ef80f284170f1c10540b397be03a45eb80b281e703a45eb40e386c2038c45b40b381e613bc05984cd16ee12c2079c4c3099a02cc30782e90166183c168836f0092056404a80b302b20cac1948bdf045203cc65d42d186de01ac27880b308c604ec27981790a7e306c26a81f718f60c94081836102e22cf457282d1166d05c62cc856d156e2d041518b34822f045c0b84159829e056457c40dd8b3a1582059c0b3098617ec09b853f00d610c406e845f852a140a06ec431026e03f401080dd08be14aa056c0ad0b3614e21b7c03508c10cfe2cd8ab4820731a419f40e38c5a14da06ac05b00ae11d2059c0b301c610b460584ef01a9038e05984ef099a12c206acbdf01d102ce26180e3064613c426a84cd181e08ac1b7846107de290454e8ae501aa0d843f38b05016618b4081436f806a0552071cc0f01c504061b7861881c7130c07185b9020213cc23a813d065913ce2798ca689e30e24278855983aa11d229acbdf18120cb2207c54d1a6d038e26180e2873b15642cd853481c7133407142e986c20aee3f3862d0fb1038e02482e90c322f7c2a680e901c607de15d81f682d30a8c599411782d2045c53e422b8456077a15dc59d05750ba61c4840e82d305a40b842bb8b322cb20fbcb2b0b362d120aac155057505c65728a9d02962c120b4c16302a229a207bcb070ab9038e01a80e305d203da08fca3902be2a5a004c11f001105961ce8082823b001408e8bca829f053c0fb8a37029a2b6a0aec15d02e227e20a7c14f02d205920cfcb7f033e0a6a250c5871542057c522416f82de12840b3816313c10476675811c86270c4c2e88a6e877f16bc1df814d13c117460af8a0a8b6b052c0af8a048b0b161452544a19456057c544446181c60ba43e542e7890e12c201ac2e7006a128424c8918822f055c56140d981b2045a0b5c5cf0ba217344544009854a00220aac70f14da05344f6411b88c2046c0aa816b14b916be1df8a608aef27fc0af8a6280d701ac6584313829605344f741f782ce0544500404183ee01020b2c1651411056650d8159158d09164fb815f14b505be577857714e505860b085af02de27740b88a80845b08b40b0c24502ca05840b489ec848b09140b1816713c908b62d7816f14f60c4c540416f82de08b450d45af942608b453b44958bf60044266838a87df12541f783f70f5916a65418a1d02a62b221b1c37f06c5168e0a98a168b4304dc5fb420b84160dba2c3c16302ce27ba2c2c15f02c627622bbc16d141d0ae60b68a1c824f07fc09342118aee0ae2106c03f049e01142aa820d042200c22c1c58f180909f613e80268adb22dc1fb88a685a30b442b6456f86ca0132018c031004d15b60f488dd11aa11ac473456b86fe2dd2295c503088e14fa19fc5e1079d07ce29581f3067d11a61b088630c5a21620edc62508d1010602081da8ac3166455840ad945a166451340ab815a293c0558a0e83cf079c14d455d95da166457845599516166454341ef83de07d414d40ad816602b44eb455183fe00ca29fc38d08e90dee1bd87710c421dea1bdc02b0c4e1dd2023c04706f601b205ac0af016a275229cc59d148514de02683c1118114c601c8531087514d62ce8a9e856b178413682b488a313640d78038859b0b34228453381b60e2a298c4d90c4a00e2003c007071a307a291c6250099118608d81650e110d9606b83fb07ee242a11bc5e308c102c65a5812301620096012818682ab05540ac89dc82372fe41b24009846e0022016c9f5145227ac5118a1f1476046c01645219292233c42481891141) (ReplayFast.packedGroup 6 0x1bcc2f480c2813b01340018119099a06641b089a3034609bc614882d0abe13542ba84f9131617d44b8894f072a102437786e116a20a6404e41a3809a13e400184cd131617d44b884110b9e221c2e281a3116e099c38586ef08120eca0d1c003099a25c426a894f08121bbc370809d027e31d20cccbdf000504660018189023223bc026898b028226a44b884d5129e027437286f308122f7c4d14119831201341b0811882c305844354189899a000e00180ff8faa10ec3ed404b8b8e0bfc303804b0e3614ec0d440ed872a2ebc22b409d92e2262c04e894e81bb03fc1a6400381be2eac00140b788f6054424140b583460012001c00311e20e4402640a984d2171411640038312013405a80df000606644b980dd131a10440768889061e02dc49481e50dca1ba43428bdd049e22e405f885b015220bc17a84e2849f0c3c13682c7052e068c5b182db105d03b617882690b8a08b42008929016e12bc188882f03fe0b74351869506960014076843c845b17dc20f419983320de406f419981be066460741f192c62614204893e839f050404e41998312013424681c106ee18840cc896c83832d8c06f418987fe037a0b0c869107e062444040f38bfa105c28640ad81e602b2001c4f3000504ee26a894a823323ac4c3814112da26a447589870b9e170c17c8499082204ec441811908fa248c31a825916ba20a209dc41109320be41348b79078a073a07bc3e1030502d62e5845e807303944c64003809a0e0405a803900d6000c1838b6706120ca413a8d58816b00e407b82ed0c1e00e407b82ed016a02dc0248003085e046c6398094816b00e407b82ed016e02d4001860f094a18340bf813b09ad03de01c8049009a000c5a780b501ee2d8c04a8c0f16c613ac5a7848d085e046c06a830f02c226ac4b688eb033320a4441898703fe09a428441618c42164c47880dd131a24a44178397138e061207bc039181e000c01c817f169e02d424384d701ee183409dc329083a04f42b540f78072121c5b181c7085a18241878186807300e402640eb960a2b940a68a4081a70c6c15c8706816718d412c40af8a0e0e9c50a814b13cd02b653a8a1102a62af2047c48f01ee0534056400388c6329c00180771836135426682b68007000c0698321194e0dfc047849b001d0026057800880ff066420c405f860e037a018c34f0a1d000e0698002800f2b6454881531465000e001817b0276001c26a856b083a003e30680de800f118c0078077000d003e0ba80b28007034c0014007899a13c2001c32302f6000c27981750326001c0b080b2800f0c8c0bd8003032600fc02f84f302ea05e409d804d194e10b4035856b0a7e10bc212807f09ae1214275833b006216ec0038b4d001d00c601f804518f203ac127820d0382153c018400389e6064c00182af01bd03764c6814111e1000e27981f109ae08b402f832305da05d40bc813b009a10b4035856b0a7e126c1a084b1060e093c14f82bf079e172400189ab130e1f5442a8b6911d5000e1ce80dd02d2000a0f8c4f3011f05d4047400f849e2e5c0f8800f0629093e1c6836302d30e740b480ac845b10bc02fc4f300be0c8c0bd803f008a33c40ba824f09ae17f4207822c849f0c8c0bd813b0ad601fa02fc05f09e605d412784d70852122c2a3860b01bd093e27984cb01be04ec2b5849b0c1503164c384971245017e279817500be02ce26b808f89d6037a02fc175011e13cc191817b02f2093c062813b194e15ac29f80b307d6147c2aa805e849f0c8c2a785891956031402fc13b009a329c035853f070a0f3c1ba82eb091211841c683630746017c0ab839c82c30ed42c88c25049d03162dc8c2e811f13cc0ba839b07ca05ec26b80c50276329c2b5838509360f6c0b0808e87cb13cc0ba839b09ae05ec1f284ff190e0c4406f44ff985a05821cdc0c51a6e17f42a3854d0736023a279c4d5099a01dc23184f197be0ade3ea896d130e252c4cf85d7069e143c24c849713522d3c49141f180860ada0d9c1f103650e1e1c3883d0c5220ea1c3c6230c3e20e2039c073017903e626e80f883db0e1c0f644a18bfa1214265807d0aad026618e809888db284c0ad8abe88c3232449482d9113d117e2e7897285df0bbc3d3444d85de200c17d886c85e730fc3cc87e305e61e9a21ac1c5056507560ea80630a020b3a036c2cb059201b2180c3010fe10fee15684e109ca13745814281850223ba1f8c0d70c461f921e6c863063623fa1e5c86717ca240a122c24515550f262c28a52876f2a6c571815314790ebe24f849313290eb61dc861b05010cfe47888891172269419f885a85030a044d8439792520214417438d935623ac16c88b286c71f6c3cf82d90f49078e249849d1235020e2a5854f0a9a078c018c083006102ce1c280b2867f0b0c0c4428185b222da01cc28100710ae65ac846c856323ec18d885e85271d3c3b6861f0ed10a0e316892883e715d415841a7872e0ae41fb890e83370a4c216833f071a066c2f181a703e60d8a0cdc293085a10542638283033612c21cbc3fb05710e2656f8a3902a62a5a0dfc1bf0565069e2b481a6833717e43048311061e1704674819b0a090dbe2ce80d4824f13e4093436d8c5a18943f44363898e12c219fc293085a134c605853082d3054c24740dd81ba05a215bc25d056d05160a181448663)) (q (ReplayFast.packedGroup 6 0x2d4c1f34093872a17d455d83510dca16ac39b40918166013c00f80030126034c1ca8091092e104423b85f5032a02dc08c831d016224b445e8275017e120c37286f3018502fe09f834509bd02c6246837b0c4220e4460805d0abe07f413a84fd1372179408e800509be04340d5812c8123034c0ca8091016d024e2e980b30822013c00f8003016202fc22b83510dca1bcc0ca8119063a038461d88bd04ea097c04980c38ed2137c254800517ae06ac29280c3136a179408e810d0259024e41a81fd0ece1d8c34286c1012624b404282790462091c4e489cd04ae13bc67781291395038634286c10c42225441c82fb177a087c05a8930817f013c06940b18ba602cc208804f003e034c1a88091805e046418e8198809f007c0278c47012102660ca80e0809f02cc00f80030122013c1378499028e30ac09f80b1127a214c40d839517460262058c499082211f431a8725017e03943f780b110c9039604c883b0c4e20da05fc81112be02c62e1818e81330e5424c85f50ac6063c07285a70dca2aea027c26f093217d40ca8c23028e30ac63681fb027e026405f804f072a33d437286350e4a1ccc1f3861b0162213a04cc4990bea10442e9861b0e021b9431a87250e6602641ca858107ce02c43f68563031e16940e840b1863a06f43ff40999096026445240918166007c01580b1012225f2058c4990bea1044058823f0c6a1c940e781231125073e39282fd182a156c41b802f185622fc13285db0e4a171c60a852d0b6d06f62b180e5831e169439b40b3800602cc25b80e48317062c13140b3800600ac05940bf8baa02fa0ddc89905f620f20dac0b5043d06a60ff82470d061b7c5b7866e812f0e4c0c282f5012d042e2b2810a8313236c46688050822142a079c2f101e5007e00f8ba5000500ee410803b106104ee1ef8bc11779042e0a08393092e025c08540f38b9e03ca097c90910e603cc48d40978b4a025a08cc86710be1884431410985e20bd43fc40ed81b233042dc843881cb26741fe899881bb04bc66040bf8b9622aa00fc0030982007a05dcb4b01ba06ea05bc3950822174c22783510e5a1b8424180b7027e055c0ad8a790176285204ec23b18b5025e2d885ab0b6608b4240404f8c3624e200fc0030986007c05f80e5003f007c001813b009e26f44b087771206270c084803b869e15f42eb84f908220e540e786e50dc61b2437986cf07b20f5c1fc80c3088611142cb83f50a5200ec1b883310ca6080c04b404f8276007c001804f12b626dc2eb834f01ae06d44cb8499023208fa027c55b042217c405884b701da13e42eb834f013a126402740ed8c4e26ea027c23f01da013c372413b803e000c2e9802b027623ec4ac89b5069e035c25b89950822073c37286e30de61b3c06185e9088504ee015813b003e00ac10881b501a606a41a78621031226620dac4b7000506a631089b883130e540e786e50d921bcc27d401f803e02fc072c02b0097012c4bd40bf92fa260c048c6271301012e310897e803f000c00f804b01ca02444b08903138615e425b899d02820e540e786e50dd22f7405f824b10ce0f7441e40e580560b4c01580b101660be413585db082212640a0823f01ca2de435a822d062e07fc2e18865077620ea025c01f0bb6012c0488961120622644e282d501e6042625b899c81e710440a080a9039d02460c482d904d60c6408484b71331012e01582d3003e00ac2ed82f90162012c3138893096e0242025c0d7112e156c02580b3896e0272025c5db082212640a0804a8123265c2088141015208fa00fc0b3003e06a446289611206270c04880f3133902462bc8141072a073c37286e917ba092c048883c835306242e981950352188445e85e506d60b1c0da81c5065a0ac442f825509d106a646085e506d60b1c63581b5038a0cb41868863079a09545a38730833313d446040d392b218844ae401f8166007c4b089031132271425b82d50b8a09a42e780d31339007e00f818991f604ee31088fe803f174c00f862111220bcc4ac84b70b8a09a44ca80d38822050411681ce803f174c0ca88c1112a12dc17880d3003e218a059c13b00560b4c0588195031222fc25b8c6b132e0c3411f80b3106d062617c80b1032a189c2bc88c3096e31ac04e830d0932050411f839516f220ec12586e4827700ac169802b096e0b5c17c8195003e02740588499028208fc31a8b790e4a048c449835d10c1048e144855b182902ee68380ba8163256c313895e813b265c313899a803f048c5a581bd003e008c199833904e20c5405880930a8a04ec08d40038006135404d87bd0f8a1f540cc87d3013a0d3c0268409169e1bd43d886cb0679027604d82e90fa9026e001809d0e26000c26a8199013a000c04d896d11ae25ac27c8575099a258c5b18b4f10260614488409b833202740c481e5013607a44678395119e23ac02683d1169e088204dc09d033206240f2804d0136252c4cf8b4f09f215f45b18923030a20a204dc09b0aea13e40a0841116c606a44068b4f030a241a04dc949169e15e45b18921104e125c17a809a83530e540d441e591c2261c4c2893f09f215d402681f10dde17dc5b18b4f103a0dcc48c81ff06cd06a6241871f081104ee1138c010869027600184cd009a02744b689a9130e2f7c4cf813b0932068e20885cf069e2aec08cc50f0dca) (ReplayFast.packedGroup 6 0x2d450640e183ae03840ad815713c503864ff816d14c503360ac814f02ba11b2062c04d01620e3425682c303e61ff445788a1113622c42af83950282049a05bc0b713d6053453540b782be052c50340b5816a277c0a68a5e816b057c0a589fa816702d405980cc81630134444886905b221aa050c17d09a2179c11e82b3080e06c428d80a0813333b401f404785920b2c0238406809710542f3840703ee012c21c408580b2015c167404b814206fc023403b83c60312013c6a908a5002e013800b0096026a005c027169e009c01d80d7001603844b38915010a1c4c5b188db0186205a01dc027169e03840058027013200ec3898bdf16c618b44898965126e23644ba881509f215f40c240858c4a260201dc6230c5a25f2005c03b0016042404280d70af20fdc070887d072a03c437286c907ae18941a7889717be223201dc02700762f7c084800b010a2d3c070862d03c621ec0d1888a807704240058623086d002e0138109010a02c405b8bdf01ae13342bc8713169e2d8c08685f701e60e54078814100161d0401d410d83122392079c991123a154441040b7821202c404c8027010a2f7c26685cf0e262d3c5b1862d03c6113405b85f701e604bc40f898f071e15940ff8272816f238c0d181e88163009c084808501c22d3c5b180b701ae18945d580b0816f188c5d580b701e6102a070c3ff004d024e26e84e5143205b453f40858212026404288790c5a21da042c027010a2d8c2668b4f17be1c4c0848099021a173c2e2811101c21714400862d05f6024a088c0990c5a2502086c94311a6242c407826905e21032042c09902121364042847709ad021601381090132021424e8b4f021902160138b4f004e042404c811116c6136401380990232129420b83550c461014487895b1022069c0424119928e18844a0411189b2250c48581ad094a105c2028365101e0d54042c08514810436487862312150426001804b004f02640138109021a13dc4bf4109821202640138111021a2f7c091839501e21b9437186c90d9e0474316857907ee0462092c4d9096210141fd4123824613344ca4123804e18b42668998823b26d41f480d682330f5c1a789b882230264013810d024a2562086c0990782009a049c8d11282024c4a941098132114401340f58afa0392049c5d7012503c6249845681cb0e5422b850f0dca139c668409989aa0262070c2f10125034e47f883901ae218c46084db137102ee2928bd6815325ec46e88ad12fe21441d28976813302ec04c804f035e02a2061c2f5018502a602780a901c22eac4388427099621fc0618b4f10e9030e0ff80850aca05ca054c7f70c461fea04cc0bb01c2013c04c84cb035e02a45d58b4f01a502a640b86231035026602781af0176038402784cb01520bec5d580990b9e18b42e280bf132e024e24980928133266c24980988153132c070804f035e2eac06188251076202424980a881c3114402740d385f6245c46f896904d207fc08840cd85f20c0204cc99b1202026441d4093882209a40a08092816324cc44b899b120220ec05880c3884e11ca05fc4d901be2eac05b40bb809e13640e040a9882205042e780a908f902de47e862d120102d6059810910dd02ce17d82f105fe201a058c2690819026613481ff02820b743548cfc812708b467e405d840e01740b3815113fd017602e8abc812302445478af702be28c2048c45b02c6059c4f1405d82b62842027c003005e012e38e801e805f000c26080278006130c00f80030166013c013802f188e270c4c189611132104404c81bb107a142c49a89c50b8a012c4628267058601743718695016101761ca8411016d012e2e783950822322409f84830dca1b8c37986cf0812024c4de402f803e009c623804f0096013c059801f004e000c0488099092e1044069839500ba02ec01786e3016d00be34a802f112230ec06b88bd0b8a02d2017c395082217d401786e5016d02ee1ca84110bea09d4644813f09061b94379802f01850246059804f003e009c001809901a6115c37186cf0d2a1b941ca84110ba617d4048802f112230ec06b85c5034626d404988bd016b0b0c13380b1816a0a12017c5d3066e083c2ff837b0c4220e42af802f1372162c2b483b10aae31e41cc81c302fe094a048c4570dc61b3c34a86e50d0a1b042e98411046617d402e8091112230ec3b18767106a035c07a82790b8a068c1f989b5012622f41338249058614f41438285048e03c40d28692812709d405d40918c422ef441c405d925a1884498402f869e09fa013c04f0166007c001802f00ba2584013848d092e024c49a40279306115c37286c113861dec137819518460c0c6158c57065615242aa821504260b34172883d040a098c0138bbd019a317c49a405d8122125c23b848d012624b4310805c812709bc0ca8c23060630ac166818b065502461f18091127621444bd826f032a30ac6368819115a157c18e8092812310442e980d306a2046418e819518da0662017c04f0166007c0018091138625844338983072a10440588497126a00bc0dd883d036a1a0c36f80b7817e120a058c9c312c2219c4c1889908ae1b94342802f037620f409d81b5126900be0ca877b16d630ac0178305028616fc0a28329065607d46008d59068e10e2048c04f0122012a049c1fd072a17d404985ad0b62))) (q (q (ReplayFast.packedGroup 6 0x10ac2e08077000e01e622e80d8800f153c2a48183094201f425880f7000d01de2a78c7701bd01ce2a780af015a037c63b819d00a702d4150803b8a6e038c45e86291165003e2a785530a92121c1738053036200ec0e3814900e600640078bd7088e03a42ee80de80e7153c2a98549090e14ca038c06500020c3c03484cd09620cb4037c28f000901962a785530a920004181830f00d2133426984d50136019418f807d18ee2f7c03780d90a66060a037c091005a049401e83fa80cb01a4000830300be019403680b880cb13342a785530a92014c0bf817d092a071c01485dd042e0264196405180be3094030805500ca153c2a4855300f2155423a8cc30ad60144223406d85220cb2034c00100c70c3c06f405f861a0002023c04907f500ee2de80e7071500e601c82a3054227c4551814d154d00e601c82a514422ba40a68aca80732aa44f9814d154900b603b81710162035a011c3c900e609f2010cae11476054c54c401d8206094a00dc19b00ed003e20c803a8017002c2f684dd0099002e0058a0702ce2b12005c15102b62862003c433068100060008bab00dd000600584bd098e13442698007003a04f4041800102fe05d45c6846f001e006c164801300420c7c0aa842d04a2037a010c32b019e2dcc18a401b8016001c237800102ea007404184bd098e134c042806301120cac0cd81190629001e005801d097a1344041800102ea05fc0078b8d000e0c5418f802100362d3c25940218106001c18a85f9003a0c7c176800b098e00040e3817f097a134c20a8b4f03aa129c2f1845919da00fc0108111020208a2010c00b09a61344041801d00022e340ba817f098e071c0d984bd001e001c18f80ab05da05f415e843f08fe047c02681610a4211845288a4907da057c077802d024227ca007c07102ee0cac5a783148003002c0008069060e11e43064001803a0004190800796ee01ba000c001010e020c00584bd000e046c05c819b062a10b41288083001612f426384d30231001e0438083001602f421783150199000600584bd09a6007402f832100022efc2a4800e8003000402f800b003a064c003801b882a011c21c40078002007402f800b097a0c84192817b0272021c04184c709a60b3c0f5803f16ee02cc01c80a1000d000602f800b097a00740c98321064a05ec09c808709a6300420a81cb0046008400c801b000201b4203841306b2074c678800e8003020c00e8c01004206cc00584bd06420c940bd8139098e134c16781eb007e2ddc05980390002029c10d838680bf021c00584bd09a6023c08d805f010e023c08d80b70106002c269801d062a17e41ea80a30182179c20a8439080e17040238335013e0972060c08f0016134c04380830236007418f830b062a12f42638063082a10e45a7851106de0442051c0af0236007418f800b030603c40878cb9059e00fc0fc82290bd20382047c00b09a200746838c010036023c11e833700c60892047c01d1802006c00c80230016105409a84d1097a01bc2fc8b4f01460c7c5b98223010e020c00584bd098e134c00e80f3011e0442051c5f904460b3c0fa832a810f020c0518087190d029e0508488814701bc041800b003a028c08a8063169e0252051c08300ea060a008c011045d028611486230c520f2a043cb4f00dd020e0058b6300d101be0058069897a09da020ca8d145e054c56a40378c42148a00ec01d006e0c8c5bb811d003900960ed8292803b002c01b825509a6131c25e80df06522d3c5b182ed060e00740cd80d7021a23ac4c388290352248a00ec00b09a612f406f8b63006e00942638329060e071c04385f9003a105461a84390c12028425385e3032e010200ec025171e01a467380db1a0e002c20a803709a6131c25e84d101be0ca42fc83070622071c1998149010e01bc00e8455046e01065388bba804b002c01b802509a612f426880df169e10145b181df015a03542b785ed0bd602dc070846f08e2010414e40259a0e002c01b84d3098e12f426880df16e617e45a780bd16c6077c19482ed060e060c06082430756009407e801b16ae029c5fb82410bc6182402e83fb0189009600580370652134c25e80df16c6341c0c18b4f09a2131c03380a3181e037c2fc84330c120904012839e80df0acc2f380bd03ee101c0348067038a0d7a01dc34b087100de193832d0326048c1578b4f00161054188830705da049c0ca84d3098e13440ba817b006e11240cd80d7007601bc21681110086044c041820d021a248c4d5898711d621540858828809704244cb403782462d3c196819500161344202817902f605d4263832703260abc20a8311060e0bb4093819109a610e40258037007e07b40b48110806f002c26884c7022204a43168621072e00da094c405045215bc1c441018c5a040208ec11d0015049e19683270246064407e8b630042303c3048433030d048e005832d023b065413b40b7816e0ea208ccb4f0223035c1c6810d8c4620dc4cb88fd0213030c4974037809a0e343108b4f06e609ec42d88f1117200dc41740bd8bf202f2080c621067d038618985a880132acc52c8b2f162a002459340b18bd60402037c06f01c100e6244804d01620a0425683ad00720ee205ec44b0b4101ce0b3816313a501be1db821d0392078403980bd00de2822079c135058103c608a8182816b) (ReplayFast.packedGroup 6 0x5c012800f0412133426a80190e921d0c01c875d18a21d1c07a874a8033002c00b8035000a026c316862b0ee1005e0108034802700d401e8000801f004c0ba80350016001404d849f0926003c251874c8027007c01a80010016015c02a805900b6005c1ea801319a6009200bc01f0032005c26682a6803f00d4000805500b230a401d8263003e00d401f8000807700d4000826f00160014022803b014a0d4c26b403f82ea051a005c03500020054184800a800b12f401a800516ee09da01cc74900721d1a01ec2c7008500ee1ad82e3068500e61a7875c806b00d439e801b0e761cfc3108738806b1ce4313873a800f18b431280068067006c07f403180621f54026803100360df2018c005181900b64d4846501ad00a626980028047119c000402186f2000200dcbdf00361f743ef862d09861f4a00dc0290e2600b401a821903fe008c2e6801b0f420de463b8c690f320bbc2a185730b1a00842e282690f7e134c3e3803117521f32018c34f09f217dc20883950e16041437d86c5013a14ba00dc4d3004600b400d803118ee163460784ab0c5a1ef2018c62d09861e7a00dc0350abe15d4011802903fe00b427c85f700361e7420486ef16a20e3c5a7879a80370f4c0118527006a157c2ba84f9005231dc63485430042096c5a78ba717520fbc2cf80030e0a006c1b48030804700a401a81ff005a17dc06b87a318ee16343e084d30f9200cc0114035806a00b40148b630bee1dfc63b8c690b1a10843c180390f0a12ec262878900361e1a01cc033169e1e02016c02d16c61e2c3c684c30c5a1e2201acb630f1500b62ec84f9005217dc0ff802d004215fc0db8317169e00e42b2803b006a00f42a08393071e1f3426487be807b18dc34d8bdd020d00d60db80348077035c12d813305da2dda01cc1b70f661ed401ac28b0d120aaa016c02d09862d3c3d987b50c5a1ec2018cb4f0f5d00b65da802903fe17dc0168031006a14640148039099a1f3201cc5f7176a00c401a80330072132428a40398c5a1f0201ac7d50f8a1f2c01984c90f7900c65da84b5097e1f0c3e680330f7500b62b28bb503fe00b401a80310822130c3e240358aea130c3ea403189f20d243728b49091a303a016c393176a13e42fb802d01ae1f242ba8c12805b2ed428b841b0c5a13543df40298e2600a45d287a480531c4c0dc401b96c60084316878d0abe006c011cb4f0f69006e00d86fd09a61f2200dc393040217d431a801b17be1f7a010c513174a00843ca400f893a003a004c4970011006e27c857f0c89002600d8595001100863cb86270f25007e181832a803b26e41a7897e8037050404b401589b212f401740118022035c3f2861b0fc5004600882a88027121c0094011805618843f3400f893e1d12005c4d9097a007a004c2f50351001600284d300d10016002817b000a01a45ef832106460004181830f00be0bb40ba81790136133426a8029001e004414a800919e2063401f400980122f7c00a400997be32941df81cd001213740054009803a0022008c02901362f7c008801b002b0054246800b878202a4069862d08ca002a00dcb65077e00fc2dd81e6802b0f0400e80d301f218b41d78b3e802300a404d8bdf019632941c183bf087a0bdc00e83c1004201042f680d2801f2f7c176846300d6006c1df80d7075e18a4005c0d702d602a44ac8995006226d2003c83b12662404061899a800b0014000830f0029001600880050002003c14a828d0522001c187805f065a002c215842f0b820f5406f84d3199e185c04d8079078e03ec0c1824303420e642ab83bd097200e401d400b8002003c148832d0022001402f806909a6135404d800b00ea031c0c180d918d20d5c15a400b80ba0b44005803d055900562fd80de8023000418780110962133406f401180020c3c00280110456037c26984cd09aa026c01a8405024a0f04075801b08810046000806d001d0016000800f052a0014007800100d2134c26a8295061e0b9c04d840507f610c409b853f0a05003e003800106060c3c02f800f00ea01a42fd84cd09a6135404d801103060054011808d00f600f402383c70b1e019c032802c808f045c1fd84ed09c204c429f80bb1615008e034800f00be000418784cd09a60c0c0038011002a01d40c184d30bf60cb416380dd0c2e082a00ac4b1012a0204011401189a613342fd8177002a03240088617078e008e023809a801f0004187802300d21334258806f001d00761e0808b0c5a034a007c001061e008c03484cd0962001c181805f065a2f7c00e80af015a003c02482610076067c15080b4809302bc5ef8b7d00a500765ef84cd02fe071c024858f04c20072024cbdf096212445388bd6801f00a4007818102c900b60f781dd04c5008e003800106060c3c05c817f02fa07640118063099a134c01481c7013600b418f824d02de0f0411c8469011500b6000802903b20c3c048832d17be00ec01682a301260912007c26d199e0ad4021807f0535001e000800f0522001c2a785530a920b14196400f80be001c612854f0aa615241978075058a0004187800f078601240c180511602018419682c701d901962dd826d198101260008303090e08bc17080d1088e0122007c05f000e30942a78001061e037c2698619009232b2003c55300020c0c187806500e20c7c0078073051a)) (q (ReplayFast.packedGroup 4 0x135400c801d09860024266800f0022104405d851c804f009c16f40118042003c008801d0032106c0094009801200b2012c0090115008600489a8803f00243f1401d801225ea00dc009117900660048958802f002442f4015801223ea009c00913690046004892c801f00244ca400d938600265d28008800f003400384c306c1001e0038013002a26e4008800d002e25fc26184d5009a25741fb801d099a003c4cc401789a6003200acbdf001900460068007002615d42bd89b90846218a007c5d701ca1374235400d800e004c00880150a61001e00684bd0c4e003c31080070c5a00bc3f5400f898600363168621000e00a4298400b81be0026006800b00020022006cbab000e184c00c400b8bf208d400180070c46004a003c0070013006c2b38ba70019001e00b8007003626ac003801b006226345d588f100162d8c004882e800f006c003801f16c620da003c00f094a2eac00d821900160e84003401f8c5a004a005c00b0037008400d400b8c022d3c005800102562d3c4978283002700845d2804d0026035a003c0070805006601b80d70c460e32003c0bf000e012a00bc4ab001f334c000400d801e0fc400780370019003e3ea8361001d004e00d836c801f00cc3ec400d8c5a1fa2005c7b700361ee2002c00d000a00d4005809b0026) (q (ReplayFast.packedGroup 2 0x130c0278008800712f4000c00300160002001c0050005002e26982ba80131f940158000800b0f04000c01f0026003400484cf0032177c00880210016003c0118001176a006c0028017002a009410080268027004c008c4bd0011002e263800980221364004800a802706bc0104011809e007a004cbdf0026) (ReplayFast.packedGroup 0 0x1c001800109b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18720 : (runProg 6 (evenMask 217) (s18720,get4 s18720 0) p18720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h64 h78 h79 h95 h96 h106 h111 h114 h120 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s18720 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5104,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1038 53),Z6769,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2067,Z3158⟩,⟨⟨(R u65 Z219 65),Z5398,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,Z7078,Z1288,Z1288⟩,Z2320,Z3505⟩,⟨⟨(R Z514 u15 15),(R Z5585 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1520,(R Z7457 u95 95),Z1520,Z1520⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),Z3809⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z5815 u124 124),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,(R u68 Z1854 68),(R u53 Z2820 53),(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5169 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R Z6809 u95 95),Z1100,Z1100⟩,(R u121 Z2126 121),(R u64 Z3269 64)⟩,⟨⟨(R u79 Z316 79),Z5457,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1346,Z7168,Z1346,Z1346⟩,Z2368,Z3591⟩,⟨⟨(R u4 Z555 4),Z5688,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1644 96),Z7647,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2661 u113 113),Z3876⟩,⟨⟨(R Z859 u113 113),(R Z5844 u124 124),(R Z859 u113 113),(R Z859 u113 113)⟩,Z1924,(R u57 Z2914 57),(R (R Z4809 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5215,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,Z6870,Z1158,Z1158⟩,Z2198,Z3355⟩,⟨⟨(R u68 Z366 68),(R Z5506 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1397,(R Z7298 u95 95),Z1397,Z1397⟩,(R u111 (R u79 Z2436 79) 111),Z3675⟩,⟨⟨Z609,(R Z5728 u120 120),Z609,Z609⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z7792 u95 95),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R u53 Z2736 53),(R Z4177 u124 124)⟩,⟨⟨Z954,(R (R Z5870 u120 120) u124 124),Z954,Z954⟩,Z1966,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R Z4856 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5309 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1213 96),Z7056,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2239,Z3420⟩,⟨⟨(R u65 Z424 65),Z5559,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1479,(R Z7365 u95 95),Z1479,Z1479⟩,(R u64 Z2468 64),Z3735⟩,⟨⟨Z664,Z5752,Z664,Z664⟩,Z1815,(R u53 Z2761 53),(R (R Z4712 u120 120) u124 124)⟩,⟨⟨(R u4 Z987 4),Z6736,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u111 Z2012 111),(R u121 Z3038 121),(R (R (R Z4898 u78 78) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5114,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),Z6775,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2079 u120 120),Z3204⟩,⟨⟨Z250,Z5402,Z250,Z250⟩,⟨Z1313,Z7114,Z1313,Z1313⟩,Z2328,Z3539⟩,⟨⟨(R Z519 u15 15),(R Z5659 u120 120),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1533,Z7479,Z1533,Z1533⟩,Z2623,Z3833⟩,⟨⟨(R Z780 u15 15),(R Z5820 u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,(R u68 Z1862 68),(R u117 Z2844 117),(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5174 u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,Z6824,Z1114,Z1114⟩,(R u106 Z2166 106),(R u64 Z3276 64)⟩,⟨⟨Z334,Z5476,Z334,Z334⟩,⟨Z1363,(R Z7193 u95 95),Z1363,Z1363⟩,(R u106 Z2385 106),Z3596⟩,⟨⟨(R u4 Z564 4),Z5692,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z7662,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2673,Z3880⟩,⟨⟨(R Z888 u50 50),(R Z5848 u120 120),(R Z888 u50 50),(R Z888 u50 50)⟩,Z1946,(R u57 Z2918 57),(R (R Z4823 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5261,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1174,(R Z6892 u95 95),Z1174,Z1174⟩,(R u111 Z2220 111),Z3375⟩,⟨⟨(R u68 Z373 68),Z5525,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1425 96),Z7305,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u111 Z2441 111),Z3684⟩,⟨⟨(R Z650 u78 78),Z5733,(R Z650 u78 78),(R Z650 u78 78)⟩,(R u114 Z1750 114),(R u117 Z2741 117),(R Z4608 u120 120)⟩,⟨⟨Z966,Z5969,Z966,Z966⟩,Z1971,Z2999,(R (R Z4873 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5320,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),Z7062,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2266 u42 42),Z3427⟩,⟨⟨(R u65 Z431 65),Z5567,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1498,(R Z7414 u95 95),Z1498,Z1498⟩,Z2472,Z3741⟩,⟨⟨Z668,Z5795,Z668,Z668⟩,(R u4 Z1822 4),(R u117 (R u114 Z2785 114) 117),(R Z4716 u120 120)⟩,⟨⟨(R u68 Z1002 68),Z6742,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2022,(R u64 Z3069 64),(R (R Z4902 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5147,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1065 117),Z6782,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u57 Z2095 57),(R Z3208 u128 128)⟩,⟨⟨Z277,(R Z5413 u120 120),Z277,Z277⟩,⟨Z1326,(R Z7128 u95 95),Z1326,Z1326⟩,Z2351,Z3545⟩,⟨⟨(R u79 Z532 79),Z5673,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1541 96),Z7568,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2645,Z3840⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5829 u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R u53 Z1877 53),(R u117 Z2848 117),(R Z4777 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5184 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1126,Z6835,Z1126,Z1126⟩,(R u106 Z2177 106),Z3323⟩,⟨⟨(R u4 Z341 4),Z5489,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1387,Z7236,Z1387,Z1387⟩,(R Z2398 u78 78),Z3632⟩,⟨⟨(R u68 Z581 68),(R Z5705 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1663 1),Z7718,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2724 53),Z3884⟩,⟨⟨(R u114 Z908 114),Z5852,(R u114 Z908 114),(R u114 Z908 114)⟩,Z1950,(R u57 Z2926 57),(R Z4842 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5283,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1180 u95 95),(R Z6937 u95 95),(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z2224,Z3384⟩,⟨⟨Z387,(R Z5538 u120 120),Z387,Z387⟩,⟨Z1450,Z7339,Z1450,Z1450⟩,(R u111 (R u79 Z2445 79) 111),Z3721⟩,⟨⟨Z656,Z5737,Z656,Z656⟩,Z1787,(R u117 Z2749 117),(R Z4661 u124 124)⟩,⟨⟨Z970,Z6456,Z970,Z970⟩,Z1976,(R u57 Z3003 57),(R Z4881 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5339,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1270 121),Z7069,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u106 Z2272 106),Z3469⟩,⟨⟨Z452,Z5571,Z452,Z452⟩,⟨Z1506,Z7432,Z1506,Z1506⟩,(R u111 Z2485 111),Z3787⟩,⟨⟨Z672,Z5800,Z672,Z672⟩,(R u4 Z1831 4),(R u117 Z2789 117),(R Z4724 u124 124)⟩,⟨⟨(R u68 Z1010 68),Z6751,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2033,(R u57 (R u53 Z3110 53) 57),Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5163,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z6788,Z1076,Z1076⟩,(R u121 (R u106 Z2117 106) 121),(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R Z303 u15 15),Z5417,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1337 u122 122),(R Z7140 u95 95),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2358,Z3578⟩,⟨⟨Z546,Z5680,Z546,Z546⟩,⟨Z1566,(R Z7643 u95 95),Z1566,Z1566⟩,Z2649,Z3868⟩,⟨⟨(R u65 Z840 65),(R Z5835 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 Z1903 117),(R u64 Z2876 64),(R (R Z4795 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5190 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,(R Z6850 u95 95),Z1137,Z1137⟩,(R (R u106 Z2186 106) u122 122),Z3341⟩,⟨⟨(R u4 Z351 4),Z5493,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1392 u95 95),Z7294,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u111 Z2432 111),Z3642⟩,⟨⟨(R u68 Z589 68),(R Z5722 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),(R Z7772 u95 95),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2729 53),(R (R Z4036 u78 78) u120 120)⟩,⟨⟨Z938,(R Z5866 u124 124),Z938,Z938⟩,Z1961,(R u121 Z2937 121),(R Z4848 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5296,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1185,(R Z7004 u95 95),Z1185,Z1185⟩,(R u111 Z2232 111),Z3413⟩,⟨⟨(R u65 Z415 65),(R Z5555 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1470,(R Z7353 u95 95),Z1470,Z1470⟩,Z2454,Z3727⟩,⟨⟨Z660,(R Z5748 u120 120),Z660,Z660⟩,Z1799,Z2753,Z4668⟩,⟨⟨(R u4 Z980 4),Z6727,(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2003 u47 47),(R u57 Z3014 57),(R Z4887 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5370 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1277 121),(R Z7073 u95 95),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2304,Z3493⟩,⟨⟨Z469,(R (R Z5581 u120 120) u124 124),Z469,Z469⟩,⟨Z1510,Z7449,Z1510,Z1510⟩,(R u57 (R u53 Z2518 53) 57),Z3803⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z5811 u120 120) u124 124),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,(R u4 Z1838 4),(R u53 Z2809 53),Z4730⟩,⟨⟨(R u68 Z1016 68),Z6764,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2040,(R u121 (R u117 Z3136 117) 121),Z5086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5111 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1043 53),(R Z6770 u95 95),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2071,(R u64 Z3169 64)⟩,⟨⟨Z225,(R Z5399 u120 120),Z225,Z225⟩,⟨Z1302,Z7080,Z1302,Z1302⟩,(R Z2321 u47 47),Z3527⟩,⟨⟨(R Z515 u15 15),Z5586,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1527 96),Z7474,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3823⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5816,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,(R u68 Z1857 68),(R u53 Z2821 53),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5170,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,Z6813,Z1101,Z1101⟩,(R u121 Z2128 121),(R u64 Z3270 64)⟩,⟨⟨(R u79 Z321 79),Z5459,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1347,Z7175,Z1347,Z1347⟩,(R u106 Z2379 106),Z3593⟩,⟨⟨(R u4 Z557 4),(R Z5689 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1646 96),Z7648,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2665 u113 113),Z3877⟩,⟨⟨Z864,Z5845,Z864,Z864⟩,Z1937,(R u57 Z2915 57),(R (R Z4810 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5219 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,Z6872,Z1161,Z1161⟩,(R Z2210 u47 47),Z3357⟩,⟨⟨(R u68 Z367 68),(R Z5507 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1398,Z7301,Z1398,Z1398⟩,(R u111 (R u79 Z2437 79) 111),Z3677⟩,⟨⟨(R u79 Z637 79),(R Z5729 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1738 u42 42) u50 50),Z7833,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,(R u117 Z2737 117),(R Z4356 u120 120)⟩,⟨⟨Z956,(R Z5871 u120 120),Z956,Z956⟩,Z1968,(R u57 Z2947 57),(R Z4868 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5310 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1231 u120 120),Z7057,(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z2242,Z3422⟩,⟨⟨(R u65 Z427 65),(R Z5562 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u95 95),(R Z7366 u95 95),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2469,Z3737⟩,⟨⟨Z665,Z5789,Z665,Z665⟩,Z1816,(R u53 Z2762 53),(R Z4713 u120 120)⟩,⟨⟨(R u4 Z989 4),Z6737,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2013,(R u121 Z3039 121),(R (R Z4899 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5131,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1059 117),Z6777,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2080 u120 120),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z251,(R Z5408 u120 120),Z251,Z251⟩,⟨Z1316,Z7116,Z1316,Z1316⟩,Z2346,Z3540⟩,⟨⟨(R u79 Z520 79),(R Z5660 u124 124),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1535,Z7484,Z1535,Z1535⟩,Z2634,Z3835⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z5821,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,(R u68 Z1863 68),(R u117 Z2845 117),(R (R Z4764 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5175 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1116,Z6825,Z1116,Z1116⟩,(R u106 Z2169 106),(R u64 Z3278 64)⟩,⟨⟨(R u4 Z335 4),(R Z5478 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1375,Z7198,Z1375,Z1375⟩,(R u106 Z2386 106),Z3613⟩,⟨⟨(R u68 Z574 68),(R (R Z5702 u120 120) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z7674,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,(R (R Z2717 u120 120) u124 124),Z3881⟩,⟨⟨(R u114 Z894 114),(R Z5849 u120 120),(R u114 Z894 114),(R u114 Z894 114)⟩,Z1947,(R u57 Z2920 57),(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5265 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1176 u95 95),Z6897,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u111 Z2221 111),Z3376⟩,⟨⟨(R u68 Z378 68),(R Z5528 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1426 96),(R Z7323 u95 95),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u111 (R u79 Z2442 79) 111),Z3686⟩,⟨⟨Z653,(R Z5734 u120 120),Z653,Z653⟩,(R u114 (R u106 Z1755 106) 114),(R u117 Z2743 117),(R Z4636 u120 120)⟩,⟨⟨Z967,Z6009,Z967,Z967⟩,Z1972,(R u57 Z3000 57),(R Z4876 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5333,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),Z7063,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2267,Z3428⟩,⟨⟨Z436,(R Z5568 u120 120),Z436,Z436⟩,⟨(R Z1499 u95 95),Z7424,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u64 Z2473 64),Z3756⟩,⟨⟨Z669,Z5797,Z669,Z669⟩,(R u4 Z1825 4),(R u117 (R u114 Z2786 114) 117),(R Z4718 u120 120)⟩,⟨⟨(R u68 Z1004 68),Z6743,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2026,(R u64 Z3070 64),(R Z4903 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5158,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),Z6783,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u57 Z2097 57),Z3211⟩,⟨⟨(R Z279 u78 78),(R Z5414 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1328,Z7133,Z1328,Z1328⟩,Z2352,Z3550⟩,⟨⟨Z535,(R Z5676 u120 120),Z535,Z535⟩,⟨Z1544,(R Z7588 u95 95),Z1544,Z1544⟩,Z2646,Z3854⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5832 u120 120) u124 124),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,(R u53 Z1879 53),(R u64 Z2867 64),(R (R Z4780 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5187 u120 120) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R Z6839 u95 95),Z1129,Z1129⟩,(R u106 Z2180 106),Z3331⟩,⟨⟨(R u4 Z345 4),(R Z5490 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1388 u95 95),(R Z7260 u95 95),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u111 Z2429 111),Z3633⟩,⟨⟨(R u68 Z583 68),(R Z5706 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1680,Z7719,Z1680,Z1680⟩,(R u53 Z2725 53),Z3885⟩,⟨⟨Z911,(R (R Z5863 u120 120) u124 124),Z911,Z911⟩,Z1954,(R u57 Z2927 57),(R (R Z4845 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5284,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1181 u95 95),Z6942,(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2225,Z3385⟩,⟨⟨(R u1 Z389 1),(R Z5539 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1458,Z7341,Z1458,Z1458⟩,(R u111 (R u79 Z2446 79) 111),Z3722⟩,⟨⟨Z657,(R Z5743 u120 120),Z657,Z657⟩,Z1788,(R u117 Z2750 117),(R Z4662 u124 124)⟩,⟨⟨(R u4 Z973 4),Z6713,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1977,(R u57 Z3011 57),(R Z4884 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5359 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),Z7070,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2275,Z3470⟩,⟨⟨Z461,(R Z5577 u120 120),Z461,Z461⟩,⟨Z1507,Z7438,Z1507,Z1507⟩,(R u111 Z2487 111),Z3789⟩,⟨⟨Z676,Z5801,Z676,Z676⟩,(R u4 Z1833 4),Z2806,(R Z4726 u124 124)⟩,⟨⟨(R u68 Z1012 68),(R Z6755 u95 95),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2034,(R u57 (R u53 Z3116 53) 57),Z5081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5164,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z6789,Z1088,Z1088⟩,(R u121 (R u106 Z2119 106) 121),(R u64 Z3265 64)⟩,⟨⟨Z304,Z5424,Z304,Z304⟩,⟨(R Z1338 u122 122),(R Z7141 u95 95),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2362,Z3579⟩,⟨⟨(R u4 Z548 4),(R Z5683 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,Z7644,Z1568,Z1568⟩,Z2658,Z3873⟩,⟨⟨(R u65 Z845 65),(R Z5836 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 Z1905 117),(R u64 Z2877 64),(R Z4801 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5191 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,(R Z6851 u95 95),Z1146,Z1146⟩,(R (R u106 Z2187 106) u122 122),Z3351⟩,⟨⟨(R u4 Z352 4),(R (R Z5503 u120 120) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1393 u95 95),Z7295,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u111 Z2433 111),Z3651⟩,⟨⟨(R u68 Z590 68),Z5723,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1706 u113 113),(R Z7782 u95 95),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2731 53),(R (R Z4040 u78 78) u124 124)⟩,⟨⟨Z941,(R Z5867 u124 124),Z941,Z941⟩,Z1963,(R u121 Z2938 121),(R Z4851 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5297,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1186,Z7049,Z1186,Z1186⟩,(R u111 Z2233 111),Z3415⟩,⟨⟨(R u65 Z418 65),(R Z5556 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1471,Z7358,Z1471,Z1471⟩,Z2465,Z3729⟩,⟨⟨Z661,(R Z5749 u120 120),Z661,Z661⟩,Z1802,(R u53 Z2755 53),Z4672⟩,⟨⟨(R u4 Z982 4),Z6732,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2007,(R u57 Z3015 57),(R Z4888 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5393 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),Z7075,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2316 u47 47),Z3498⟩,⟨⟨(R u106 Z476 106),(R Z5582 u120 120),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1517,(R Z7454 u95 95),Z1517,Z1517⟩,(R u114 Z2599 114),Z3805⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z5812 u120 120),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,(R u68 Z1848 68),(R u53 Z2810 53),Z4732⟩,⟨⟨Z1023,Z6766,Z1023,Z1023⟩,Z2044,(R u121 (R u117 Z3142 117) 121),Z5087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5112 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1053 117),Z6773,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2077 u120 120),(R u64 Z3170 64)⟩,⟨⟨Z248,(R Z5400 u124 124),Z248,Z248⟩,⟨Z1310,Z7108,Z1310,Z1310⟩,(R u111 Z2323 111),Z3531⟩,⟨⟨Z517,Z5655,Z517,Z517⟩,⟨(R u96 Z1528 96),Z7475,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),Z3826⟩,⟨⟨Z773,Z5818,Z773,Z773⟩,(R u68 Z1859 68),(R u53 Z2822 53),(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5171,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z6819,Z1108,Z1108⟩,(R u106 Z2163 106),(R u64 Z3272 64)⟩,⟨⟨(R u79 Z327 79),(R Z5461 u124 124),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1349,(R Z7179 u95 95),Z1349,Z1349⟩,(R u106 Z2380 106),Z3594⟩,⟨⟨(R u4 Z560 4),(R Z5690 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1649 96),Z7650,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2666,Z3878⟩,⟨⟨Z875,Z5846,Z875,Z875⟩,Z1939,(R u57 Z2916 57),(R Z4819 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5228,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,Z6879,Z1165,Z1165⟩,(R Z2215 u47 47),Z3359⟩,⟨⟨(R u68 Z371 68),Z5508,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1415 u32 32),Z7302,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u111 Z2439 111),Z3682⟩,⟨⟨(R u79 Z639 79),Z5730,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u114 Z1744 114),Z7838,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u117 Z2739 117),Z4508⟩,⟨⟨Z961,(R Z5872 u124 124),Z961,Z961⟩,Z1969,(R u57 Z2950 57),(R Z4869 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5311 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,Z7058,Z1235,Z1235⟩,Z2248,Z3424⟩,⟨⟨(R u65 Z428 65),(R Z5563 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u95 95),Z7384,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u64 Z2470 64),Z3738⟩,⟨⟨Z666,(R Z5792 u120 120),Z666,Z666⟩,Z1817,(R u53 Z2763 53),(R Z4714 u120 120)⟩,⟨⟨(R u4 Z990 4),Z6738,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u111 Z2020 111),(R u121 Z3040 121),(R (R Z4900 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5141,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),Z6780,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2081 u120 120),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z275 u78 78),(R Z5409 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1320,(R Z7119 u95 95),Z1320,Z1320⟩,Z2348,Z3542⟩,⟨⟨(R u79 Z525 79),Z5661,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u96 Z1537 96),Z7502,(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2635,Z3837⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5822,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u68 Z1864 68),(R u117 Z2846 117),(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5176,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1121,Z6827,Z1121,Z1121⟩,(R u106 Z2173 106),(R u64 Z3281 64)⟩,⟨⟨(R u4 Z339 4),Z5479,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1376,Z7228,Z1376,Z1376⟩,Z2388,Z3620⟩,⟨⟨(R u68 Z577 68),(R Z5703 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z7683,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,(R u53 Z2722 53),Z3882⟩,⟨⟨Z895,(R Z5850 u124 124),Z895,Z895⟩,Z1948,(R u57 Z2921 57),(R Z4838 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5266,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1177 u95 95),Z6928,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u111 Z2222 111),Z3380⟩,⟨⟨(R u68 Z379 68),(R Z5529 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1431 96),Z7333,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u111 (R u79 Z2443 79) 111),Z3689⟩,⟨⟨Z654,(R Z5735 u124 124),Z654,Z654⟩,Z1765,(R u117 Z2744 117),Z4644⟩,⟨⟨Z968,Z6013,Z968,Z968⟩,Z1973,(R u57 Z3001 57),(R (R Z4879 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5336 u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1265 121),Z7064,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2268 u42 42),Z3430⟩,⟨⟨Z440,(R Z5569 u124 124),Z440,Z440⟩,⟨Z1500,Z7428,Z1500,Z1500⟩,(R u64 Z2474 64),Z3763⟩,⟨⟨Z670,(R Z5798 u120 120),Z670,Z670⟩,(R u4 Z1827 4),(R u117 Z2787 117),(R Z4720 u120 120)⟩,⟨⟨(R u68 Z1006 68),Z6744,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2031,(R u64 Z3071 64),(R Z5070 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5161 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R Z6784 u95 95),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u121 (R u106 Z2112 106) 121),(R Z3237 u47 47)⟩,⟨⟨(R Z280 u78 78),(R Z5415 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1331,(R Z7138 u95 95),Z1331,Z1331⟩,Z2356,Z3566⟩,⟨⟨(R u79 Z538 79),(R Z5677 u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1551 u78 78),(R Z7600 u95 95),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2647,Z3861⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5833 u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,(R u53 Z1885 53),(R u64 Z2868 64),(R (R Z4781 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5188 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1134,Z6842,Z1134,Z1134⟩,(R (R u106 Z2183 106) u122 122),Z3337⟩,⟨⟨(R u4 Z346 4),(R Z5491 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1389 u95 95),Z7281,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u111 Z2430 111),Z3637⟩,⟨⟨(R u68 Z586 68),Z5707,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),Z7728,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2726 53),Z3886⟩,⟨⟨Z917,(R Z5864 u120 120),Z917,Z917⟩,Z1957,(R u57 Z2928 57),(R (R Z4846 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5294 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,Z6961,Z1182,Z1182⟩,(R u111 Z2226 111),Z3386⟩,⟨⟨(R u1 Z392 1),Z5540,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1459,(R Z7344 u95 95),Z1459,Z1459⟩,(R u111 (R u79 Z2447 79) 111),Z3725⟩,⟨⟨Z658,Z5746,Z658,Z658⟩,Z1789,(R u117 Z2751 117),(R Z4663 u124 124)⟩,⟨⟨(R u4 Z976 4),Z6716,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1984,(R u57 Z3012 57),(R (R Z4885 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5362,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1274 121),Z7071,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2293 u124 124),Z3471⟩,⟨⟨(R Z462 u42 42),(R Z5578 u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1508,Z7439,Z1508,Z1508⟩,Z2495,Z3791⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z5807 u120 120),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,(R u4 Z1836 4),(R u53 Z2807 53),(R Z4728 u124 124)⟩,⟨⟨(R u68 Z1013 68),Z6759,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2036,(R u57 (R u53 Z3122 53) 57),(R Z5084 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5165,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z6791,Z1095,Z1095⟩,(R u121 Z2123 121),(R u64 Z3266 64)⟩,⟨⟨(R Z306 u15 15),(R Z5428 u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1339 u122 122),Z7159,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2363,Z3586⟩,⟨⟨(R u4 Z551 4),(R Z5684 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1571,Z7645,Z1571,Z1571⟩,Z2659,Z3874⟩,⟨⟨(R u65 Z849 65),Z5837,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 Z1907 117),(R u64 Z2879 64),(R Z4804 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5192,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,(R Z6852 u95 95),Z1151,Z1151⟩,(R (R u106 Z2188 106) u122 122),Z3352⟩,⟨⟨(R u68 Z361 68),(R Z5504 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1394,Z7296,Z1394,Z1394⟩,(R u111 (R u79 Z2434 79) 111),Z3671⟩,⟨⟨(R u68 Z592 68),Z5724,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,(R Z7783 u95 95),Z1712,Z1712⟩,(R u53 Z2732 53),(R Z4044 u78 78)⟩,⟨⟨Z942,Z5868,Z942,Z942⟩,Z1964,(R u121 Z2941 121),(R Z4852 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5307 u120 120) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1207 u32 32),Z7053,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u111 Z2234 111),Z3417⟩,⟨⟨(R u65 Z421 65),Z5557,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1472,(R Z7362 u95 95),Z1472,Z1472⟩,(R u64 Z2466 64),Z3732⟩,⟨⟨Z662,(R Z5750 u124 124),Z662,Z662⟩,Z1813,(R u53 Z2756 53),(R Z4696 u120 120)⟩,⟨⟨(R u4 Z984 4),Z6733,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u111 Z2008 111),(R u121 Z3036 121),(R (R Z4894 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5394 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),Z7076,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2318 u47 47),Z3501⟩,⟨⟨(R Z487 u78 78),(R Z5583 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1518,(R Z7455 u95 95),Z1518,Z1518⟩,(R u114 Z2602 114),Z3806⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z5813 u120 120),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,(R u68 Z1851 68),(R u53 Z2818 53),(R Z4751 u78 78)⟩,⟨⟨(R u53 Z1027 53),Z6767,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2053,(R u121 (R u117 Z3148 117) 121),Z5095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5113,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1056 117),Z6774,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2078,Z3183⟩,⟨⟨Z249,Z5401,Z249,Z249⟩,⟨Z1311,Z7112,Z1311,Z1311⟩,(R u111 Z2325 111),Z3533⟩,⟨⟨(R Z518 u15 15),Z5656,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1530 96),Z7477,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2613,Z3830⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5819 u120 120),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,(R u68 Z1860 68),(R u117 Z2843 117),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5173,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,Z6823,Z1110,Z1110⟩,(R u106 Z2164 106),(R u64 Z3275 64)⟩,⟨⟨Z330,Z5462,Z330,Z330⟩,⟨Z1358,Z7189,Z1358,Z1358⟩,Z2382,Z3595⟩,⟨⟨(R u4 Z561 4),Z5691,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z7655 u95 95),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2671,Z3879⟩,⟨⟨Z885,(R (R Z5847 u120 120) u124 124),Z885,Z885⟩,Z1945,(R u57 Z2917 57),(R (R Z4822 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5232 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1167,Z6886,Z1167,Z1167⟩,(R u111 Z2216 111),Z3373⟩,⟨⟨(R u68 Z372 68),Z5521,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1421 96),Z7303,(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u111 (R u79 Z2440 79) 111),Z3683⟩,⟨⟨(R u79 Z641 79),Z5731,(R u79 Z641 79),(R u79 Z641 79)⟩,(R u114 (R u106 Z1746 106) 114),(R u117 Z2740 117),(R Z4540 u120 120)⟩,⟨⟨Z964,Z5965,Z964,Z964⟩,Z1970,(R u57 Z2953 57),(R (R Z4872 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5312,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R Z7059 u95 95),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2264 u42 42),Z3425⟩,⟨⟨(R u65 Z430 65),Z5564,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u95 95),Z7386,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u64 Z2471 64),Z3739⟩,⟨⟨Z667,(R Z5793 u124 124),Z667,Z667⟩,Z1818,(R u117 (R u114 Z2784 114) 117),(R Z4715 u120 120)⟩,⟨⟨(R u68 Z999 68),(R Z6739 u95 95),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u111 Z2021 111),(R u121 Z3041 121),(R (R Z4901 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5145 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1064 117),Z6781,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2082 u120 120),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z276 u78 78),(R (R Z5412 u120 120) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1325,Z7124,Z1325,Z1325⟩,Z2350,Z3543⟩,⟨⟨(R u79 Z526 79),Z5662,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1539 96),(R Z7522 u95 95),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2639,Z3839⟩,⟨⟨(R Z784 u32 32),(R Z5828 u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,(R u53 Z1874 53),(R u117 Z2847 117),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5177,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1124,(R Z6830 u95 95),Z1124,Z1124⟩,(R u106 Z2175 106),(R u64 (R Z3289 u32 32) 64)⟩,⟨⟨(R u4 Z340 4),Z5481,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1377,Z7232,Z1377,Z1377⟩,(R u106 Z2391 106),Z3625⟩,⟨⟨(R u68 Z580 68),(R Z5704 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7700 u95 95),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u53 Z2723 53),Z3883⟩,⟨⟨Z901,(R Z5851 u124 124),Z901,Z901⟩,Z1949,(R u57 Z2922 57),(R Z4841 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5282 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1179 u95 95),Z6934,(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2223,Z3382⟩,⟨⟨Z384,Z5535,Z384,Z384⟩,⟨(R Z1444 u124 124),Z7337,(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u111 Z2444 111),Z3719⟩,⟨⟨Z655,Z5736,Z655,Z655⟩,Z1782,(R u117 Z2745 117),(R Z4660 u120 120)⟩,⟨⟨Z969,Z6453,Z969,Z969⟩,Z1974,(R u57 Z3002 57),(R (R Z4880 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5338,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),Z7066,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u106 Z2270 106),Z3451⟩,⟨⟨Z446,Z5570,Z446,Z446⟩,⟨Z1505,Z7430,Z1505,Z1505⟩,(R u111 Z2481 111),Z3786⟩,⟨⟨Z671,(R Z5799 u124 124),Z671,Z671⟩,(R u4 Z1828 4),(R u117 Z2788 117),(R Z4722 u124 124)⟩,⟨⟨(R u68 Z1008 68),Z6746,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2032,Z3072,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5162 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,Z6787,Z1070,Z1070⟩,(R u121 (R u106 Z2115 106) 121),(R u111 Z3254 111)⟩,⟨⟨(R Z302 u15 15),(R Z5416 u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1336 u122 122),(R Z7139 u95 95),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2357,Z3575⟩,⟨⟨Z543,Z5679,Z543,Z543⟩,⟨Z1564,Z7633,Z1564,Z1564⟩,Z2648,Z3866⟩,⟨⟨(R u1 Z814 1),(R Z5834 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1900 117),Z2871,(R Z4782 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5189 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1135,Z6844,Z1135,Z1135⟩,(R (R u106 Z2185 106) u122 122),Z3339⟩,⟨⟨(R u4 Z347 4),Z5492,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1390 u95 95),Z7288,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u111 (R u79 Z2431 79) 111),Z3641⟩,⟨⟨(R u68 Z587 68),(R Z5721 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1698 65),Z7755,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2728 53),Z3891⟩,⟨⟨Z935,(R Z5865 u120 120),Z935,Z935⟩,Z1959,(R u57 Z2929 57),(R Z4847 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5295 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1183,Z6972,Z1183,Z1183⟩,Z2230,Z3412⟩,⟨⟨(R u1 Z398 1),Z5552,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1469,Z7349,Z1469,Z1469⟩,(R u111 Z2448 111),Z3726⟩,⟨⟨Z659,(R (R Z5747 u120 120) u124 124),Z659,Z659⟩,Z1790,(R u117 (R Z2752 u113 113) 117),(R Z4664 u124 124)⟩,⟨⟨(R u4 Z978 4),Z6719,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z1998 u47 47),(R u57 Z3013 57),(R (R Z4886 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5369 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1276 121),Z7072,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2295,Z3472⟩,⟨⟨(R Z464 u42 42),Z5580,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1509,Z7440,Z1509,Z1509⟩,Z2498,Z3801⟩,⟨⟨(R u79 Z736 79),Z5809,(R u79 Z736 79),(R u79 Z736 79)⟩,(R u4 Z1837 4),(R u53 Z2808 53),Z4729⟩,⟨⟨(R u68 Z1015 68),Z6760,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2038,(R u57 (R u53 Z3123 53) 57),(R Z5085 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5168 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,Z6801,Z1098,Z1098⟩,(R u121 Z2125 121),(R u64 Z3267 64)⟩,⟨⟨(R u79 Z309 79),Z5447,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1341,Z7161,Z1341,Z1341⟩,Z2364,Z3589⟩,⟨⟨(R u4 Z554 4),Z5685,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1643 96),Z7646,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2660 u113 113),Z3875⟩,⟨⟨(R u65 Z851 65),(R Z5843 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1919,Z2882,(R Z4806 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5201,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1156,Z6863,Z1156,Z1156⟩,Z2189,Z3353⟩,⟨⟨(R u68 Z365 68),(R Z5505 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1396,Z7297,Z1396,Z1396⟩,(R u111 Z2435 111),Z3674⟩,⟨⟨Z599,Z5725,Z599,Z599⟩,⟨(R Z1734 u42 42),(R Z7787 u95 95),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2735 53),(R Z4048 u78 78)⟩,⟨⟨Z952,(R (R Z5869 u120 120) u124 124),Z952,Z952⟩,Z1965,(R u121 Z2944 121),(R (R Z4855 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5308 u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1210 96),Z7055,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2235,Z3418⟩,⟨⟨(R u65 Z422 65),Z5558,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1473,(R Z7364 u95 95),Z1473,Z1473⟩,Z2467,Z3733⟩,⟨⟨Z663,(R Z5751 u124 124),Z663,Z663⟩,Z1814,(R u53 Z2757 53),(R (R Z4710 u120 120) u124 124)⟩,⟨⟨(R u4 Z986 4),Z6735,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2010,(R u121 Z3037 121),(R (R Z4895 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5396,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1282,Z7077,Z1282,Z1282⟩,(R Z2319 u47 47),Z3503⟩,⟨⟨Z493,(R Z5584 u124 124),Z493,Z493⟩,⟨Z1519,(R Z7456 u95 95),Z1519,Z1519⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),Z3808⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z5814 u124 124),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,(R u68 Z1853 68),(R u53 Z2819 53),(R Z4753 u78 78)⟩,⟨⟨(R u53 Z1032 53),Z6768,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2065,(R u121 (R u117 Z3149 117) 121),(R Z5099 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18720 ok18720)
