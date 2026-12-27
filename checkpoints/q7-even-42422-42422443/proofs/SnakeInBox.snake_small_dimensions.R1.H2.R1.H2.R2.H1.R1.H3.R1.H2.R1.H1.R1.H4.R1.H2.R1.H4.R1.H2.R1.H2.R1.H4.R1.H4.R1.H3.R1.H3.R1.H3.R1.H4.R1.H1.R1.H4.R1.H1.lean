import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s21747 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1144040758250029158) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 981880382318886958) (lf 15637881001) (lf 15637881001)) (node (lf 101553310987325458780586000) (lf 1022431474957811738) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211529) (lf 8117360116132747804708) (lf 3211529) (lf 3211529))) (node (node (lf 13624369291) (lf 139650191573046) (lf 13624369291) (lf 13624369291)) (node (lf 797232803100295312) (lf 8043708257722201391158) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 69825364451359) (lf 124807723647038) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178809) (lf 1044949469739221054) (lf 3178809) (lf 3178809))) (node (node (lf 14161240211) (lf 8486322015906839314462) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 9371927886321861476428) (lf 34638710399003) (lf 34638710399003)) (node (lf 614443) (lf 6493974567954688507918) (lf 614443) (lf 614443)) (lf 3391869)) (node (node (lf 122606218043535) (lf 918828889500385324) (lf 122606218043535) (lf 122606218043535)) (node (lf 126457663250566) (lf 1022408384273760268) (lf 126457663250566) (lf 126457663250566)) (node (lf 111830139851395718072385586) (lf 747680005676646422) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 95663954444293))) (node (node (node (lf 1597579) (lf 125354929586206) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9372080992216517935150) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832787653) (lf 1130525562998865952) (lf 14832787653) (lf 14832787653)) (node (lf 3178773) (lf 8117360117232259432486) (lf 3178773) (lf 3178773))) (node (node (lf 81605370651179753903570950) (lf 139651667968076) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538930286613) (lf 100063075106870) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510338081) (lf 1022439174492110918) (lf 6510338081) (lf 6510338081)) (lf 3490125)) (node (node (lf 100066162565254) (lf 86868935573534) (lf 100066162565254) (lf 100066162565254)) (node (lf 68723570810925) (lf 981897975981359182) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941613) (lf 7674692289463813898254) (lf 1941613) (lf 1941613)) (lf 12080021511)) (node (node (lf 12013838499) (lf 1026915279752134700) (lf 12013838499) (lf 12013838499)) (node (lf 14698504331) (lf 1022413881966198798) (lf 14698504331) (lf 14698504331)) (node (lf 8523800679) (lf 936831191234363414) (lf 8523800679) (lf 8523800679)) (lf 100062001020933))) (node (node (node (lf 319495) (lf 100067235512366) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 927840485727911988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610379350171) (lf 124805710331942) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211553) (lf 7674674293757002055728) (lf 3211553) (lf 3211553))) (node (node (lf 2214731791) (lf 138553095848026) (lf 2214731791) (lf 2214731791)) (node (lf 846777897163571348) (lf 9371864826031473524794) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 107598678076771388835266596) (lf 8117243009348296425484) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342685)) (node (node (lf 837756402512576650) (lf 8486285994806401679404) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307647519) (lf 138546787516502) (lf 34638307647519) (lf 34638307647519)) (node (lf 1957999) (lf 7231862348601457147924) (lf 1957999) (lf 1957999)) (lf 917511)) (node (node (lf 88858040197222780681601030) (lf 810743596210094126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8117504253868195217548) (lf 1022418280415428628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16510681272) (lf 8191075029336124031002) (lf 16510681272) (lf 16510681272)) (lf 112157702848519))) (node (node (node (lf 1187975) (lf 12080300084) (lf 1187975) (lf 1187975)) (node (lf 8781442908838841073806) (lf 9371981916323250487348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 138553297944780) (lf 1130525564072607792) (lf 138553297944780) (lf 138553297944780)) (node (lf 3457327) (lf 999900278654746680) (lf 3457327) (lf 3457327))) (node (node (lf 11879587985) (lf 7527046288075924013086) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685277846) (lf 1144016568389992506) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135805189808295) (lf 8191291194421656813580) (lf 135805189808295) (lf 135805189808295)) (lf 3391851)) (node (node (lf 34636696870935) (lf 8486322023603420708908) (lf 34636696870935) (lf 34636696870935)) (node (lf 13624713411) (lf 138546787516512) (lf 13624713411) (lf 13624713411)) (node (lf 16040714415) (lf 8117504222524730900500) (lf 16040714415) (lf 16040714415)) (lf 837764092583575557)) (node (node (lf 7046766631) (lf 837765195719196718) (lf 7046766631) (lf 7046766631)) (node (lf 122609573945487) (lf 1022418280549646358) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523604031) (lf 8560289133987883630618) (lf 8523604031) (lf 8523604031)) (lf 125353386082400)))) (node (node (node (node (lf 286739) (lf 139646903238768) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 981880382721572910) (lf 3959808043) (lf 3959808043)) (node (lf 114912791199888) (lf 1044959918455324698) (lf 114912791199888) (lf 114912791199888)) (node (lf 3326217) (lf 846766894060372004) (lf 3326217) (lf 3326217))) (node (node (lf 9887797105876965343236) (lf 119859250413626) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959873587) (lf 9371873831031705026614) (lf 3959873587) (lf 3959873587)) (node (lf 69825364353055) (lf 138002668585022) (lf 69825364353055) (lf 69825364353055)) (node (lf 3309881) (lf 8560226107782356140102) (lf 3309881) (lf 3309881))) (node (node (lf 10182836929063844724740) (lf 9371783745845017919518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178115550791936065562) (lf 1144026463994642508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2056429) (lf 7674584203072756809742) (lf 2056429) (lf 2056429)) (lf 3359103)) (node (node (lf 999886538786652302) (lf 8486430109994477797420) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7047028807) (lf 1022424876948422668) (lf 7047028807) (lf 7047028807)) (node (lf 2023603) (lf 6789194535126662774806) (lf 2023603) (lf 2023603)) (lf 95666438012974))) (node (node (node (lf 7158066364012550996100) (lf 95669054717996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 819754094670823476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 120960373522580) (lf 1022418281489170468) (lf 120960373522580) (lf 120960373522580)) (node (lf 3293461) (lf 8191183122324250886182) (lf 3293461) (lf 3293461))) (node (node (lf 96216999387275) (lf 125358150811726) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 9371972910223507357750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223393) (lf 1022439175163199568) (lf 6510223393) (lf 6510223393)) (lf 3490127)) (node (node (lf 3825410071) (lf 1035914783230836766) (lf 3825410071) (lf 3825410071)) (node (lf 103916399665325) (lf 1135020364117311566) (lf 103916399665325) (lf 103916399665325)) (node (lf 7584194605) (lf 999877188910563342) (lf 7584194605) (lf 7584194605)) (lf 13825531982)) (node (node (lf 55528894341157) (lf 8486529189186280128556) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140365) (lf 936826794463068174) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986798647) (lf 7305793441184017317910) (lf 7986798647) (lf 7986798647)) (lf 1135007170581987382))) (node (node (node (lf 1368199) (lf 11677646894) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 981883680853770292) (lf 34637904994319) (lf 34637904994319)) (node (lf 9224371956933029675162) (lf 1022438072832983078) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195173) (lf 936845484885524528) (lf 3195173) (lf 3195173))) (node (node (lf 3288473613) (lf 917600) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 927843785336537146) (lf 1499191) (lf 1499191)) (node (lf 1062977070778040516) (lf 7674584201973245181964) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3375461)) (node (node (lf 981886983751221386) (lf 7527082324569524437036) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11732412989545260630046) (lf 119854284406874) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7584210991) (lf 7674593213570546450452) (lf 7584210991) (lf 7584210991)) (lf 16912539772)) (node (node (lf 127005875314855) (lf 6863008546213539004462) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898083468) (lf 1130511268542185492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007675) (lf 8191147086930162090010) (lf 1007675) (lf 1007675)) (lf 1135020364117164037))) (node (node (node (lf 1384593) (lf 126455917625396) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 7527109351664846848054) (lf 1450033) (lf 1450033)) (node (lf 69825498701915) (lf 1022424879901212728) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 8191246182614638837816) (lf 3244337) (lf 3244337))) (node (node (lf 1543675923) (lf 6641611579735509680158) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1144016568390123578) (lf 1515577) (lf 1515577)) (node (lf 1908841) (lf 8191020979543525720078) (lf 1908841) (lf 1908841)) (lf 3408241)) (node (node (lf 86441664369572614550798358) (lf 7600896322462261133356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 1144039658134306916) (lf 1613893) (lf 1613893)) (node (lf 7584161841) (lf 5903651740395191353366) (lf 7584161841) (lf 7584161841)) (lf 94564442800135)) (node (node (lf 3825606697) (lf 918829987267182638) (lf 3825606697) (lf 3825606697)) (node (lf 131406606491791) (lf 1022425977131155478) (lf 131406606491791) (lf 131406606491791)) (node (lf 140204511707358) (lf 7674638256163890004000) (lf 140204511707358) (lf 140204511707358)) (lf 8926396512)))) (node (node (node (node (lf 1335429) (lf 1144052852743716988) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 95665028595758) (lf 11745452195) (lf 11745452195)) (node (lf 1794259) (lf 1022418281220735008) (lf 1794259) (lf 1794259)) (node (lf 3260685) (lf 8191246171619522560036) (lf 3260685) (lf 3260685))) (node (node (lf 774698310208405636) (lf 12483166266) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170899) (lf 100063075024950) (lf 12148170899) (lf 12148170899)) (node (lf 140202699514015) (lf 127558583386174) (lf 140202699514015) (lf 140202699514015)) (lf 3473723)) (node (node (lf 1237015) (lf 927828391100006430) (lf 1237015) (lf 1237015)) (node (lf 1126003273486450842) (lf 9371981929517390020684) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 2056431) (lf 8117315068041846112270) (lf 2056431) (lf 2056431)) (lf 3473791)) (node (node (lf 10625756950164884619280) (lf 1026915279752052780) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663051) (lf 1022439170599796748) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 8117360108436166410262) (lf 1859795) (lf 1859795)) (lf 1144009971790233646))) (node (node (node (lf 565253) (lf 112161729380396) (lf 565253) (lf 565253)) (node (lf 103915460010125) (lf 7600896326860307644468) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248672278) (lf 1022425978070679588) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227927) (lf 7674728331454972461094) (lf 3227927) (lf 3227927))) (node (node (lf 113811198828687) (lf 139651802185806) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996995749) (lf 1144014369366868022) (lf 103915996995749) (lf 103915996995749)) (node (lf 1876195) (lf 1130525567025397852) (lf 1876195) (lf 1876195)) (lf 3424599)) (node (node (lf 1269787) (lf 9372080983420424912926) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 119853210615894) (lf 16980091053) (lf 16980091053)) (node (lf 8389500973) (lf 8560226076996030562318) (lf 8389500973) (lf 8389500973)) (lf 786437)) (node (node (lf 125906229502117) (lf 1035922479812231212) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939107644646129676) (lf 1130525561790906382) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023607) (lf 7674737329858134196246) (lf 2023607) (lf 2023607)) (lf 102261024309253))) (node (node (node (lf 598023) (lf 126455514972206) (lf 598023) (lf 598023)) (node (lf 91277957943849737030778894) (lf 981883681256456244) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555817037) (lf 1022420481317765168) (lf 53332555817037) (lf 53332555817037)) (node (lf 3211559) (lf 8117450194722365145136) (lf 3211559) (lf 3211559))) (node (node (lf 5436219409) (lf 139653278580836) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 102262098280506) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892455) (lf 7674638245168773726220) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 34636831121435) (lf 9371756731943835041836) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416589985) (lf 9371972930014716657754) (lf 12416589985) (lf 12416589985)) (node (lf 8523735119) (lf 7674674278363839266836) (lf 8523735119) (lf 8523735119)) (lf 86870479077406)) (node (node (lf 8486285992611741450374) (lf 8412535048407959912494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232104501263) (lf 1022439171136667668) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056379) (lf 7674692296060883664922) (lf 2056379) (lf 2056379)) (lf 8926265430))) (node (node (node (lf 1812062219) (lf 112162400469046) (lf 1812062219) (lf 1812062219)) (node (lf 91882494582086001678942224) (lf 837769593765707830) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332690001951) (lf 1022438074040942648) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424565) (lf 999902477678002236) (lf 3424565) (lf 3424565))) (node (node (lf 10134659219) (lf 6715425577628246376478) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445192728) (lf 927853680941187148) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15638257833) (lf 675618013592076302) (lf 15638257833) (lf 15638257833)) (lf 3424627)) (node (node (lf 88521357615247) (lf 8412553061706957799468) (lf 88521357615247) (lf 88521357615247)) (node (lf 15369609413) (lf 9372081023002843512934) (lf 15369609413) (lf 15369609413)) (node (lf 974965) (lf 6789122477532624715798) (lf 974965) (lf 974965)) (lf 94566926385196)) (node (node (lf 11879653543) (lf 918829989012013102) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125297806) (lf 1022439171270885398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523751521) (lf 936836688792502304) (lf 8523751521) (lf 8523751521)) (lf 139646433230853)))) (node (node (node (node (lf 1335431) (lf 100066161770526) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 1035923579323858990) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 1022431475360464928) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 6936768496512700645414) (lf 3244303) (lf 3244303))) (node (node (lf 918828891648401540) (lf 119860458373196) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 981884781841825846) (lf 12550824083) (lf 12550824083)) (node (lf 139652943691934) (lf 1130525565414785092) (lf 139652943691934) (lf 139652943691934)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 1144001175227121694) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 113256140816462) (lf 1548349) (lf 1548349)) (node (lf 1859755) (lf 8117360104038119899150) (lf 1859755) (lf 1859755)) (lf 10604306462)) (node (node (lf 10805829777) (lf 8412697176895033917484) (lf 10805829777) (lf 10805829777)) (node (lf 14698520779) (lf 1022401787338113038) (lf 14698520779) (lf 14698520779)) (node (lf 8389566565) (lf 8117396137233185439766) (lf 8389566565) (lf 8389566565)) (lf 1035926879402246196))) (node (node (node (lf 1613957) (lf 126455380754476) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 918833286473154612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52233044189211) (lf 1044959919126413348) (lf 52233044189211) (lf 52233044189211)) (node (lf 3408159) (lf 8191291208715307974694) (lf 3408159) (lf 3408159))) (node (node (lf 7600842271574581174406) (lf 17046683734) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916265447573) (lf 8043699252721969889338) (lf 103916265447573) (lf 103916265447573)) (node (lf 1876069) (lf 6936615359831718608908) (lf 1876069) (lf 1876069)) (lf 3440987)) (node (node (lf 120407194820755) (lf 7600842279266732589100) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705591) (lf 7516979286) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676909) (lf 8191029990041315360788) (lf 15906676909) (lf 15906676909)) (lf 15435874309)) (node (node (lf 8412526040113556504708) (lf 9372080991117006307372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 1022405086275698708) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023657) (lf 8560226081394077073430) (lf 2023657) (lf 2023657)) (lf 1144016568389681157))) (node (node (node (lf 335897) (lf 100067638165556) (lf 335897) (lf 335897)) (node (lf 96218744414351) (lf 98963563479092) (lf 96218744414351) (lf 96218744414351)) (node (lf 1567305453124927564) (lf 1022431476434206768) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3440941) (lf 8560280138883256778800) (lf 3440941) (lf 3440941))) (node (node (lf 14026940559) (lf 16912449648) (lf 14026940559) (lf 14026940559)) (node (lf 101717107859607) (lf 9298140900131284402234) (lf 101717107859607) (lf 101717107859607)) (node (lf 108203214782563297027211302) (lf 8191201122429109239820) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506535)) (node (node (lf 52229017165847) (lf 819749695953223724) (lf 52229017165847) (lf 52229017165847)) (node (lf 12617908384) (lf 125351842578528) (lf 12617908384) (lf 12617908384)) (node (lf 16040911055) (lf 7674728321559367811092) (lf 16040911055) (lf 16040911055)) (lf 1134993976576671774)) (node (node (lf 1384489) (lf 7527109347266800336942) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 1022405086409916438) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139105000063196) (lf 8191237158922709663770) (lf 139105000063196) (lf 139105000063196)) (lf 138546787303429))) (node (node (node (lf 10403045515) (lf 12214599734) (lf 10403045515) (lf 10403045515)) (node (lf 11879702697) (lf 8412634131997808754742) (lf 11879702697) (lf 11879702697)) (node (lf 52232909938767) (lf 1022424880169648188) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424567) (lf 936857579513495614) (lf 3424567) (lf 3424567))) (node (node (lf 10403111059) (lf 7527091324072197799966) (lf 10403111059) (lf 10403111059)) (node (lf 1515703) (lf 1135019264605601868) (lf 1515703) (lf 1515703)) (node (lf 1007725) (lf 5903651735997144842254) (lf 1007725) (lf 1007725)) (lf 3449251)) (node (node (lf 122606352326799) (lf 918828887755554860) (lf 122606352326799) (lf 122606352326799)) (node (lf 127007486173379) (lf 1022399588180606988) (lf 127007486173379) (lf 127007486173379)) (node (lf 974931) (lf 6936714444521079078934) (lf 974931) (lf 974931)) (lf 1144008871808172039)) (node (node (lf 12416524453) (lf 927837187193028654) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412365) (lf 1022408385213284378) (lf 53331750412365) (lf 53331750412365)) (node (lf 3514795) (lf 6936723459416915230756) (lf 3514795) (lf 3514795)) (lf 1144039658604183652))))) (node (node (node (node (node (lf 155655) (lf 138546787516421) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 95663954772014) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 1130517866014703642) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227913) (lf 8191147092427720228900) (lf 3227913) (lf 3227913))) (node (node (lf 7453250302387237781643) (lf 112162668904506) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 927841585239539766) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 114355853721662) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211577) (lf 8191291225207982391364) (lf 3211577) (lf 3211577))) (node (node (lf 7748434236364146507923) (lf 9371765731446508404766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 1026932871938179148) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 109412288176133264657432618) (lf 720654009865863182) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3416479)) (node (node (lf 720663361889681550) (lf 9371864818334892130348) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1035941177349128326) (lf 1022413881831981068) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 7674593214670058078230) (lf 2056439) (lf 2056439)) (lf 95666437881902))) (node (node (node (lf 1335443) (lf 10604118046) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 6863008549512073887796) (lf 33538393350157) (lf 33538393350157)) (node (lf 1810629) (lf 1044959918857977888) (lf 1810629) (lf 1810629)) (node (lf 3195157) (lf 8191147093527231856678) (lf 3195157) (lf 3195157))) (node (node (lf 81605370723237347941498886) (lf 13825130574) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 1135007169977778230) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321745) (lf 1130525565549002822) (lf 6510321745) (lf 6510321745)) (lf 3408207)) (node (node (lf 819742003734659206) (lf 1134993975838244894) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107381) (lf 9298140911126400680014) (lf 12685107381) (lf 12685107381)) (node (lf 7584194661) (lf 891790796243058702) (lf 7584194661) (lf 7584194661)) (lf 12214919222)) (node (node (lf 11476983971) (lf 1035922479141093420) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1022418280012775438) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 990874387568115734) (lf 8523800663) (lf 8523800663)) (lf 100063074762757))) (node (node (node (lf 581639) (lf 102266258800686) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 8486430114392524308532) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 1022424878693253158) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 8117396151526836600880) (lf 3244321) (lf 3244321))) (node (node (lf 3288473615) (lf 139652607492186) (lf 3288473615) (lf 3288473615)) (node (lf 828761849185206420) (lf 8043708259921224646714) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 130307766132933) (lf 8191029985643268849676) (lf 130307766132933) (lf 130307766132933)) (lf 3318163)) (node (node (lf 981871590588432522) (lf 783720900679024684) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216672815) (lf 139646433362006) (lf 69823216672815) (lf 69823216672815)) (node (lf 7584211047) (lf 8117306064141126238228) (lf 7584211047) (lf 7584211047)) (lf 1106032)) (node (node (lf 88859811084653856798556166) (lf 810743596881182766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 1022420479438716948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1024123) (lf 8191093043734633545754) (lf 1024123) (lf 1024123)) (lf 1135019265209892940))) (node (node (node (lf 1384583) (lf 119858847760436) (lf 1384583) (lf 1384583)) (node (lf 1071953480082866318) (lf 1135006070466281524) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1826911) (lf 1044959919931719728) (lf 1826911) (lf 1826911)) (node (lf 3522863) (lf 7674728341350577111096) (lf 3522863) (lf 3522863))) (node (node (lf 14027071633) (lf 8412490003615593103390) (lf 14027071633) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 1026922977138868282) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076870068535266394310) (lf 8560226075896518934540) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457387)) (node (node (lf 34636696870927) (lf 819749697698054188) (lf 34636696870927) (lf 34636696870927)) (node (lf 13624729795) (lf 139646433362016) (lf 13624729795) (lf 13624729795)) (node (lf 7584211049) (lf 8191291198819703324692) (lf 7584211049) (lf 7584211049)) (lf 918828887084204039)) (node (node (lf 3288670245) (lf 9297996778346138517550) (lf 3288670245) (lf 3288670245)) (node (lf 113813078204559) (lf 1022420479572934678) (lf 113813078204559) (lf 113813078204559)) (node (lf 115457101795695841518534718) (lf 8191093047033168429088) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 126452763508832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433361927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 8486484154289517969454) (lf 11745468587) (lf 11745468587)) (node (lf 14027440272) (lf 1022407286104293408) (lf 14027440272) (lf 14027440272)) (node (lf 3178765) (lf 8191201135623248773156) (lf 3178765) (lf 3178765))) (node (node (lf 81000834017446539126980612) (lf 12483035194) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 981884780365398070) (lf 12282405043) (lf 12282405043)) (node (lf 140202699612367) (lf 122052435230782) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359035) (lf 8191345275000580702288) (lf 3359035) (lf 3359035))) (node (node (lf 1243022086067363844) (lf 7600977379558972555294) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 94905178124557991190806554) (lf 8486529206778466173004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1941707) (lf 8191093037137563779086) (lf 1941707) (lf 1941707)) (lf 3383707)) (node (node (lf 1318945) (lf 927836088755142700) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 1022425976460066828) (lf 5436416069) (lf 5436416069)) (node (lf 2056419) (lf 6936768487716607623190) (lf 2056419) (lf 2056419)) (lf 95665028186119))) (node (node (node (lf 106501) (lf 98967589650476) (lf 106501) (lf 106501)) (node (lf 103915728511141) (lf 819754095744565300) (lf 103915728511141) (lf 103915728511141)) (node (lf 47834326425623) (lf 1022420480512458788) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326229) (lf 936839987327385638) (lf 3326229) (lf 3326229))) (node (node (lf 96217938927759) (lf 126457662455886) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025196665124454420) (lf 1035927977370370102) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12986944728738600452128) (lf 1130525566220091472) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211601)) (node (node (lf 2214797333) (lf 9371981904228622581790) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 1144027563506270286) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389501029) (lf 7674728318260832927758) (lf 8389501029) (lf 8389501029)) (lf 1106006)) (node (node (lf 88253503491431971867082756) (lf 1026915280557473836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458639373) (lf 1022431474152505358) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986667575) (lf 7674728322658879438870) (lf 7986667575) (lf 7986667575)) (lf 1144014369836744758))) (node (node (node (lf 1630343) (lf 119858445107246) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 98962489655348) (lf 34637770711055) (lf 34637770711055)) (node (lf 9224362949183415074970) (lf 1022439172344627238) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260709) (lf 990888681219276848) (lf 3260709) (lf 3260709))) (node (node (lf 5435957261) (lf 16912449632) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 9298086856935755857978) (lf 34638441930791) (lf 34638441930791)) (node (lf 1062977070778040484) (lf 8191093036038052151308) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3391845)) (node (node (lf 1302559) (lf 8043591158634331406380) (lf 1302559) (lf 1302559)) (node (lf 12685090993) (lf 1135026961187078234) (lf 12685090993) (lf 12685090993)) (node (lf 8523735143) (lf 7674638249566820237332) (lf 8523735143) (lf 8523735143)) (lf 17046741118)) (node (node (lf 127005875298467) (lf 7527091332868290822190) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 1022425976996937748) (lf 1695823) (lf 1695823)) (node (lf 2072827) (lf 8560081968405024210970) (lf 2072827) (lf 2072827)) (lf 1135020364721520718))) (node (node (node (lf 92368641507460) (lf 12080513076) (lf 92368641507460) (lf 92368641507460)) (node (lf 62125695688749) (lf 8043618185729653817398) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332690034719) (lf 1022425979412856888) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260721) (lf 8191291218610912624696) (lf 3260721) (lf 3260721))) (node (node (lf 1812111379) (lf 6862972508620426952734) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813337) (lf 9372080998813587701818) (lf 31339772813337) (lf 31339772813337)) (node (lf 62129454243941) (lf 5682272792713718054926) (lf 62129454243941) (lf 62129454243941)) (lf 3457393)) (node (node (lf 86441664369572614550798350) (lf 837764094462738476) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 55530505183301) (lf 9372081021903331885156) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454063665) (lf 693636810148102166) (lf 62129454063665) (lf 62129454063665)) (lf 1026915279751708677)) (node (node (lf 7046832169) (lf 918829987938271278) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297862) (lf 1022431474689376278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1148555360443678942) (lf 8560081971703559094304) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 9060614240)))) (node (node (node (node (lf 1597573) (lf 94568603549726) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 1144009971320225838) (lf 12550791339) (lf 12550791339)) (node (lf 1728707) (lf 124805307678752) (lf 1728707) (lf 1728707)) (node (lf 3293453) (lf 8191291207615796346916) (lf 3293453) (lf 3293453))) (node (node (lf 918813498284261508) (lf 138550948364346) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550856883) (lf 1144014369366655030) (lf 12550856883) (lf 12550856883)) (node (lf 139652943790286) (lf 1022425980218163268) (lf 139652943790286) (lf 139652943790286)) (lf 3506491)) (node (node (lf 47832447049751) (lf 981871586225864734) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126003273486385306) (lf 1135019264605814860) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1958091) (lf 8191102044336818536462) (lf 1958091) (lf 1958091)) (lf 3506559)) (node (node (lf 1297089471455674392) (lf 94565516886060) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 5302231115) (lf 1044959917515800588) (lf 5302231115) (lf 5302231115)) (node (lf 1859763) (lf 8191147084731138834454) (lf 1859763) (lf 1859763)) (lf 1144009971924451374))) (node (node (node (lf 1155205) (lf 113261241024556) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 837768494254080052) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248573974) (lf 1022431475628900388) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3277079) (lf 7674737338654227218470) (lf 3277079) (lf 3277079))) (node (node (lf 6420178585566483398790) (lf 786518) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996995733) (lf 9372080996614564446262) (lf 103915996995733) (lf 103915996995733)) (node (lf 1892579) (lf 1044959922884509788) (lf 1892579) (lf 1892579)) (lf 3473751)) (node (node (lf 50031738740763) (lf 6715398563727063498796) (lf 50031738740763) (lf 50031738740763)) (node (lf 1135011022429913260) (lf 119854284357718) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 7315497005) (lf 8191345238716696985614) (lf 7315497005) (lf 7315497005)) (lf 1089632)) (node (node (lf 6641602578041397330052) (lf 9371981911925203976236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 1044959917650018318) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114783975) (lf 8191246163922941165590) (lf 17114783975) (lf 17114783975)) (lf 102262098051077))) (node (node (node (lf 204817) (lf 11677859886) (lf 204817) (lf 204817)) (node (lf 97318524510351) (lf 981883682330198068) (lf 97318524510351) (lf 97318524510351)) (node (lf 68725987057755) (lf 1022424879364341808) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227943) (lf 8560172052492199690288) (lf 3227943) (lf 3227943))) (node (node (lf 9731956877) (lf 15435956326) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 1135009369000951866) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 57731273252903) (lf 8117360102938608271372) (lf 57731273252903) (lf 57731273252903)) (lf 3408231)) (node (node (lf 52229017165851) (lf 6863008545114027376684) (lf 52229017165851) (lf 52229017165851)) (node (lf 103366442483872) (lf 1035947768579670106) (lf 103366442483872) (lf 103366442483872)) (node (lf 8523735087) (lf 8191183112428646236180) (lf 8523735087) (lf 8523735087)) (lf 86868935032837)) (node (node (lf 8486322021408760414342) (lf 819750797209681966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465414) (lf 1130525562193559572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2072701) (lf 882790193923866650) (lf 2072701) (lf 2072701)) (lf 8926396502))) (node (node (node (lf 9597722763) (lf 113261912113206) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 9297996782744185028662) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 69825498701903) (lf 1022439173552586808) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473717) (lf 8191291220809935880252) (lf 3473717) (lf 3473717))) (node (node (lf 10403094675) (lf 810734801861902366) (lf 10403094675) (lf 10403094675)) (node (lf 1405154423310975000) (lf 9371873843126332932172) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15638241449) (lf 7305586271203111387150) (lf 15638241449) (lf 15638241449)) (lf 3473779)) (node (node (lf 122606352326811) (lf 837764096207568940) (lf 122606352326811) (lf 122606352326811)) (node (lf 1026932878448541828) (lf 1144052852273938544) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 958547) (lf 720658407912374294) (lf 958547) (lf 958547)) (lf 94565516541959)) (node (node (lf 12416524455) (lf 9371864819434403758126) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125265038) (lf 1130525562327777302) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389533793) (lf 999887084515213344) (lf 8389533793) (lf 8389533793)) (lf 139646903238752)))) (node (node (node (node (lf 1597575) (lf 102265185058846) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 9371981913024715604014) (lf 1417261) (lf 1417261)) (node (lf 1810643) (lf 1130517866417356832) (lf 1810643) (lf 1810643)) (node (lf 3260687) (lf 792724798043455526) (lf 3260687) (lf 3260687))) (node (node (lf 1171471) (lf 13690994764) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 9371927874227233570870) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510338141) (lf 1044959921273897028) (lf 6510338141) (lf 6510338141)) (lf 3547567)) (node (node (lf 819742003734659206) (lf 981871586628550686) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33539064504365) (lf 113257214558286) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056395) (lf 8191147080333092323342) (lf 2056395) (lf 2056395)) (lf 11543085061)) (node (node (lf 10805821584) (lf 8486484153190006341676) (lf 10805821584) (lf 10805821584)) (node (lf 13893198019) (lf 1022405085873045518) (lf 13893198019) (lf 13893198019)) (node (lf 8389566517) (lf 8191183113528157863958) (lf 8389566517) (lf 8389566517)) (lf 98964972896308))) (node (node (node (lf 1105927) (lf 11543642156) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 8486421107193269551156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584825608357357961290) (lf 1022413883576811558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3440927) (lf 8560226090190170095654) (lf 3440927) (lf 3440927))) (node (node (lf 7600842271574514024582) (lf 14630518874) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716973625493) (lf 918836585008037946) (lf 101716973625493) (lf 101716973625493)) (node (lf 57731139018789) (lf 7674485122781442850828) (lf 57731139018789) (lf 57731139018789)) (lf 3473755)) (node (node (lf 102815008776331) (lf 783720898934194220) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638576082975) (lf 138546787385430) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980484301) (lf 7674539170375017906196) (lf 16980484301) (lf 16980484301)) (lf 15436144742)) (node (node (lf 8412526040113757855876) (lf 6715425586424339398702) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121510062301325) (lf 1022407285298987028) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577798329) (lf 8191345243114743496726) (lf 16577798329) (lf 16577798329)) (lf 1144016568860000314))) (node (node (node (lf 598041) (lf 102266661453876) (lf 598041) (lf 598041)) (node (lf 131403384938639) (lf 1144013269855109172) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853197) (lf 936845487771353136) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 8560289146082511536176) (lf 3457325) (lf 3457325))) (node (node (lf 10805715085) (lf 17046683760) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 9371927876426256826426) (lf 100617327796375) (lf 100617327796375)) (node (lf 131407277777063) (lf 936825693676224524) (lf 131407277777063) (lf 131407277777063)) (lf 3539303)) (node (node (lf 34636831121423) (lf 8043600165833586163756) (lf 34636831121423) (lf 34636831121423)) (node (lf 12349472928) (lf 1144039658134208608) (lf 12349472928) (lf 12349472928)) (node (lf 16040911023) (lf 8191237155624174780436) (lf 16040911023) (lf 16040911023)) (lf 783720902088310828)) (node (node (lf 2751782949) (lf 8043618181331607306286) (lf 2751782949) (lf 2751782949)) (node (lf 122609573945547) (lf 1022407285433204758) (lf 122609573945547) (lf 122609573945547)) (node (lf 139105000063164) (lf 8117504225823265783834) (lf 139105000063164) (lf 139105000063164)) (lf 138547391594582))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 8486421108292781178934) (lf 11879702673) (lf 11879702673)) (node (lf 69825364451415) (lf 1022431477239513148) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473719) (lf 1044943972181000254) (lf 3473719) (lf 3473719))) (node (node (lf 12013723795) (lf 7600878300367170224158) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 1144026463994560588) (lf 1515701) (lf 1515701)) (node (lf 892971) (lf 693632412101591054) (lf 892971) (lf 892971)) (lf 3187075)) (node (node (lf 87421577519247) (lf 8043699245025388494892) (lf 87421577519247) (lf 87421577519247)) (node (lf 113263053914246) (lf 1022401787203895308) (lf 113263053914246) (lf 113263053914246)) (node (lf 974899) (lf 7674584207470803320854) (lf 974899) (lf 974899)) (lf 1144008872412823596)) (node (node (lf 15637749925) (lf 8486430111093989425198) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434573) (lf 1022418280818081818) (lf 62127843434573) (lf 62127843434573)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567)) (lf 1144039658738401380))))) (node (node (node (node (node (lf 155659) (lf 138547391594608) (lf 155659) (lf 155659)) (node (lf 3154485291) (lf 95665028513838) (lf 3154485291) (lf 3154485291)) (node (lf 101553901350691461164236816) (lf 1022438072027676698) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3260681) (lf 7674674287159932289060) (lf 3260681) (lf 3260681))) (node (node (lf 1155085) (lf 113262180548666) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 927841586313281590) (lf 3691421747) (lf 3691421747)) (node (lf 52232641437727) (lf 124808529051710) (lf 52232641437727) (lf 52232641437727)) (node (lf 3227961) (lf 8560226106682844512324) (lf 3227961) (lf 3227961))) (node (node (lf 1220629) (lf 837756398552432670) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1035940071327137868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1958125) (lf 7674566188674247294990) (lf 1958125) (lf 1958125)) (lf 3441021)) (node (node (lf 999887088878043286) (lf 927836087681400876) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4899528773) (lf 1022418279878557708) (lf 4899528773) (lf 4899528773)) (node (lf 2023651) (lf 8117315072439892623382) (lf 2023651) (lf 2023651)) (lf 1035923580867362862))) (node (node (node (lf 1597587) (lf 138549069316126) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 7527091336166825705524) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810581) (lf 1022408385884373028) (lf 1810581) (lf 1810581)) (node (lf 3227925) (lf 7674674288259443916838) (lf 3227925) (lf 3227925))) (node (node (lf 81605370723245044590043142) (lf 119860592590926) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538661720085) (lf 1144014369366736950) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555735073) (lf 1044959921408114758) (lf 53332555735073) (lf 53332555735073)) (lf 3440975)) (node (node (lf 1677910037) (lf 1144001175227203614) (lf 1677910037) (lf 1677910037)) (node (lf 12685107373) (lf 9371927887421373104206) (lf 12685107373) (lf 12685107373)) (node (lf 8389533805) (lf 936826793187852302) (lf 8389533805) (lf 8389533805)) (lf 12482723845)) (node (node (lf 12013854883) (lf 94565516967980) (lf 12013854883) (lf 12013854883)) (node (lf 51132727140421) (lf 1022424877082640398) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523800631) (lf 999881586957074454) (lf 8523800631) (lf 8523800631)) (lf 100063074762759))) (node (node (node (lf 1171591) (lf 112161863598126) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 927840486801653812) (lf 34637904994343) (lf 34637904994343)) (node (lf 122610245001371) (lf 1022425978204897318) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 8191183127821809025072) (lf 3277089) (lf 3277089))) (node (node (lf 5435957263) (lf 15301640288) (lf 5435957263) (lf 5435957263)) (node (lf 846776247694688404) (lf 927843784262795322) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 130307766132901) (lf 693631312589963276) (lf 130307766132901) (lf 130307766132901)) (lf 3473761)) (node (node (lf 981886983952621714) (lf 9371729710346070769708) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 69823216672799) (lf 1026940568519573594) (lf 69823216672799) (lf 69823216672799)) (node (lf 8523751535) (lf 8191093040436098662420) (lf 8523751535) (lf 8523751535)) (lf 16912449541)) (node (node (lf 88859811120682653817520134) (lf 810743597954924590) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 124804502372372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1040507) (lf 7674638252865355120666) (lf 1040507) (lf 1040507)) (lf 113258623926350))) (node (node (node (lf 1187973) (lf 12080382004) (lf 1187973) (lf 1187973)) (node (lf 1071953480082833550) (lf 1144013269855240244) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53332690034775) (lf 1022420481854636088) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 8191237175415384080440) (lf 3178801) (lf 3178801))) (node (node (lf 14027202705) (lf 774706004842872862) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675685179542) (lf 9371972912422530613306) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076870068535266394278) (lf 8191345237617185357836) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506539)) (node (node (lf 34636696838159) (lf 9371765739143089799212) (lf 34636696838159) (lf 34636696838159)) (node (lf 14161600707) (lf 9371981942711529554020) (lf 14161600707) (lf 14161600707)) (node (lf 62129856913457) (lf 8560226080294565445652) (lf 62129856913457) (lf 62129856913457)) (lf 94564442800133)) (node (node (lf 3825541157) (lf 9371783754641110941742) (lf 3825541157) (lf 3825541157)) (node (lf 122609439662223) (lf 124804636590102) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204511772910) (lf 6789149504627947126816) (lf 140204511772910) (lf 140204511772910)) (lf 126452897726560)))) (node (node (node (node (lf 1138821) (lf 139647037456496) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 981880383795314734) (lf 11611234467) (lf 11611234467)) (node (lf 14027423888) (lf 1022408385615937568) (lf 14027423888) (lf 14027423888)) (node (lf 3195149) (lf 936838887815757860) (lf 3195149) (lf 3195149))) (node (node (lf 9887797121270128132100) (lf 125356808634426) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550840499) (lf 100062001283126) (lf 12550840499) (lf 12550840499)) (node (lf 122610245034143) (lf 124809468690494) (lf 122610245034143) (lf 122610245034143)) (node (lf 3391803) (lf 8560280156475442823248) (lf 3391803) (lf 3391803))) (node (node (lf 12147925139) (lf 918821191845249054) (lf 12147925139) (lf 12147925139)) (node (lf 103916399648923) (lf 1026932872743518284) (lf 103916399648923) (lf 103916399648923)) (node (lf 1941675) (lf 6494001589552452780046) (lf 1941675) (lf 1941675)) (lf 3408255)) (node (node (lf 53328528793625) (lf 9371873825534146887724) (lf 53328528793625) (lf 53328528793625)) (node (lf 7047028805) (lf 1022431474018287628) (lf 7047028805) (lf 7047028805)) (node (lf 2056403) (lf 792716001950433302) (lf 2056403) (lf 2056403)) (lf 1135002771930857477))) (node (node (node (lf 172037) (lf 100067101294636) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 9371765743541136310324) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 124805576114212) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 990883183661137958) (lf 3162391) (lf 3162391))) (node (node (lf 113810124972175) (lf 13825343566) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973740197) (lf 9371981917422762115126) (lf 101716973740197) (lf 101716973740197)) (node (lf 827491) (lf 1044959922079203408) (lf 827491) (lf 827491)) (lf 3244369)) (node (node (lf 3825410069) (lf 1134993975838375966) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 1035941171509903438) (lf 12685058221) (lf 12685058221)) (node (lf 7315693645) (lf 8560181040999756775438) (lf 7315693645) (lf 7315693645)) (lf 14630469637)) (node (node (lf 88255274414891845003001860) (lf 9298185928430976794668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551661581) (lf 936826796073680910) (lf 59928551661581) (lf 59928551661581)) (node (lf 2089207) (lf 8117450180428713984022) (lf 2089207) (lf 2089207)) (lf 1144014369970962486))) (node (node (node (lf 139271) (lf 11677728814) (lf 139271) (lf 139271)) (node (lf 91277957943850287122169894) (lf 98963563397172) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9224371956382669815962) (lf 1044959919260631078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309861) (lf 999895880608235568) (lf 3309861) (lf 3309861))) (node (node (lf 3288604689) (lf 17046683744) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930775) (lf 981886979388653626) (lf 34638441930775) (lf 34638441930775)) (node (lf 1044961022799544484) (lf 6936723446222775697420) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424613)) (node (node (lf 18144022454295) (lf 810742497369554988) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685090977) (lf 1144034160576036954) (lf 12685090977) (lf 12685090977)) (node (lf 7449927759) (lf 8191147083631627206676) (lf 7449927759) (lf 7449927759)) (lf 17046757502)) (node (node (lf 127005875364007) (lf 8043600166933097791534) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523106831) (lf 1022431474555158548) (lf 44535523106831) (lf 44535523106831)) (node (lf 2089211) (lf 7674674281662374150170) (lf 2089211) (lf 2089211)) (lf 1135020364855738446))) (node (node (node (lf 1006739467) (lf 138550545711156) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672361) (lf 837769592691966006) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332690001999) (lf 1022431476971077688) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 8191345261806441168952) (lf 3309873) (lf 3309873))) (node (node (lf 1812127763) (lf 783713204097630238) (lf 1812127763) (lf 1812127763)) (node (lf 11511025036863824265240) (lf 927853679867445324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 13282160193960348811304) (lf 5903633721598635327502) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3482023)) (node (node (lf 86441664369572614550765582) (lf 8043618180232095678508) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11953832472922519257092) (lf 1135033558256975974) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7583965233) (lf 8191048005539336503318) (lf 7583965233) (lf 7583965233)) (lf 1026915279751708679)) (node (node (lf 7046897705) (lf 8412634127599762243630) (lf 7046897705) (lf 7046897705)) (node (lf 8191291231262545068174) (lf 1130517865746268182) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523849841) (lf 828750296527601696) (lf 8523849841) (lf 8523849841)) (lf 138546787385349)))) (node (node (node (node (lf 1138823) (lf 95668115193886) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 1026916380069101614) (lf 11745452171) (lf 11745452171)) (node (lf 1728659) (lf 1022424878290599968) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 8191345250811324891172) (lf 3162383) (lf 3162383))) (node (node (lf 7527046280383705464964) (lf 139650460008506) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 981884780768084022) (lf 12282388643) (lf 12282388643)) (node (lf 122610177917086) (lf 1022431477776384068) (lf 122610177917086) (lf 122610177917086)) (lf 3522875)) (node (node (lf 84022336846697872777953286) (lf 86867861749790) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224218816401005428890) (lf 1144026463994773580) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1958059) (lf 6936768483318561112078) (lf 1958059) (lf 1958059)) (lf 3539327)) (node (node (lf 1297089471455674384) (lf 1144008871808516140) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 6107537483) (lf 1022398488803180558) (lf 6107537483) (lf 6107537483)) (node (lf 1728691) (lf 8560081966206000955414) (lf 1728691) (lf 1728691)) (lf 927840488345157684))) (node (node (node (lf 1220741) (lf 11543429164) (lf 1220741) (lf 1220741)) (node (lf 130304812884109) (lf 9371783757939645825076) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038389123694614) (lf 1022438072698765348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293463) (lf 8560181054193896308774) (lf 3293463) (lf 3293463))) (node (node (lf 7600770206283894702214) (lf 917590) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 99517816152213) (lf 7600977394952135344186) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859779) (lf 1044959923018727518) (lf 1859779) (lf 1859779)) (lf 3490135)) (node (node (lf 10404368998033136959498) (lf 6862972516317008347180) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638576148527) (lf 1144034160575987798) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980484325) (lf 6493929535256949604372) (lf 16980484325) (lf 16980484325)) (lf 1106016)) (node (node (lf 8412490009117514285188) (lf 1135001672419770412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121510062301381) (lf 1022399588717477908) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114783927) (lf 8117504223624242528278) (lf 17114783927) (lf 17114783927)) (lf 102262098051079))) (node (node (node (lf 335889) (lf 138550143057966) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 9371927873127721943092) (lf 97318524477583) (lf 97318524477583)) (node (lf 68725718605901) (lf 1022425978875985968) (lf 68725718605901) (lf 68725718605901)) (node (lf 3309863) (lf 8117504237917893689392) (lf 3309863) (lf 3309863))) (node (node (lf 10805715087) (lf 138553901154406) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855638) (lf 1144016568389910586) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 108203214782563847118798918) (lf 8560081960708442816524) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424615)) (node (node (lf 18144022421519) (lf 7527091331768779194412) (lf 18144022421519) (lf 18144022421519)) (node (lf 12617973936) (lf 9371981937213971415130) (lf 12617973936) (lf 12617973936)) (node (lf 7449731119) (lf 936830091722735636) (lf 7449731119) (lf 7449731119)) (lf 86868935032839)) (node (node (lf 8486322024707362447494) (lf 9297978763947629002798) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 100949364644900102929465358) (lf 1044959918052671508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 114852565098911132447113276) (lf 936833390257618970) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 7516897287))) (node (node (node (lf 10403029131) (lf 12214517814) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914660876304) (lf 9371783759039157452854) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332689936415) (lf 1130525564609478712) (lf 53332689936415) (lf 53332689936415)) (node (lf 3506485) (lf 936856480001851454) (lf 3506485) (lf 3506485))) (node (node (lf 12013707411) (lf 9371756724247253647390) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 112156629188684) (lf 12416639157) (lf 12416639157)) (node (lf 128108541542568) (lf 7674521152677973508110) (lf 128108541542568) (lf 128108541542568)) (lf 3506547)) (node (node (lf 88521357582479) (lf 9371783753541599313964) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 1022395190134030348) (lf 1630279) (lf 1630279)) (node (lf 958515) (lf 7674566193072293806102) (lf 958515) (lf 958515)) (lf 1135001672419213317)) (node (node (lf 15637749927) (lf 927837186521940014) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092016033906830) (lf 1044959918186889238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3293443) (lf 8560226086891635212320) (lf 3293443) (lf 3293443)) (lf 125351842578439)))) (node (node (node (node (lf 1204363) (lf 112160789856286) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 1135002771931398190) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728709) (lf 1022438072430329888) (lf 1728709) (lf 1728709)) (node (lf 3293455) (lf 7305703377987562766374) (lf 3293455) (lf 3293455))) (node (node (lf 43433863667727) (lf 13691125836) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 1026920777310273590) (lf 1482805) (lf 1482805)) (node (lf 53332690051105) (lf 1022431477910601798) (lf 53332690051105) (lf 53332690051105)) (lf 3342661)) (node (node (lf 86871553228934) (lf 981871587702292510) (lf 86871553228934) (lf 86871553228934)) (node (lf 68723570860085) (lf 1144027563506188366) (lf 68723570860085) (lf 68723570860085)) (node (lf 1663147) (lf 7674674275065304383502) (lf 1663147) (lf 1663147)) (lf 11678048302)) (node (node (lf 2617548835) (lf 981879284283686956) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 1022407284896333838) (lf 14698537163) (lf 14698537163)) (node (lf 7852564533) (lf 7674692293861860409366) (lf 7852564533) (lf 7852564533)) (lf 1135006071070359604))) (node (node (node (lf 122887) (lf 139649520484396) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 918833287546896436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104576584825608357357961242) (lf 1022418281623388198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522847) (lf 8191345251910836518950) (lf 3522847) (lf 3522847))) (node (node (lf 1187857) (lf 126458467762266) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 8412634134196832010298) (lf 103915996881045) (lf 103915996881045)) (node (lf 107598678076773038304280644) (lf 8191020978444014092300) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490139)) (node (node (lf 120409073901723) (lf 783720899605282860) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705583) (lf 139646433230934) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980484269) (lf 8191048004439824875540) (lf 16980484269) (lf 16980484269)) (lf 917509)) (node (node (lf 1368103) (lf 6862999539014284247086) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 1022408384810631188) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023609) (lf 8560289131788860375062) (lf 2023609) (lf 2023609)) (lf 112159112298572))) (node (node (node (lf 598057) (lf 112162266251316) (lf 598057) (lf 598057)) (node (lf 792729753094504590) (lf 9371972909123995729972) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16980353243) (lf 1022438073504071728) (lf 16980353243) (lf 16980353243)) (node (lf 3506477) (lf 936849882932035640) (lf 3506477) (lf 3506477))) (node (node (lf 11879456909) (lf 139654889193596) (lf 11879456909) (lf 11879456909)) (node (lf 828762948696850582) (lf 1026922976333529146) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 128108608413863) (lf 999876089398935564) (lf 128108608413863) (lf 128108608413863)) (lf 3228009)) (node (node (lf 52231030448159) (lf 819749696624312364) (lf 52231030448159) (lf 52231030448159)) (node (lf 4765294659) (lf 126451354222688) (lf 4765294659) (lf 4765294659)) (node (lf 17114718415) (lf 7674737328758622568468) (lf 17114718415) (lf 17114718415)) (lf 810742494416699397)) (node (node (lf 3288670247) (lf 837765194645454894) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945543) (lf 1022408384944848918) (lf 122609573945543) (lf 122609573945543)) (node (lf 139104999932092) (lf 8560226083593100328986) (lf 139104999932092) (lf 139104999932092)) (lf 1135026961791287386))) (node (node (node (lf 13624270987) (lf 12214730806) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 918834387058524214) (lf 11879686313) (lf 11879686313)) (node (lf 52232909938719) (lf 1130517868296405052) (lf 52232909938719) (lf 52232909938719)) (node (lf 3506487) (lf 990906273405468734) (lf 3506487) (lf 3506487))) (node (node (lf 14161207443) (lf 819741999371829278) (lf 14161207443) (lf 14161207443)) (node (lf 1515689) (lf 981896875395989580) (lf 1515689) (lf 1515689)) (node (lf 909387) (lf 7674539167076483022862) (lf 909387) (lf 909387)) (lf 3219847)) (node (node (lf 122606218076311) (lf 918828888426643500) (lf 122606218076311) (lf 122606218076311)) (node (lf 1035941177349128326) (lf 1022405085738827788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811091) (lf 8191093041535610290198) (lf 811091) (lf 811091)) (lf 837765192095219717)) (node (node (lf 12416589993) (lf 927837188266770478) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192783) (lf 1022424877887946778) (lf 62128917192783) (lf 62128917192783)) (node (lf 3383707) (lf 8191102056431446442020) (lf 3383707) (lf 3383707)) (lf 1135033558861054054))))) (node (node (node (node (node (lf 286731) (lf 139646433361925) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 1144009971320143918) (lf 3959791659) (lf 3959791659)) (node (lf 14027440332) (lf 1130525562596212762) (lf 14027440332) (lf 14027440332)) (node (lf 3293449) (lf 8191183121224739258404) (lf 3293449) (lf 3293449))) (node (node (lf 9887652990688889487364) (lf 12482953274) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 9298086854736732602422) (lf 3959857203) (lf 3959857203)) (node (lf 69825364418591) (lf 114357464334398) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277113) (lf 8191345268403510935620) (lf 3277113) (lf 3277113))) (node (node (lf 1243006692703223812) (lf 837756399626174494) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550600218) (lf 112157703012428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1941731) (lf 6936714440123032567822) (lf 1941731) (lf 1941731)) (lf 3473789)) (node (node (lf 999887088878043278) (lf 8412643133699505373228) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5436416071) (lf 124803965501452) (lf 5436416071) (lf 5436416071)) (node (lf 2023635) (lf 8191102048734865047574) (lf 2023635) (lf 2023635)) (lf 95665028186117))) (node (node (node (lf 1597603) (lf 139648580960286) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 819754093999734836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1613973) (lf 1022413883442593828) (lf 1613973) (lf 1613973)) (node (lf 3277077) (lf 8117396146029278461990) (lf 3277077) (lf 3277077))) (node (node (lf 81605370723245044522893318) (lf 13825212494) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 64324987297813) (lf 1026920778115612726) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321697) (lf 1022438075651555408) (lf 6510321697) (lf 6510321697)) (lf 3457359)) (node (node (lf 2214797335) (lf 9371972897029367824414) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 113257214640206) (lf 16980091067) (lf 16980091067)) (node (lf 7584194637) (lf 990869989521604622) (lf 7584194637) (lf 7584194637)) (lf 13690830853)) (node (node (lf 1351717) (lf 1144008871808598060) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1022425976594284558) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 1044917583901868054) (lf 7986798679) (lf 7986798679)) (lf 1135007169977434117))) (node (node (node (lf 1237127) (lf 113261375242286) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 9371873829932193398836) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029675210) (lf 1022431475763118118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326241) (lf 8191201142220318539824) (lf 3326241) (lf 3326241))) (node (node (lf 2214731789) (lf 15435874400) (lf 2214731789) (lf 2214731789)) (node (lf 846777897163456660) (lf 8412643141396086767674) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 128108474179749) (lf 7674539165976971395084) (lf 128108474179749) (lf 128108474179749)) (lf 3514795)) (node (node (lf 981886983952621706) (lf 6862999537914772619308) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823216607263) (lf 1035947767908532314) (lf 69823216607263) (lf 69823216607263)) (node (lf 7584211023) (lf 6494001592850987663380) (lf 7584211023) (lf 7584211023)) (lf 16912523388)) (node (node (lf 88859811120685952419553286) (lf 9371756733043346669614) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854107422429315212) (lf 1022424877485293588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007707) (lf 8117360110635189665818) (lf 1007707) (lf 1007707)) (lf 113258624057422))) (node (node (node (lf 1384581) (lf 125356405981236) (lf 1384581) (lf 1384581)) (node (lf 1071952929991475342) (lf 9372080995515052818484) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332690034767) (lf 124806918291512) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 7674737348549831868472) (lf 3211569) (lf 3211569))) (node (node (lf 1204243) (lf 9371720695450234617886) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 1135009369001164858) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076870067985174806694) (lf 7674512145478718750734) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 52231030431767) (lf 7527109346167288709164) (lf 52231030431767) (lf 52231030431767)) (node (lf 8338874188302428700867) (lf 1135032458745348196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584161873) (lf 8191345242015231868948) (lf 7584161873) (lf 7584161873)) (lf 94566926254124)) (node (node (lf 7046766629) (lf 7600977388355065577518) (lf 7046766629) (lf 7046766629)) (node (lf 131405532684431) (lf 1022424877619511318) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204511772894) (lf 747685503234785312) (lf 140204511772894) (lf 140204511772894)) (lf 7516979205)))) (node (node (node (node (lf 1204357) (lf 1144052852273938437) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 1035923578652721198) (lf 12550774955) (lf 12550774955)) (node (lf 6107619411) (lf 1022413883174158368) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 999889283538468900) (lf 3244301) (lf 3244301))) (node (node (lf 9887797121270329483268) (lf 126456320278586) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170915) (lf 1035927976699150390) (lf 12148170915) (lf 12148170915)) (node (lf 140202699612319) (lf 138003608223806) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440955) (lf 8560289163674697580624) (lf 3440955) (lf 3440955))) (node (node (lf 98966046916740) (lf 927828390428917790) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126003273486450858) (lf 9371972922318135263308) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1958115) (lf 7674593210272011567118) (lf 1958115) (lf 1958115)) (lf 3441023)) (node (node (lf 1297054836638023696) (lf 94564443144236) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7047094345) (lf 1022438071088152588) (lf 7047094345) (lf 7047094345)) (node (lf 2056371) (lf 7674638250666331865110) (lf 2056371) (lf 2056371)) (lf 1135002772535476270))) (node (node (node (lf 303109) (lf 102266124582956) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 7527109350565335220276) (lf 103915728511117) (lf 103915728511117)) (node (lf 12618104422856248672326) (lf 1022424878559035428) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211543) (lf 999890383050096678) (lf 3211543) (lf 3211543))) (node (node (lf 113811198713999) (lf 138552290541646) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973740181) (lf 1135007169977909302) (lf 101716973740181) (lf 101716973740181)) (node (lf 843875) (lf 1022439175968505948) (lf 843875) (lf 843875)) (lf 3342673)) (node (node (lf 3825475609) (lf 1144001175227334686) (lf 3825475609) (lf 3825475609)) (node (lf 16980091061) (lf 1135020364117442638) (lf 16980091061) (lf 16980091061)) (node (lf 7315693613) (lf 8117504219226196017166) (lf 7315693613) (lf 7315693613)) (lf 14630838362)) (node (node (lf 125906229436579) (lf 9371972904725949218860) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939109294114947084) (lf 1022438071222370318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023655) (lf 8191237156723686408214) (lf 2023655) (lf 2023655)) (lf 918836587625283642))) (node (node (node (lf 335879) (lf 125356003328046) (lf 335879) (lf 335879)) (node (lf 91277957943850287122169870) (lf 1144013269855027252) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1810525) (lf 1022418282294476848) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 7674728336952530599984) (lf 3162407) (lf 3162407))) (node (node (lf 5436088337) (lf 15301738596) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 102261024538682) (lf 31339772698647) (lf 31339772698647)) (node (lf 1062975421309026468) (lf 7231916387398939181068) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457381)) (node (node (lf 18144022454287) (lf 810742498443296812) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685025441) (lf 1026940569324912730) (lf 12685025441) (lf 12685025441)) (node (lf 7449927727) (lf 8560081965106489327636) (lf 7449927727) (lf 7449927727)) (lf 86870344859678)) (node (node (lf 6715398561535624495238) (lf 819750796135940142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 52232238784527) (lf 1022438071625023508) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056411) (lf 8191183115727181119514) (lf 2056411) (lf 2056411)) (lf 1144027564110495822))) (node (node (node (lf 1812045835) (lf 139650057355316) (lf 1812045835) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 8412553067204515938358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69825498701911) (lf 1130517868027969592) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375413) (lf 8560289150480558047288) (lf 3375413) (lf 3375413))) (node (node (lf 5570224147) (lf 9371729702649489375262) (lf 5570224147) (lf 5570224147)) (node (lf 11511025036863824265240) (lf 8412643151291691417676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15638257893) (lf 6493929531958414721038) (lf 15638257893) (lf 15638257893)) (lf 3391859)) (node (node (lf 88521357615255) (lf 837764095133827116) (lf 88521357615255) (lf 88521357615255)) (node (lf 15369543875) (lf 1144040757645934694) (lf 15369543875) (lf 15369543875)) (node (lf 111225344864161882050265136) (lf 6125039690877872898070) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 94565516541957)) (node (node (lf 11342766245) (lf 8486421103894734667822) (lf 11342766245) (lf 11342766245)) (node (lf 8781587041621250719886) (lf 1022438071759241238) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523849825) (lf 8191183119025716002848) (lf 8523849825) (lf 8523849825)) (lf 138547391594592)))) (node (node (node (node (lf 1204359) (lf 98966650126366) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 9371972905825460846638) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 1022425977802244128) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 6789194543922755797030) (lf 3211535) (lf 3211535))) (node (node (lf 918828891447050372) (lf 113263388508236) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 8486484158687564480566) (lf 12550824099) (lf 12550824099)) (node (lf 139652943790238) (lf 1022439174357893188) (lf 139652943790238) (lf 139652943790238)) (lf 3309887)) (node (node (lf 84023517438318590189256710) (lf 86868935491614) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126002723126591642) (lf 981897974504931406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859787) (lf 7674638246268285353998) (lf 1859787) (lf 1859787)) (lf 8926396423)) (node (node (lf 1297089471455625232) (lf 981879283209945132) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107553867) (lf 1022399588314824718) (lf 6107553867) (lf 6107553867)) (node (lf 1126035161941164210) (lf 7674674279463350894614) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 98964972765236))) (node (node (node (lf 1351813) (lf 11543511084) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 918833285802065972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794139) (lf 1022439172210409508) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 8117504232420335550502) (lf 3162395) (lf 3162395))) (node (node (lf 7600842263877932630150) (lf 16912449622) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 918836584336949306) (lf 103916265447589) (lf 103916265447589)) (node (lf 1859747) (lf 6051171644292049518604) (lf 1859747) (lf 1859747)) (lf 3391835)) (node (node (lf 102815008776339) (lf 7527055302971760164908) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148511) (lf 125351037239382) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906676941) (lf 7674521155976508391444) (lf 15906676941) (lf 15906676941)) (lf 15301640197)) (node (node (lf 8412526037914533249156) (lf 1144008871808729132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323589) (lf 1022401787740766228) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 8191291199919214952470) (lf 16577781943) (lf 16577781943)) (lf 1135009369605242938))) (node (node (node (lf 598033) (lf 139649654702126) (lf 598033) (lf 598033)) (node (lf 131403519221903) (lf 1035926877187604532) (lf 131403519221903) (lf 131403519221903)) (node (lf 68725987057741) (lf 936845486160740400) (lf 68725987057741) (lf 68725987057741)) (node (lf 3375405) (lf 8191291214212866113584) (lf 3375405) (lf 3375405))) (node (node (lf 11879456911) (lf 139653412798566) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730988573316399126) (lf 981886979791339578) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 108203214782563847118798886) (lf 8191183108030599725068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383)) (node (node (lf 34636831121431) (lf 7600878308063751618604) (lf 34636831121431) (lf 34636831121431)) (node (lf 12617973920) (lf 1144034160576168026) (lf 12617973920) (lf 12617973920)) (node (lf 17114718439) (lf 999880487445446676) (lf 17114718439) (lf 17114718439)) (lf 1134993976442454046)) (node (node (lf 8486322024707295297670) (lf 9371765740242601426990) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 1022401787874983958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127525053) (lf 999883785980330010) (lf 139104127525053) (lf 139104127525053)) (lf 9060614230))) (node (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (node (lf 11879702701) (lf 918834385984782390) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701855) (lf 1044959920468590648) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408183) (lf 999906875724562494) (lf 3408183) (lf 3408183))) (node (node (lf 14161191059) (lf 6863008537417445982238) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 112157702930508) (lf 12416639157) (lf 12416639157)) (node (lf 893027) (lf 8191029986742780477454) (lf 893027) (lf 893027)) (lf 3252619)) (node (node (lf 122606352326807) (lf 7600977387255553949740) (lf 122606352326807) (lf 122606352326807)) (node (lf 56630687948871) (lf 1022398488668962828) (lf 56630687948871) (lf 56630687948871)) (node (lf 974947) (lf 8191075027137100775446) (lf 974947) (lf 974947)) (lf 1135001673023848492)) (node (node (lf 11879653541) (lf 8043708253324154880046) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 1022407285701640218) (lf 1712209) (lf 1712209)) (node (lf 3416479) (lf 6494001601647080685604) (lf 3416479) (lf 3416479)) (lf 1135032459349426276)))) (node (node (node (node (lf 1335435) (lf 10603986974) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 1144009971320356910) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728661) (lf 1022439171941974048) (lf 1728661) (lf 1728661)) (node (lf 3326223) (lf 7674638259462424887334) (lf 3326223) (lf 3326223))) (node (node (lf 81604190059559036492267526) (lf 138552156323916) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538930286629) (lf 1035927976699232310) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510338129) (lf 1022438074980466758) (lf 6510338129) (lf 6510338129)) (lf 3457357)) (node (node (lf 100065692762246) (lf 9371927861033094037534) (lf 100065692762246) (lf 100065692762246)) (node (lf 68723570860077) (lf 981897974907617358) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224444023323630321834) (lf 8191183109130111352846) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 12080021509)) (node (node (lf 11208532131) (lf 9371927868729675431980) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 1022408384407977998) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 8191201127926667378710) (lf 2023543) (lf 2023543)) (lf 1144013270325116980))) (node (node (node (lf 188423) (lf 98967723868206) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 9371864822732938641460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 104576584825608357357895706) (lf 1022420480646676518) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178785) (lf 828759092620623920) (lf 3178785) (lf 3178785))) (node (node (lf 1140973581) (lf 14630649946) (lf 1140973581) (lf 1140973581)) (node (lf 846777897163571364) (lf 918836586081779770) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 107598678076773038304280612) (lf 6936651388628737638412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539291)) (node (node (lf 120409073868939) (lf 8412499018511429255212) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216705567) (lf 126451354222678) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906480301) (lf 8191075026037589147668) (lf 15906480301) (lf 15906480301)) (lf 1089648)) (node (node (lf 56628540203047) (lf 7527082325669036064814) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854109071898132676) (lf 1022413882368851988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908921) (lf 720660606935629850) (lf 1908921) (lf 1908921)) (lf 112159112429644))) (node (node (node (lf 79791760605869320014184452) (lf 113261777895476) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071953480082866342) (lf 1035926877858742324) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16980353229) (lf 1022439173015715888) (lf 16980353229) (lf 16980353229)) (node (lf 3440943) (lf 990893079265787960) (lf 3440943) (lf 3440943))) (node (node (lf 14026940557) (lf 6641602572536254922782) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675685277862) (lf 102262098362426) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 131407143297191) (lf 8191237151226128269324) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)) (node (node (lf 17044242358287) (lf 8412535047308448284716) (lf 17044242358287) (lf 17044242358287)) (node (lf 13356277955) (lf 1144040757645852768) (lf 13356277955) (lf 13356277955)) (node (lf 17114718383) (lf 8191246162823429537812) (lf 17114718383) (lf 17114718383)) (lf 810742494416699399)) (node (node (lf 3825541159) (lf 8412553062806469427246) (lf 3825541159) (lf 3825541159)) (node (lf 114912858267791) (lf 1022413882503069718) (lf 114912858267791) (lf 114912858267791)) (node (lf 2089087) (lf 8191345245313766752282) (lf 2089087) (lf 2089087)) (lf 125353251864672))) (node (node (node (lf 11476885643) (lf 138550679928886) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 9371864823832450269238) (lf 11879686289) (lf 11879686289)) (node (lf 69825364451407) (lf 1044959920737026108) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522871) (lf 999913472794427454) (lf 3522871) (lf 3522871))) (node (node (lf 12013756563) (lf 819742000042917918) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 981896876469731404) (lf 1531963) (lf 1531963)) (node (lf 811083) (lf 8191048001141289992206) (lf 811083) (lf 811083)) (lf 3375485)) (node (node (lf 122606218076303) (lf 8486421102795223040044) (lf 122606218076303) (lf 122606218076303)) (node (lf 126457193447558) (lf 1022407284762116108) (lf 126457193447558) (lf 126457193447558)) (node (lf 679987) (lf 6494001593950499291158) (lf 679987) (lf 679987)) (lf 918829990421299246)) (node (node (lf 15637815465) (lf 9371873826633658515502) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 1022425977399590938) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178761) (lf 7674638258362913259556) (lf 3178761) (lf 3178761)) (lf 1144040758115811430))))))
set_option maxRecDepth 524288 in
private def p21747 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3af60fa8ebc9d7f00d475f41cf8092073a0e8c04903a1074e02481d283af01240eb437f80960dfa1bec04b06f90dee025837a8703012c1c0438380960e0a2f3c5cd0bcd17962e685e48bd717342f54e958b9a3a520eac04903a906d601b81b49d2f012474b44498b9e1122226c5cf0899111e2e784468897173c2254e938b9e3a4a2eec5cb0bb9025e0198096812700cc0494367896a0d9a087c035021d02de02280b68177011405d44e78966139a08ec0470239047e023811e8243011c09040b9808a02e2059c045016502d602280b4812b00cc04a40998066026208dc0470235132e25884ca899b12c426644e589661392271c4b309c506ce01b81b2837700dc0dd41b7806e06da0dcc03703710dce01c8372861f174418743118ba20c4218ac5d10629133e25884ce8bb7172c2ed45d98b9617621ccc5cf07313d1601b8f449e0b173c78246a180921a82764c0391d913d2e28485051e953d362e68f4b8b5a17927a4c5ad0b813d1e059807b1bdf01f428f436586fe12d41b285969697146428b80831de52ca6022804904c12c8e29781a9044d11fe23f847308d22c8a23fcb2908fe2d2a210c4210b2d378e20885969a7f378c69f82a31bdd3d160318019036d357e6b18ce9079a357a7a1c015002e050a7a0c03500723d023d5c33d066a1eaa343c4af0d0d3d0622784288d0f153c2d486869e7f16c47944687837e135a33cc12d0d0d19be25686c90cde12fc15484e905d2170216ac1130df219e416a46738ce6196e376865a9d37082474d4f3d881e11ec21e46a78dda1a9a79dc1bd04bd3c8e01a80371e453ce614d85969e6f1724104833506053cd617d835a9e670aa4367c6cf0dda19ca366c6cd0df21962798c6610d213cbe01a80371e3f0a2c78f4f2d835230aa795c1db18993ca617c82de9e4f0be41ad4f2585f216c42e046d58daa1be43524f2385f60b0a790c6ed0d9d3c7e17c82c28c071bdc301805e8dfb1abc0c886990c8d18b637d862c8ddf1c0c37785808c471bf4311495192a20c744ba4f1d8c86065a769c5cd1da62c7678e846508ce11a458e4f1d9e3a2cac23c8b3c9e3b11ec23f8b189da7173c2e68ed3169a3c6e58f848316613b4e2e785cd162e2c9659a846d16492c5e2378473162d1836769860c9e331be433c4f178b3a1bc637c86f10b013bde31f86158df6185226ac5a10a960fc41f7846306ea178c77b84d49e2b1b5c3484ee78b4e10bc77384d48d571aac789c6fd0c193ac6070806a8ff7038c03547f981c60d6a3efc7df0fc201aa33bce9d0ced1ac602282668c771fe43fd806a88670364035414782ee0d6a0a2c147003a05121ebc5cd1d6105b678983d7095210cc0b686b10df218ea789c6a50df21ac42194f118b9a16cc2ab85e49e0716ac7814ee18b9e3b82756cead0bc93c3e37c86b09d27104474946e18a8e0fec28186e107a51aa636386a88d2b1a6c34a4f0d84ee097a785c67b0daf1bb436b4ee58a063b943484f098b920a2419b83028dff1a2c37f4f07881e119421d4ee9895e3ba2782c5170b22112a781c11305ad3bd61bb84d488b7174477a43998732104422d844a8c6f1bec31b4f018c8a1816302805e9dff190c342c6f70d091b8637087030d451a2636186888863103c2184ead8b120c3a371c6e30a051c062e88595052e0a64756844c8bef17dc38043138ba2084c1894efd81620fc277dc371077d048e07c81229b031744149830e8827104c20a8028862f174418b46df82260d040df8d8089b312bc26c46a1896612dc0e845fd8bfa1b7c281465d8d421b1c32e46bd8ba20c4a2fcc5f90d793ab61cf80288d6f3ab435b4ef9804a050a77bceed0e1d3bd614983169de712d425b80288d3f1bb434f4ef1896214d426546638426098a2fdc5fb0cc53bbe32f8eed8df21b52775c20504d6093274cce990a053ba61bb84d89dcf1b5c37686b29dcb1bb43714ee38a2a1444187430b84120a241854ee188ba176272dc56d0ace396a330c6ed0cc13b7e33086ed0e213b7606a80d706b53b6e0e7855b03a51a1e178805f0d0e181637386049db30d7c1be4ed7806e07bc0cf81b6812300cc11780909dab188c769c6fd0c8103de063818e81eb03dc07a85969da30a341874ecf85160b8275ec4dd1d793b3625984df0a3d3b2e0cf81b4841b0124105820d03a13b2625884b506e53b1e29b84f49d8b305c1c38c189d871744107851e9d7b012475e4ec1809207cc0354ebf81e6043a75ec1d3004e0dfa6fac5690ada37d275dc0f30576043a75cceb7012614fc11c4eb780660242324c6fd0c913ad60f78049033e074a759c04903e20752346c5cd0b5a3ac231cc68d0e0618e2758c55f0bc905ae19d809d02d53abe2e585350bb53a8617e806a89f717142d283450bc513de27b84fb0b020c0c37886f90d1d1c2e22e85cf0bb2142c750448d88ba1232345c70b0d15123624685cf0822111a756c5f70e190ebe1fc8393075d106620c844c9d57174419385db0a1a0c3a754c42505813a9e2e5853d0662176a752c28d0589132625884c88c6318c437b86189d4704cc1854169822605a20d8c1b109620dc42674ea18822112a74fc70d1d3b1c0c3464e9b850e0c0a74cc7030dc117a62e685e89d2f0a4c14b81d28e131c2c3844419882e1064014438386c60e0a74ac5b50bd53a4e22e84469d2311b41c9837707a5) (ReplayFast.packedGroup 6 0x215c7a585731f6a20fa2b9d03710ae16b4770884b0ae619bc423457388be21142b984671dd61aec35388490b3a213c22f8f79108a1bb4428503d8b9a16d481dc28b0b2d40e61038302a06f17c44295035840e20a2819c19f039d06c629f81b082d30d140b450318b120afa767c2f71d9d19fe34381bf0db619fc16b469d89e21a7427340fd880e103406c83f481f703ec07e8ffaa05f038c0cd405d80b60174811502d84960702815c2a3035540a608f902781fa03ec2cb50258ab6097a7d0c5050a260f0a1e4cfa109e90f061e4850b07811bf606786fd0801408e08482ed0d1218a20e1c4d30385408606786430d5a0644200814b079602d280fc243016536ce063802b007e03a41f9c5ff0c46041a1f6c3ed07e51956021803f1b6509c6300865504e1407620d8596a037039420650198776103280bc0df081540562828513078927d64fa846508da27da4faca0108ce27d2809c3890c0540461458fe68b6f16d42f343bd8b6e156c0e684e48767142c28e823885cb0ecc1de851e85bb0b942c482dca01f014c02a900d8d120bba805c5af0b2d402620e859681ff03fc03a830d0291401e3128618a00b03fc2cb500381d2041a326c1a1036d184e15a810e80af016c02b805d0356193431486132003042400280869fff01a427a4ffd89ba13d27fdc5b90b2d3fe61ef80d908113fde075810687bb0f741bd4ff580ea024a7f9c64d0c512cee216849b16722cec2f68b3c9fe301b405080891fdf3c4c30b4fed82123f5c08b40b580e6034c05a4feb83ee06da7f4c1f903693f9e2d882de88ab115444d4fe5807201aa5e4c02d00622f227f1c46f08f62d127f0c0c3018237a27efc0710141340606780c51a013f760168031005e350231cc19d035508b611681b482d70cec104816b0c720c1a7edc5ef11b13f6606d80989faf188c3174fd580f2050a7e9c0d301313f462a985e29a07057c6814fcf8aba3f1a7e2c2931f8a3f1a7e6c3110d7a162428a85e496b31844313421384260c5a355ca5916b206a44d2408b8d56022a7e5c0f902393f2656483f9157d3f1e2da85e49f8b145418b4fc38526165a7e0c32705260c3c28685da9f7f06a42ce84be9f7b15ec2f14fbb8bde2b7a7dcc31d0dcd083e192820e8deb0c9c37a85da9f6f16d41eb4fb5865e176a7d9c29503a13ec618e886a9f5f0a2c17b82be9f5b082c1314fab83520aa27d4c5f70ba93e9e1cb855507b13e960df8f029dc7179c2f485891dc53e8e7c7836c9f4316bc2734a198aa628627cfc5a90b562cfa7c7cf8f092d3e762d481bf0d0e3c2e78582d29f3712bc2d486f09bc715546f14f9989d21392127c09d0aaa093a780cf01031d3e5e1448f028863044c2d584309f2b0d0419b89e09f27036c1e14f9180d2066a7c7c5ad0bca3e362ae84948deb141428686f49f170a341604f898a72133a107c20f061d3e1e25885969f0b083c7c1c3231da13e06749850b1dc13dfe2d985570bd53df62718375085d3dee00f829a9ef314d42778f778bb23dd621184c8887b17e421e4f73834206ca7b8c0d904c53dbe1af837a8153085405482629edb07d40e7469d834a073a1b6c5ad0bcd017e1b6869d00bd3dae29a85d89ed311742ee45818bf216027b3c07901653d9610084f48423098c132821103a53d8e2178f0f0d713d8632a86009ebf084c1874f5d8aba3d327adc1a908e93d6603c80ba9eaf03d40874f558d1a12622fac62d0be93bee29b8efa9ea701e405a4f5184f609e40354f4f88a20e543654eeb88a23baa7a3c53706e2132279eceb906a91bb61fc86ec9e53036405c4f078d4e1aea77ac53b0bb5117e29d845f0bb13bae1ca843a9dcf07dc0dd4eb983fe13d2756c5050bc93a8e1cb843a84fb09fc13e806a84eb180432a82749d3715742f546a58d4a3c3c2174e9181ae02e26f1c2050d810fb628983ec8e070d7c1bf466f8aba179223ac59d0cdd05b623a816c89ab171426a46e187261b8237dc0451e8d1be62578ee68833173c20c44f980663ae227bc4f909ed1bde2d38ef48deb173475646f38b923a8a376c54d1d211bae2e78de28dcf172474d46e583fa3ac2371c2931e511b762e28f3c8d97171c78346c78a923baa185c33506150c1e2e48306897b12b425e41ad805e06b20d5c02f03550db6018836c811700ac045408d80560232043c02b010d02260158088811f00ac0474119807e046208bc03f022d045601f8114821300b4084409f807a027a051c03d0145028601e80a0814f00f405340a5807a02920e1c0410385071602081c4838301040e0410b805a042a0e3c041038d041e016810689af12bc26b46c38e061b2a325c6e70c95184637386108cd71b9c335461b8dce186a34dc6f70db9194e37b86528c4b1bdc312467f8d3619fa31ec69b0c791ad636386b48d831bb437146af8dda1baa338c6f90ce11a6634c86c08d3b1a6434e46978d321aba336c6c30d2d1956361866c8c9f1b0c32a464d8d861932304c6fb0c9d160637a85808c0f1bcc2c045038dca140a02fc60900bd1806303805e8bff180402f45f58bfe017a005c5f500150c0e2e48302860b172418243098b920c222eac5c30ba9178e2e285e2887f171c21f443b8b8e10ea21ec5c7087912fe25684be898312b42604edb80923b6a048c0dd01213b660258ed88247011c0914ed18ba23b42765c1ef1d95)) (q (ReplayFast.packedGroup 6 0x37e62d384af072e11e41bb8df90a051bc625786f08017193c0054f39804a009c79c4eef895e1534360466d8202052231ac66d0c691bc62d386f08e03093477784d68b67155c2d984e48b0f180c81044198a661b0218ac4190e020c52226c587089943ee06e8098a1f3141428983be9df3008477c50f789d62dc2812c1cd204943d62ca830d0895433614b90cd062d37e635a84348367133c6fc81b2a1e71b5c26c4efd8ac23bf2878c075012d43be1048289037e0b4c12690ed8cc219ea20bc0f102390e861d08028873f105c1cf8446a1d7081459150cd803e008c0a150438636433203bc09700ee410a25fc52309d612fc8754f0b8b5206fc78590eb89d61a1a81cc287063640e2866c287040e0c0c348868f0cb619c42ce81a916460aa413482e906a91b4e25786d2a14b04ac852500b8966402a26ac4af09a93b560958ed4a17b049c85e5005a0da4012177c12905dd408e09690228d3b162434e436580960d92370c5270dc109960af8264a18b07848664ad7893a43120b4c48702d12b3e5678ad68cff16a433f463d851218f27fac12d1fe91fee02387faa13704b484d50a1818a4282870c4b1207542661cf90e0a11f05cc0cd463983b618e282dc03320b541ee06b9098a05704ac0834ff1817e3fc20e1c1e1038537be0f2902a88ab114c22a43e187c237ba156c1f905594046283908e85ef0bdc80846f78a9a1bda116c1f704593f860628fe09a03034468046e38b621b8a185c5c906153aee01a8eba8ccb030c139907b0cc9210e42a8842a13b01cc84e503383de40ca83ec0d320f93b2e01b8eca8c7b081c19c830285230a4431e46b78d6e178a874c1fd00d53ca606f80989bdf0604794425381ae02dc1298dee9ea703641f0817f1ea5437e06e90de9ecf035c7b34ff58546042a306c60d032d0eee06f83bb1fe91b0e0a786c28103020403f851ea1cf03940ff82808df715b452c463d851e00a2318c28905ae19dc18144fb81ae1bea132d09f01da18c212ec2650a2a09720b4c1690c7a1c5427d50db8526436a872c5f111b1438e06a8f52a1c3008401284170282112a86fc0751d6d43762f688c8a1b70be417046f986ee13ac37c50d9889605cc22350d7891e179a7ebc0e91fad400e092900285df0bbc8448114a1530dec854837ea1ab01b486a50cd8496433286ac0bf0111434e0ce81c0a14301c485050d182ee066a05ac1810169433e0a5819aa19b134c0e342418b7a402211bc2370a1a0902802d00b06fd040608090048c6318c408a50cb836641440db5079a0f2063a049c0db012543263208623214d431e0378088a18b04ac0ac90bca18710442254f5581aa0f847aa80b8a1131a2431a4fd7824a3f5c8444fcb82de3f2a860c623217f19040cb50bd81d23b5285dc07301a6024a85cc411089142de0219012a16b003c00b806aa167068414d50b1801a005403550af82fa3f2a800cf13200142b6813811c86c30d841b946d38dde1b4c26c50ab8b5e0dfa156c2ad036d42a62ac84e48f9b1f343e58eb0a14f04ac7fb42b985723afa852c02d032e190432186230c06000c08350a38496027a826c1ef209942861e680a0a13f057c7ef43f3805a0fca84ec0d31d6d100e01980db00d5022e1c580c5074e01b4045840287cf0f8c1f3851ea13703ac1518108a103077c840500d89ba0e0a300c041201a18027ebcfd7020d094e03d8253016d3b560c88ed5020d426612a81d1003e02da361c071013d12fe25f86c30da5425e063808ea12b01e47795067a0ce231282dd07f20b5423e28c908ea1270bdc82f429f853e30a463282a5178142460608baaa11f08fc5e1823ca11b134c4694a4389a6290a845c125211303a408a508185960bb21c6c38d19360e2c6564f2ba1023cac61c4639854a18e2843c0d300e602ca842c037006608fa841c0c71fd701bc0434bc3896212dc7f5429fa1062f0c14f8bbaa1070a841518c2aa103079c0f08c24871b0e3c1c68c94a003188c800507f802a0184049507d80e602da138c56b04e141ee30a809ea0f318fc3168114a0ef03c4087505f896212dc82f4bfb98da31a41d38b8497ef2fec5fb82a3176d41d625884b703f606da839c1fb047541be8378c14816b0f8405a507188be3b22837c4a9192941b625984b506fd09c61238270876b0ed41b9506b8b0a164c170506998722f541518c76a0cf231c27588c8a033037c80c5065995a15b4631506380d607f40fc823aa0c3120c4884b1989122c6282fc1f9036d36ce09581e11b653c6e2ef8b1d1e3541766088c0b05462ee282dc0751de54166072840aa0af15742488e94959f11ec2348ace95af2b342378ad6a0ab14142868262a0a7069414d50518a721322827c1f303a541360cf81b2999b037475b4cbf999a0b4465f4f6d852e085c1874e0989ce3db42714df9899e07ec2644d799c1237e41688d789c17038c072835899b3336470582211c8d412e06e80e507853e4e0718f92a093011c0228188a08f04f4380813d08320c5a380c5950e01106628e82170432106242ac85510a5411619585da8def12bc37b4855a08a215c37a88550be62132380c44d07421c02822c5f110993c763018f1c9f8716c47e1504380ea1af26c0c3271b013f0e2e88fc2a083032413780871e26199a303c6c10c0d40fe0fd81ba8ae721342b98eeb90aa17cc4294573a06e) (q (ReplayFast.packedGroup 6 0xc743398c2a94bb141c09d85db16c21eb428c84b1096e2dac17e82fb036e2d6c8b8916f14ba08e418f856918a1297652e84b7096206dc28385db16d609dc13d90ff063e30ac0d4863a96b7141c09d85db16d6090c25b82fb09620bf40db8b610f5a17cc5ad413b96c21eb48b6834b16be04ec87b8c4d18c632441228a21943e28842f98a12a1ef04ec5b087ad22da0d345af85850b26162c25884b3096e45c417e82fb036e0d945ad8b730be62dbc5b48ab1100206fc25384a921ee31241da8c4696e72dac5b9413b96c21eb48b6834b0b0a164c2c584b10a0e12cc7538fb50bb2417c211836522ba45c409d916116de2da455881bf21ed458613590fe827712c42599161187604ec62a5171896212cc50d8a1f09d6285a8aecb610f5a45b41a58b5f189a318c648824522ba271a8b6c50f0a3245b28b7c50f0a32164c7af916d8696097a400c801182d413e1e58ed8876b12c425a83b4900330342698c228f5b12cc25b904e842704dc10947938f5a20040df879296d712c42598b6a8277134c5b24137826e04ec779467396d219cc5325127a24e28d28b5cab3145a0c7453a49b9896228845338aeb04ee26e25afc4b109663d925adcb610b2612c42598b5f16b6284c5528a5b037e3104612833503522b8410789a68d933efc3649038a2d303748add0b11d6d411e25884b7208d25466198b7f074e30ba190c31f22b6299a18fc95106420c7c51a516796fa303c1108c0aa2cb07d40e8516383e21a828b0cc270976314a1dcc3b906e5457e64f84a5193943de61284bb18853cb61908f2c96d743dc5b549b9a2b626e418d8c2aa2bb417c61c84b1107a06a4468515b96d606a44dc4a5d896212cc52e4601819218025aacb5f08a62d5252eca5d09d629828accb7917d60e9c5f3515783ea1a828aac4b109663ffa8a9c3ff134d454625984b506f943fe25884b321fd0b7e2c2859304aa0b7a84ac4b1096e08ac823c1f7036937e62078df88ce706a44db42a9850e167410381a9164619cc154502b800a40aa7ddc5850b26203416f4f7781f242525b1c1f106b52d862c2859305f20b7c5a4c5c1101b12c425987eb83ea13d23ebc5850b81148e102852288b7086409d845a8117088404547d3804e072c1be46d98dda1b5437b43a1828a0504208801f07411ad629a8f76885f103c36c86b5085d06b609682f30d06188c3248109001206b2241c48308de11ec5a44483967211a45994315a2a6120c7dd880d062a2d042378b60862b0c9c18a813d22a10c5623187eb08de1f4c3eb83148fd71fa43f58314901b118c5a1880d16c624ba7ddd1531f76411c8a8d151122e11dc59c515188de121c4905047925e2d0c5b1c47116c53eee8a9846302964544241813d08c617bc82487e9208d120e8a98ae909063eec5734483a2a62ba456884870906241c2468ac8a2a7118c1b6515195d224bc406c80d1012411a188c28d062143b678190ed04a11bc620786f09e63153c7984f97866e3e5a8a7c17506b545362d184870bc53ba62d38ee8a29716842f14f158b523c528a4d0391d3e4462885c4ad221509362a48687037e15a41264f31866a3cdc0df8f310499451e0fd81b4842f0a5c10b8316985b06a461645798af2178a774c54d1dd145160fa82dca28701d40145141806e00d41614b25963a2c9281ec50f2079438e232846d15013ef618f883c9bc712b46f14eff82e2438a6f1c52f1bc5382609781971dfe0bb21f1c51d07c6099a359c5a50bc515462e2855107261b0434887111f7a0c0a21ac6b308691b7627586f686f30de4704431186460c4235bc47b0d6e1b7289fcb59200512361ce848ca27b069c778513ba02a108c7d0513987d60fbc058849687b31a9c1ec513780da027a86fc039008a035c874422f845e437a2c0c5c71e9e103c2c04ea3881e11e4751513581d20fca899c3950d8144c6778904d09c940ee2e5903aa19b085c8664f5582f23d5288cc5a322313efe2978fbe855b06841564601805e1802799c52f1f7e06a47994f1585123c5479b48ef866e23ba81ac209206944be19b833511dd44b618d89b8a2570cd447651298a6a440a893c335138d44962fd82509e6f0a2479b4fed81d23fb2891c20906050d7e1af837285af010401f82d6a2430274414511f86e610a21e3c513078d44762e482070a521b0288dc83b063621aa7d6c0b104ee15847d651198aa2120c2f1510585fe0cca244c09d091234a2226c48b073a113488246ff86061bfc2ea4fd582fe3f5288bc5450aa22c9a879c047008a060a78ac1bf0d1e3c64169419580d202ac10841938326014c0ca46b3a1e61aca185c30b1e2a1a1a822c5c9040e10661c984189da3157424885e886570cac768850d2089148e291826b1f7e1b363668b22812701d404942ab850e0aaa88ac1a91f7e1b3e36782aaa22714a4293897c8d931a2c364511185160bd416f510f8b6a3e362f28f8d0bcd409628a823c87430e7c1d08446922b11ec48a420b841609dc812510d895a1aec885c5230d8141ee0f8907aa213440c035510783e20a02158c2b10b2d2cc62438b30a0c306fc26c4b199632121c8304b1996322452882c48b1d3519b62da90d68beb17d408b4081810219b2881c039006e133a880c133118543fe4d784eb1365138e2d784e29a67057c69950fd8092012c2735021837e1b1a77bcef70321) (ReplayFast.packedGroup 6 0x2d22107c155173104ee0a6814f172d04de25984b716c223d409b82a9027609dc0e98a6700ce084c493413b855204dc10788f514422acc11c813b0a1e14642c981bd05a20b2c1338a5d17c205ec18b42a9826e2acc11c813b16c20aa40de8b650ce630e2154c8f51442319c10782ff027608e4559831f16c209dc358850f026e146413182a906a631940ba82cd17c50aa61078c671442441213bc13716c22d943398c4c826f12dc51084b1041e06e4559823916c212cc0eb8137184a09dc17f833517ca449a09bc4b7144212c410781b9156608e409d82cb1852271c2598b610f2623d455982390a32164c19081bf062e1ffc09b4277896612dc5b081d7144212c410781b911ea2acc11c813b0a32164c61e8c25059a2f740238277062e41dc09b8bbd05461e7a13bd127125606a44ba420f956608e409d8b610b2612cc25b820f04ee075c4dc89e5055230f41668bdd16d62baa4dcc239156609dc19a885692572b9419a8a1684ef08e447a8a21156604ec5b0850f0a3212cc25a8b5504ee3eb412f8a6706fa2dc451084b314c2291c3398ca506ee293a493cb61047228845aa8ab302762dc451a48f5956608e45b089b9125623d419b834116ca279247acb61027608e45598a21125641d42748b6f14ce12c44dc89270a1e146447a8909035244bc78688e692572d8411c8a21156626e461f8909225e2d54259892b11ea12c4493813b18ee13ac4974c3f896208e455989b9124e288409d8b6109660cdc1a089e5146a223c5aa8c7709d62ba2493cae5066e249a5b8c67318ed271e5f289c6937308e4559813b16c216145b882cd05a226e461e4b7184722acc61f8341144204ec5b0858519222dc44e34c9184722acc61f8341096e288425885930a320c3c19281b9062e04ec5b0867316de2f945b2812317e930fe25b8a210962164c11c8519061e0c940dc8317156604ec5b088f5124e239c0d48c29059a048c5ed4b73808a01241334b558a1e14642598eb51786097a510c4b3096e2d845b981d702762acc11c851909623e0c6488f2d059a0b2c5ee8a2115d62d5419691471f692d565b984b3096e2d840eb851904723e0c5598f2d05960b345ee8c91008e28845758b55187d2bae61d8ab3047204ec19a8341049224248a78b9e9443069c6338ab3047212c4259904714420cd4575888f15ca2ba42cc84be9f6b45c461c4f2d89662d845b984b703ae04ec61e851904723e0c559832110ad324611c84b3096e2d845b981d70276164c55982c3192230f41688c7f17c132465b0813b04722acc2c982c3096612dc5b981d7059a0b2c5ee8c7f81e2047a633c5071f6a08e45598c7f18ce0cd4753813b16c212c425984b703722dcc0eb912717ca30a41658c2498ef31dc83482cd20ee2fd25b2c50f0a3212c42598b6498ff141c19385da98cf141c2ed8ea7156608e409d8b61096212dc5728975065e06e451a81a90ce62dba52ec97509622b9409d84b70372297451a4c3998ee0b2c6264b6f985230e41658a6718492ace5b78b61027616141aa831918fe275c2e084e9156232446338ab299232d842588aa90a0e3a9c7da89650a4628b263fc13b16c21614287851904be26e653385c084732d8425889b9155204ec2c28b6f0b8213a411c8c7f1d4e0cbc1938965145a1b2453a4c7f93722d845598b6113722ac4633c5f3154908e62c2813b0b822d842588aa90a32164c28384b30bb62acc27a81fb04720afc4b28f2d145926e65b789b896d716145b546b1896612dc0f881d28427084c024850f0a321ac41094c5180e21992109c593042526e64dc8b610ce63142631d101104d3146287851904be299c6484c2d896212cc03384f4937326e442b4c2b8d1611d25f2ca17035225125b9c13b16c216145b8c50f0a3212c425985c116cb299c75c825e94cf12cc25b81f503a50c7e18f8aeb225a299a5aac59316aa22547af885696ab2d547de85070bb623725aacb61096604ec2c982bf1d6a0b048a0850f0a32141c25b84b5144208f442b826100e604340144a219d4e09dc5104a5d835230a24dcca5d048626e40df8b54937312cc25b8b611371297652e84b3096e2d8412181d7055231025aac4b309622d9428c8593096e3e0c1078a61136606e46164a5d8ce60a2425984b716c2090c0eb8b730632448c34886d70d0e29745b88b55188129762838ea71f6a29725aac4b309622d9409d82090512145c2c885990a561bfc2278b55088e3c148578be5059e319a5aac4b316a92dce09d835516df161409d8b6b8b822d6e25984b11d71297625884b316ca26cc3648a609373075c62046738b0a04ec27485c086430cd4154c88f037e279209dcb610f5a2d7c28c85930962141c09d85db0552313463f8673061e324417d8bc322d630e4168832117ea4214023827c8ce70bec5af82a918c604ec63f8b610f5a313428385db0a32164c25884b320be30e411c821f064226cc4b28f5f037e2512154c13b16c21eb428c84b10a0e12cc52e82a913722dbc55882fb037e417c61282390ce526e61548a5d02760ba45b085190b2612cc134830f16de2ac457485a90a9e0cd487742a994ba2d6c17d85930276146418782690a0e176c17484b1178626e45b48a1f15d2299413b831d055226da5adca5d0a0e04ec2ed8b610f5a146425884b716e6287c17e82fb22de06dc5328ae90472)))) (q (q (ReplayFast.packedGroup 6 0x271c0ac8fec813f0164634812d013e063c0ae8c8082a712c425981d903da13d464d4057805a088404390010ebe001c02b85fe82470eec21440b589660b2475a8c43059e048c5f3409f80b231a409681050c861914342866b012230bc1608c5303d2027c14e82f2813f016463481050582314c0f4812d005a12c425984b7096a41d40dc8ed71936086c62190b704de324c123837d07be2e92048c6410c463fd202cc0591e2602440a98c53016a3054066809f02ce0164789809102a6314c05a8c15019a027c0f3415d82ba056c64b8f531749079e64d8c530ad21d0c39f8ea082cf143c28c84b3185a0be4750823916521cec3918c43037e1c7206fc1eb216d027e06f80d917122e9404f806d010d02d605a809101c616142878c81033605cc18b4153816a016431184b1096e054c5c4803300ea08b41178c2f18f20a941a88c150256042407380e91de6011c5f3415380b23c4c0b38153174a01b4043821b208e079c617415382ce054c02c8353185e0d4460a812b2002079e11283dc82cf031c4934153853a417c61782a507b902d60a98c1500b23c4c5fe80b51712059c1a88c5282cf032404f8fea82a72ff405a8b8900b23c4c09590830642027c0a98c78816b2ff4075820100b2188c0b38c150256042414e905f185e291c05a81e714410806020892b0f5a310a0b3c35118a6059c100832181d601643118109053a0a9482f8c2e82cf024406f803300b219240928be71d821fec62181f9185e0d3463c821f0c7102d65fe80eb00b2188c60a812b02120a7482f8c2f054a31e405a81538696314a05acc1502562ff401680cd0c06186405a8ba50d86092464040b5805a305409580cd17fa00cc04881050b22164c25b84b5008a01cc0148103016a325c0a98f0081230244629816718863204122850f0a32097c64a856d10a508061a68c78813f12c425b821b04423fa46174091924e02445d28201171201b402c864902ce310c0e28041013e3254789802d02560c8461790d503b6180c321861907c2056c64043e181420fe40c84201869612dc258822d185e059c62180590c92188c63c82a50c72086c666807517fa03ac084812b124d024602c864902ce310c0e28623008a0d4c6178351182a04ac100803300e63bcc073809118f20a94084420182ce310c02c8649038a0d4c6178b8904020f761a58c7886a701140fe80591e2612c425b803720be06d4116829d04362e248008feb024a2ff47bb8be68403089431c41c5992a12c425b80d1018a032c6298ba517120244116835318f230bc10d863882cf027c64a81f30d42059c06880c518a609545d2416782ce1eb416c8be7024a07cc3508243125600b430186050cd218cc4dc81c518a5059e0f986a104861eb464082d917ce059c319861b0402314c12a8ba502ca02941e583cd22a2324a100c7ad03c6424c61741678f5a320416c8be703e61a84164850f0a3226e48458c5304c6055c0f18c15185e035401b8ec080b3143c28c862f00b21eb40f982d913720b243508be71902422c131816702ae058464b8c1517fa03548474059805a310c020805917ce049452e8a470bfe08041f08c948403310c02c8be7024a29740168041148e17fc1008b890192031c1ee43e181a2033c1eec92718a508060828591203210a202cc0591901027e2df838c80b3016462185190b26027c1548245174a314c0e3813706860d1c19e834b061e178447b8181192d071e2c281c18a1e179204fcc430cce070462981dd013e32540e2c0d10ada09ca04fcc430382314c287851904be01642c284b10966179409b85e1192e23d43288617096a0f741f08c93174a070c0618007013e052c09041c18b0a143c0e085e5026d070662186510c8214642c984b3096a178464b835106963054187812b14ba07145af83dd0382326a0e2cc95019e1ffa0e0cc9309a6071c19c888e80b3310c2c2850f142e320418b8c81059219442c885930b1612d40e08059025630548028177023a324c00e8a21218a134c5d281c701aa407a0e0cc810592194401684b1096e293c52e820119361e4c4d881c1033a30bc01b905f03f206d415b8f8518f207145d280c3017e29820e2c047096612d47bb8bfd0602223c2698c9307ca0df20e0d02d038a07045d284d30486060405c83e5192508065278c81059219441009093185e067481681c1174a090c0c090b1016529865c4822d18a529760f08a20949f12c42598a4f03c223d2527c0bd008217fc523c793144316fc64d4a178b0a164c17349c7896612d4216837f86fe324a4dcc1fd096612dc0e986a105b209541648c8117ce2e940b2908a936301040f085fe9257010401f8c4305b22f9a493c351182923d67b28c9a8fff062c8378196810b2e940a58085226e401c084479f85d22daa3c9c3890ce741b464942c18b2642541608bc28c13182434082f086a701cc666409180e60242190d0470436021a18fc1df059e0702042c50f0a32021413386b104c502165d28c81055201b405f814b013e18643298009096612dc0eb8c43010a2f9c07680e905a22ff45e381c103be076c6348ebb185d02160738085008e0c7c5fe8b4b01d600d45e3431f99021614287817d062f325c2f585e1026d0aa625984b70486092c154409f896612dc04f90a304860aa60eb8c4284ef15142a589b084730be43d642138b0a) (ReplayFast.packedGroup 6 0x143c28b906d07de329425884b3014d014e04d80090a1e145c25884b306ea04640d580a500a60fbc65680a791560c8445440a1a19e3fc2029c053096212d41b983a31fe2052c8174053847200f45c9838900a62e0c06181eb01423f2c11c8b79084e2ddc051c12522690286061823900722dec0508b79213e1864312835281432dec03881eb01860e24071803d0136011c3fd8b4b01ce03c45bb83f3025a2e1476081f917022dfc123819d0146070c327861c80a708e404d8039063e2dec0388153014e014c05086190c4a0d4c5bc804716961b940788b85025a2dda053c239014e090c8b18b8104962e1a18fc23906ea143c28b902f02de05cc5bc83f5172210b445140a78472026c01c8b7b02a601c405386190c4a0d4c5bc80471696039c078810716ed054e0b18b86814b0dd405280bf01860c7c11c8b5b1705029625884b506e60e8c1ba81530c1e186486a831f01c608e45ad8b8306fe433c052437f8486091c8ab8b80863f026c2878517063d054e25884b506e60e8c1ba809b0a1e145c0a9814b1fe20e3418fc3ef171a1ca420181ff03ea0c7c62c8247188d0d4e801837e82a70dd404d835302a60ee4036902f063d0ee604d837502a60d4c25884b506e60e8c05186171e26022418f838d8472189425884b309ea3d940fd8b8516fe3fd41bfc42716ed0c7e28785170a320fbc5c68729108e0c7c201435396b60d4c12191571876092462043538c4a091c25884b309ea3d9475c81fb189e309c7fa8427177d06ae25884b3096a306411c837316fa0e8c015806d017e0224307860b0c2a028c12181ab22ae30341238eb9181d06ae312803d18460e242138bb920062f640d58c11025a07b430141ab83560c5e16c87ac835730341258c1282330c5c08c80090846307208cc3170a2e0dd4287809b07ee0fbc00485850356108c2f281190a2e16440ac90d90925046645185170b22111c4528caf0b0a143c08c41ab8a2e0fdc004850703560f14764411988f60462190c4eb11590c5e2518316863f07d413043178a2e0dd4287809b07ee0fbc45342a989661c0a150c44b04eb161428782718bca124a11cc4b1096a0ee2100ccaf193e10b45f741e7962e3c6a0e2cca9079a32820d5c4230011057602380f902b905ee0b984b1096a0dcc0b3c5170a0e108c1e2815981b6066a0a9c0e10335046e0b9902e823317ac09b4109879e0f4464e41059fde021a004c1c70011027e22a88cb08a2227a004c137020a00245e384b10966326c04f90670bde4392082c009178e16fc1098c43020a03c47dd811e820b31a45f3906b059e032e43c80b58be221f204fc507084a1762042c129059e182418f40599182115c44c400980120164634810503d2079462982c1185d00260428c9500b231a4096800917ce03a405a8b8901960424313809f0c9603440e28c53188641ac35840cb80b231a425884b7053a0a8c1508c2f18f208c40dc40b580122f9c074803f010a325402c8c69025a041401684b1096e032c04f8109053a0a8c61782c120ea06e46298c9b071a086c2b58274813f00fc64a805918d204b401684b3096a189c302838706fd00260428c9500b231a4096802d008e027c08c862702a602d45d2803d0bfe192408d8c2f0546426c0848bfd01ce00240d5815d171208840ac415d896e12d401991428237021464a8153005a027c02c8c69025a02d45d2803d0bfe3c4c08c8627008e04142878519096212dc25a80370582314c08d829d0212039c00280eb00522ff403a8b89010e086c8a38ecb1936310c130856b048e214a08dc059020a0b04629803d18d204b401684b1096e3b5c83a81b91886326c10d8270816b021464a81530232189c04f804700b231a4096802d096212dc08d8c5302ba30bc01b8f7717fa03ac084829d05423b5c83a81b918f2310c64d821b046226c45c48f130169057608c86270236314c0428c9502a6027c023805918d204b401682a3213604245fe800300123ddc2ff80330c922e2411081aa82370164634812d020a0b0461782a3213604245fe80e702f63d9c16f811a82a7016463480d102b104660428c950c96046406880c5038a314c5d28c43024707c412a86a0823300b40428c95013e0164634812d0c0a0104621800300b231a425881191dae30bc1518720823304142c984b3053a0b0c81182c91d69027e1c38672810b02145fe80eb00b231a4096809f053a04243148689020a164c16181530966408c1648eb518864204640409f810a2ff4075805918d204b404f81090c521a240a982f2816b01bc0648086813f02145fe805918d2054c0968105005a12c425b82a3054230bc63c82c120ea06e476b823118a6326c10d8c43171203240208feb0c1e1e4c301408580b231a4042829d054630bc83a87d6810b0164082859302462e240428c2f0586027c63c9011044a20aa04fc059020a164c04282c30246027c60a834f185e2e2428c850718a608ec110882a810b027c60a81231712057402c8c69025a16142c980b5174a04640b782e119020aa40424119813e40bc60a40b580b200dc04f8c1518d204b40228f5300f205c47bb8ef3192e2f9c07389c70212188431680b50231057602c8c69019205663cf8c52824704142c88122813f0164634812d020a027c06680c70182314c5c48ba5058200cc11780451ea63ddc14f8c9717ce)) (q (ReplayFast.packedGroup 6 0x11403981231de6039c836806b0192457c0ec81ff00aa0fcc1c3838919590156003812b0012011401c80731de6039c08386290d12437c25b84b1045a08e4067805518660a8c6364053811a08bc25b84b1045a002411c8423084e3b241d18007007216442c98053019e029c6538bcd18663004022807321be429c7798c6d0c5218ac08182a30d32116421c8ca90302403c164812080a7023411780090472109c76483a3000e015c5e68bb700a62e540a780a30c3e185434b863f0322016c20082a9079a2f2a051c007029e002421384b302123f7c8278bca80a712dc258822d0012109c02b8bbb04722f340298ec90746001c09190df177a2f0402081db025e41b45e583870b0d015e046822f01ba00242138007007216442c98057008a01cc86f8ef301ce040c76a814b01660b7c0904057811a08bc06e84b7096208b40048239000e00e402b90e9014604ec25b84b1045a002421380dd007243a4046822f17ee08e460085930586143c28b84b320da01ac1f781ff03e22fe45ff8c09079a290a09dc0eb029e3b52051c00702562e8c5cc8bab173a07948368ba700860e1c0bd4057800e04ac023804b0402015c0748ed50276083a02bc0091d920e8c0038be9172e2f5c1c38056811b037425b84b1045a002411c8427000e00e428785170b260b1404681ab21be43a4053804700960fbc051820104e22fa45cb8bdb17c60f34152879484e3001c09590c12005080600380a717562fac0aa90bc8147145c287804b07de012401d8047000e029c0958009084e164c16284230966457c0518c3318f62eac5f582a502aa3fb43cc83770f29028e0048423000e12941c38c3517de31240ed80a28357001c046812b0012109c25b84b1045a014c211829f0216189c31486890356015410084a5186a31c40f2906d193e010c1c386048403001c00481ab0472071621184a7194d0156004823900aa001a0d5c009011a001c09584b7096208b4213829f021618a434482390356015602a80cf014e31b409182ed188e0b2c64241ab80120234003812b096e12c41168427053e4304085408d8012109c25b84b1045a014c06e82390846001c01c8bcf179a1294067808d008e41b4874806b17962f040ec8043070e04bc78e408d800e00242138239179a033c2118bcf094a12dc258822d17762ed4046906b053e2f0435881e5177a0b3c704408d800e049c004842704722f342118bcf094a037476483a30072437c8748b95009605545e58387011905ee07583f282cf12c4259906682a7143c28c84b3096e07cc0e88ec101ca3dc202bc14f00ad04662ce91148213053c85040f1819a031c5c140c98086010462240a7819e4242046cb9517962f3402bc3cd0df9014e016802f1775001e029800900ae2e6c02280a7047203640848007011a00e42c285190a0e418c2e0408d8b0a12c425b81b503f21702003c0a70212036411c85851816001c0789166800f109c5dc84b1096a0dcc1d18b7d0072046431386110c96023c04680c9000e303c6f790df182104665dc80450a32141c2598ff5182241b48318ec1100220e2084c23916b604245be8c0f019212c425a83730746109c2df8bb9182204b4047860f0c4a042c14e907520b9042625884b70436451c8b340a7808a00e428b84b10a0e12cc25b84b51832029c1b985bf084e108c3818c1117720f1460b8ec5025a034c039804300d600a475c81d901ce303c06883f2814f306402280390b0a145c28384b7096a308c2b3842708462ee47648c1d078a128c06980730052039c0538c0f01e3437c2e040a787463064611838f0966034420286ad0c4a041c096806b182241b40f9880111a502862b3906480af002401c85850966015c05080e30b821c0c76085850b8212cc7508351008a2e845d98ba7173e15a484640a587be3b62050c0570a0e108c7648517078a036c01c85850a1e12cc2e080a50e060fbc0228ea080af3b2428785170966015c050870307de0fac0bc816680af41c421184270a2e164428c85930962141c25980e304722d6c2df819b21b21c0c27a821303b207ec161823b00ae3d540ba85190a0e08ec2c982c3014e2fc45f08bdb17be2ed45f78b7904420a8c24d894c814f16142c982e30a1e17ac05380f118d631c459d8c7281e3161428785eb026e0b3c084848301e217c41008a8c82130b3c0948bd11722317c61b82a301d2017430040f18936120c2f68aa2814f161428785eb188a312459d8c4a80af2e545ba8ba317422e740968ff5054603245ac8056814b141c2118ec90a2e0f1406d84b31db200e42c285c11d8202945d58ba717662ebc5cf85670946134c5ae40a581b600e4760850f0a32437c05240a18a0e108c2138ec90a2e0f142878519096212cc2df8eb909ea20340fd80a1014b097c83e40a18b260b0c5d58b95175e2e8c5d08b9d09460a8c37d40538012014c0508009014a12cc1e58ed90212071428b8591084605ec15040a581c60f2c20540a189660f2c76c84b1096a305c1e683d11832307c1da823906e62df41d190d50c1e189421385850a1e145c2c88bb920062f64857844b04e1014e004805301420aa460b40a1801212c425a80a501c608e41b983a3055202845c540a5801212cc38185170a1e026c1f780a5014e12c425984f4814f026c287851903fe07d462a8c4504c2091c42340a58136) (q (ReplayFast.packedGroup 6 0x13746de803d19ee134412a8d930ad2090c0268051009e09cc334869b09d900ee01e8cf70082361c32a8bf317e200ec06c8db7011a096412d80ab015e369428f900d070636f41de8f7f011221f440583450ea9023601e8cf7007603646db80d31986035c6c980690082361c32a808d039e075481981a309ba35f411d8dbd044202243b9408d807601a40208d870caa02340d1808f09c20742046c03d19ee00ec03480411b0e19545f98bf107ce1f4c0e8808d1d99023e01e8cf70076035c6c98da501b236dc0698cc300d201046c3865517e2145428e81a31d2a074426e8dbd01121e2c405833d1d9e1ed47618773209a01ee1108d7c807700f467b80411b0e195401d8bf3011e01ec1ef8db7013613746de80a301121c5c0354089811215ac6c940a38caa01046c3809b09ba36f45f9803d19ee023c03d84e117e20f9c10183df1b6e07c40e48d930ad61e2c3ea87a50b56028c74d880a814700f402083430aa6094476f85e2813719540208d87011e2fcc01e8cf700f62fc41f381a303a2075c0fa8f2480f702dc010807b00fa3b341be408f807a33dc0208d870caa2fcc5f8825904b60f9c28f8655011b0d8c1bd4089807a33dc0208d870caa2fcc5f880d703e20954140808d011208340208d87007a33dc12a8bf117e6195404684df04a60f7c2b38db6811b01046c3803d19ee09540f880d70502195429f85671b6e0f7c204408984aa0f9c83d84df04a5016e6f78ff32135015e123826e80ab0534093907880a7107c2cb40098be22242003c00506d2164421440058012001c002805301e208e402a4053811a002421180071d920e8c029808f171e016c60285070a2e0f140448057025603dc2508caf1ea642bc5d7815517dd023e004823900ae001c211808f011b023402b408f8952329a044c6410012014c0038623214e015c2118ec907460224801808f0472026c0ae8beb094a2fba04dc0570012108c0038c01094a3012047c0570012108c0038b8f16f62de424e90af1721015e0038053025600b400280091d920e8c047823901e2026c05380570c82190c0448b8301be2e2a02bc0070012023c11c800501e2015a04dc0070012023c11c800501e2014c09580a3013642fc0038009000a03c4029812b1d920e8c311808902162e1414e82a320ea2dfa04dc0070012023c11c800501e2014c0958ec90746026a051c0070012023c11c800501e2014c0958ec9074616fc04dcb93217e0226789862320560222047c08f00aa014c0028009000e12cc381809b18b232b464e81eb0712429204dc005011e0284464408f8b7e015400484b1096613d40ec81fb0e06023c00380530256065c8528641070e188c04d408f80a631b46198091011d026e0298c311fea31aa047c055000e015e029812b032d01560028007019e033462c4053801212cc38180090846109c76483a3000e00145df80cd1796014c5e68387179e129402a84050d2e191c2838517078a064c0cb8127176a05745db8151178901560028009084e15b45df4053800e00140048427177e033476483a3096212dc11c8b7700a62f542df8bc1025e01540cb86411e26023c10d8221228e2eea029c009084e08e45bb802b000e010c0028bbf019a3b241d180390a1e146425981eb0712015c5e0815300a62ef406c84d304c22e5486a82470c1e182c50786030c2a063489b4057871200140048427177e07ac11c8b770056001c2118043019a2f3c76483a3025e42dc78e860f093a43548638bd1172a3d4c5db4053800a00242138bbf04722ddc01c85190a0e12cc7608bbd09a6014c5ca80450866418c0fc8bbb044220e2029c009084e00e47608bbd09a62ddc0028bbf1d920e8c28785190966026c86a824704c2183c3c2865300d6070c0fc819d177500160048423084e3b2401c85170a0e014c1e280e516b600145ea80a71796015c0f681e117823b045de4057800e0014004842701462f04097805316ee031c0158b5b17aa015c02183891e39028e00380530012109c0028b77018e00ac28384231d92145c1e28b5b17aa03941d1803921be43a45ca80470076012c86a8bb51796183c0939012800b015c00485070846109c764851700a60f145ad80070b2612cc00280c701822e4c5ba80a50246437c5c58b8105820b0c5c284d316fe0a8c52b4005800a028c00340a785520022002c05702ce0014004850708463b2428b8053078a2d6c1d1800700722e4c02d90d518122ecc0228f531eee32d456b8bf4800b002421184271d92014c5ad83a3000e2f3c5c78cb320da04ac0638c9f00860e2405390d50112425c5d780050436048c1f990471e55029e0048423084e014c0038b8f018e2f3c051c12b0c1a015e029800908463b241d1800700aa02345c780c720da327c05180571809028e00380090846014c0468b8f018e3b245ad8cb300aa04ac01683a30712028c5d790d50c1e3c4c31290b71362400c0f68c4917de0c5c63840a38012108c0298b5b011a32cc5c78055000e00e402281231eee31246d98bee811b129c003405b818e015e8538b59218d01560048423084e001c2538bce80a700242118427000e08e40298055179e12945e6405580a6023411780090472108c003805500ae12945d78c05214e41b4310915f0c2a042202bc007001208e40e2805280ab001c095805301ba002411c84230072) (ReplayFast.packedGroup 6 0x1aa057c1dd015e39541d38e50815f0eac05741dd99a633441d28cce83b70e9c66041698a9605a20ebc1dd03d238920e4c223043e32da0e2c223043e33220e1c55f0aae07420d5c54d1bf1068e1a08fa480ab03b402a408583be02120cbc5a30d6d046629781188007081c00140a187ee02820c9c56107c5064623e8430831b0cd478a4065851a01920c0c1db21a505ee2da8ece82cf02fc89b4001807e00020aec59d1e65054e1a38488827700340ff8eb0825f07dc1aa41238a0a142c1f7410b82b605946ba405783ba3d8402b41099e9e3c1c376405b833a016a083c005170e0e9c64241059d220fa427d40f7801a3a82078c09f218622ea048c12d012203da064c2d903e60c5c06481d30b5e40a2064c2d90046047a060c1150c6a0d2205bc6d507a502ae16e8fb305c1029612482471c59028e68c8d11048a349a047c8dd08ae2332044c529040a09ac1134067804200940a4406586520afa027c92511fe0ce4482403987fe0fec5624037801a01ac87481ff0b8100d6166908a802734bc1258e3680233f6487d8358801f141428a823e801b00440068f2f001e004c2cc852b0146023c01a803705f63c8c16382830b2a0c6419680c9009e00e43c8404f801a0bec7918589002612e4033803280731eac7a086fe8023003400880a30f7616b417d85c10022028c3dd80130972019c0784013801a028c03280370072019c00984cf0c7616b417d803381e21702009c0a31e961d2a008c0ab0019003e0078746801b0294047800d00221dfa006c00d020a17cc00880a50f79004601980c0801b022400980c11e220df40088067011e074408280a5001a019405b800f0f961f0c3fe804f0fee13d427587db06ee38d4696824b1cf5041606080a50f7e00ce0448065006600e47a6840b1f41029605280890f8e003c3e585f30f890296052808f0f12003c3c785f30f0503c678884f4814b0304052836c816702740898cf4814b041c2318065011e019c05282810aaa0e4c04483a3081200dc01c81050212042c102812318b637fc62b84190e0e393c112803700ca02241d184091bfe03c401a8d4b054e315c62d800f00720eb41d580511d321ba42ea80b31009048e01b824904423832085c00f0ee21ddc2f98766821300cc668824919b50416032808f00ce02941408555072602241d18409001a02dc078800f006a00cc01b80391a5632ec6848ce7020a345c1ea83ad04420a9415386a31f521dda052c5550726019404483a30812003404780b701e2003c01a8033006e00e408380a5175a34ac65d8d0919ce2ea408283ad054a0a9c690810908c60f5435185f71d32175410483250f6d04261b680c0814b041c032808907461024060800f011e00440098067013a1cfc0858f7f03a20df42db80a50ffa04243d4410b801e042c3ab85f30e9d042e032808907461024060800f091e02943f787db0fba3d3c35d86a71e221bb43fe40a5802602241bd80c100ca019c2f987d1014a3c443ef87e309ea0ddc2758e88821306fc71983d11c71041e1fd83f90fd1041601980391a560eac65d410384d643aa044c0a31eba003c04440f18f36003c3ce85f30f2d039681c81a91855037e2d680de801f03042d6800f01bf3ab42ed400f865e003a06cc2091e61033e2ce8faa801f03042d686f52252172c007801100ce3c442f284f50a0a143c79285d905364072064c08f0412081c3ad40c18e96028e051873e816715bc3fb84e9099902be1d48e4e815700d401b83231d49029e17d85c0814b00dc01c8f88811f1ccc04785f10e7d028e2f8873281370ef40e685bf1fcd022640880890fe502562568f16811f1a343a5408d9b7e340c6b940898be62022039c06d017e041489b4051895a17f432b8b22809f14dc881403b877a07342df82dc80073efc18d86cc8003010401e86551b0e33dc01d80010006330c028804f0a6e3b2c0268d7d1b7a01cc6c982210ee61db404484bb1b6e0edc6d7407381ae441a027c03d19ee1954039804f1b7a02243a0404f809e01440018cc3000200ec01e8cf70082361c0fa84c3098a36bc6be83a70ec608846c980d70501013e02880411b0e1954765804e80a300ec29c853f007a33dc32a835f1b5e0144039cff91b6d014632a80411b0e00ec29c804d1b7a14fc0018cc301120e9c3e04003800200ec01e8cf70082361c32a907d07be36dc001853f046614e4027cd7d009a36f404480510fe901360fa8ffc800700f484e8cf6800300f467b80011986034c0394001811a086c000804d059200f467b80411b0e09546c98003009e08846be904d053a0adc15e8d9b204634e2039c08d043600f467b80731d6d0236000803b007a33dc0478cc301a601cc11a809b012900060208d87007a33dc12a8d93048600040278d9f011a028c8208cc2814701046c3803d19ee09546c9808d2176026e0208d87007a33dc12a8d93007614342828bf317e20b9429f8db70ada1dca046c03b007a33dc0208d870436087c1118d7d19863b2c29b8fd2809b00f467b80411b0e095401d850d009a3ad4046809b046e034c03984f88137023401d82351986086c047c0411b0e00f467b82551b26090c000804f208102360208d87009a3ad46be803d19ee09546c9808d04424274661408d807614143b9808d0bd21de2046c5f10ed1014625d835f1b5d013632a80411b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x28d2153ce0f1c5e39846d28085833a0212150c96914623efc563429f92ca0cd44a2428d867a0ce4499403b85ba00ec3f540b7816e26bc4d585f1134102de05b868d127d02de05b895f06da0a8414f80b712be238c1a0836d0b5206fc4c88113054e261c2458999051a25c410482890de619dc7cb42a78a9e02741bb816d13410a86231848f092226444cc8987053e051e2d581bf06ee10bc77440b7816e0a344b840b78b6a1794287836d0b9a0be405b81bd05ba3c9401990ad03fe051a05bc5b50bca15744c385411e2226a44d58fb7127e0db423182a111c6435c4d0899113320ff41bb8ee9072e02da150c20906760274128865f1dda3ba44c8429f9e2226a2149c209067a0c1a146c5df032226b44d085f3135509f62758fbe83231bd4195819110dd09ce2a7906083230c9c757819084df39cc6b182a51c25099e4db91531305064637a83270bb614346c0888104de0c9c2ed850d1b02141477a8ea704c21bd414281910ef626dc4c189a707fe3db418780790b1225140f9822904ce03dc0cc8e0b06b20a344d98eb9037e13ac71d426785d216244db88e706823c2c14689b283231bd446d83270bb614346c08f6d061e16241308079032207ce0f981ce83231bd43a6826100f20c9c2ed850d061e162413785050dea0644114c27306a906460d4859d0b7e139442a84bf11ad01e619385db0a1a0c3c14c85890d7a141403c819104be099c022827c83230c9c2ed850d061e1624024819103e63a5a0c8c3270bb614341878589032209f411480f680f3176c28685051e86050c03c827d04c50a462d78f211f7e3e6414881f383e607d42e042919eda073a137c6f511a109861938f68806716b40194233850e02520fec54b0a8a2862063d12706720d0c4de4055818e01520fcc1fd03f208da078c44f013e2bf41d180f0841712bc1bb86e080e7058c039413581da057c09a416780ee11a421e40bf817e3bdc0b341e1867a3f4203bc5f10bde01dc46c41918b5e17041ab84f103c20d5203bc0770be21774193889100ee17c42ee85d90a7a08ca0c0c5af09de1702067cf25064e13a413840778322117c10585f1032201dc193889080ef11a438980410be2064446985af0966172c80e828304c20a0c0c884690e2601042f888d3096616bc12d85db0a0a43f42868eaf00ee3a9c33e867505d20be41378181019e28ac2d282d3037a0a362df84e483032a9c0c085a505a6080479d426f8be226ac4a7898112c612b42ce826e84c306442348713008217c446984b30b5e096c2ed850521fa1434757820b1d4e1b442e084e904c209c46c08181095a0a342ce8fbf1302264c147c5a30b010a3652689c50b463f420c0ca1503022a9a138ca3312e63efc571426184020d5212dceaf1d4e172c12d407788d21c4c02085f10322234c2d784b31d4e172c18c8eaf00ee096e17d85c10836109412d859680ef06442348713008217c446984370632176c29d8ea7041614342d7850521fa1484757826104e222447af831305320a5c03b827d0372098c7ea822484fb09ec07b82738b8204ec1ab422599ba089470742718be225cc4d5894f130236047af84ad0b3a258c141826f8b4a16044c942618e2609844b989431b02154c359896284c31c4c2e288430aa608142f185770b4a140c1ca8abf1b0229f2105c4690e2601042f8819111a63a9c119820b1d5e16bc75385cb22360bec20d84250b82402c12dc2c7051e451a105c4690e2617c40c88ea70082234c2d784b30d26082c41d841b0c7a40ec43e42338d260cbc105c83b207221aa0c8c5f10472064411985af089e11a438985f10da2168c20785e309fa15042a985ef0d961ae47878255143a2abc27484ef041607345b389b522223efc5314191846616bc22784690e2617c42d285e30bde13f42a0855321fa08e420786cb0d723c3c50e825509e216fc0c8820100d624b412cc19906b509562d78f7c847317bc5a0423388d21c4c2f8804111a508a60cc83588303154c35940fd865e21aa020c54b229500c607e83ea801701040058180805f171c899402d8e7208cc18c8229064a0c8c11c87ed005a09543d3402d8ba200c4002802f005a0be42d882930dc6413417090771a8610846a042558eea200c01785f1101e1a347a6878d0aba02240df87c90cb23bb477487d884531c9439c823304520cb43a283190e3e166c11a86710e0a1754292873c845308cc18c83330e8a09641148207040a1ec43be868d0bde1ee2114c53105f600ac01782290cb2195c32d8eed0d161c1c2ea85710aea0954181825b0d1a16b42f285c10a8213a426b81bd05ee09842f98781066a1e82130c787066a1e8a12dc25b0fe217cc403425b8bde17b43f342598eca17cc3b742558f6217cc3d942398e6217cc39e42358b3608e2119c3191d4e0cbc193845f04aa17647b58521046a08ca12ac31908ba1c94015802f00621cb4393871b072a14cc10382290cba0ec2129c075028108fe06e8280847300bc016831d055508ce017802d0eba1dac3b0859d050e1b3c1194235805a1cf4392871f0e6e13ac1438118846700bc018859d098108b62d383770a9a11e41cb840f0d4a0f4a006c00d0865089e00683a0843f0034148420f801a43a2106c00d20c508060068f5083d7003413e41e1801a3ac20efc00d082507760068ec080530034014406b801a) (ReplayFast.packedGroup 6 0x176c2828f4d0a1a1af417b850d0d7a00442828f4d074622541ac850d0d7a0d5417c85051e9a17841d69055071a05e401c8cd9038a395a1d6c3070be227841a18a70807300e47e48ade807300e455d83fd15690e8e4ba89730be225ba17bc19b01aa415416982f687430e842b685691bb90e866e285671b9506d62ee845d036907261a988ec836b3bd41aa8359025e3a9c00885db0a0a142c0da81c90722011406a80f687230fc4171ce0b0819072617f835505f20d642828f4d092e05dc0bc819920aa0a3418381dd05c6072468a8d8b1c32092c168838e83930724124838f1af2088465f438f93ae17c44e942e385fe0b8a0e4c1c91a0e088465c438d816241520dac2ff06aa0be41ac80110a0a3d340f38493036a09b40cd430f8ad2395a171c30f018e2162136c2fd01ee42d48588149209106d617f819901aa09b482a828d05c63362097ceaf1d4e06d40dd82fd025d06d67578ea70bba0bec1aa81f7036a0684754438391620ce4439437f95060ce4595437d957e17c4560436395aa17c4568435390fa0d1419b834983222ba2194c32915490cae195847708e211ac59a432b8656247c2328918865711bc234891286530cdc57043219c7239ac70980851b6d0c7e286850516e50c5e75785b105f23c94114804700750c4e18989bb068e23c2189c343068a23a2187c31b05190a7e49a834312a50a36146829e860f0c1c5708aa5066a284a183c30713ba0d0c5364307867a0ce44e742df85a60bdc16f89bb126606a44e842f793ca23ac1a289c885c70b8c16f89e5068a23aa171c9bb12660c6c4e442df867223ba169c26d05220d0c1a08908852321f453a85f114d909b619e83350676240a130c5af21fa03da127c24f02bb022419c826101120ce414e81031d4e16c417c8f2509d209340ae852f0a522c320aec89d05be0466103831b0352000c23a811902ba09b4345812d06120bc434186231fed093e14e808902063a9c127834304fa0c641938abf14d216c417c8f2509d2148c183427d85221ebc53485b104f90a467e0826184c229f2127c24f13e217c44f5427d85f208a2127c07905a62afa081cea70206259c1278191064e0d141a188e1126e0c4c09e807882073a9c4c0897d0206260c75389810be225f2081c10312aa1a347888f4d126e25fc2ae833b12ee23841fe866d12f608b44bc410386720cd4171408981121c340818ea71d3a40e4418410381121c44790829d1d4e040c1418285049e09f453485b105f20c3c792427d9e420c9c7e08f5f0bb63abc53e850514f20a4413e8a7a849f3a9c4b38fc112a9040e753810312fa0bdc4c0410381121c44790829d1d4e093c08182f91e4a3f04187c4e91f7e0c1e55e824d8962069a081c24d113a040c58282e5111d040e044889d0e223c8413e810303220c9c75782df8be22c0a081c0890e2222743308abb14d240842f88102849f22742d6824f15820b4e2f88aba849f1624755424d81121c3c78c87111e4216bc7bc824f157e2c340c883271f823efc2ed8a7d09d214142e084e505d206f4126424f849e2c0c1728abc849f16bc044870f1e321c443308f210e12093c7df831909d2176c79285c10a0a0ba427281bd0d8e040c12682618be229da126c5a505a5040e0c88ac10d1a2762044c10301123d7445041b389d61b220d3cf6b0a6a172c2e0841b08463fec0d981a1099d040e04482df1d4e040c143831b20721a4434581a7160e14a42a2824d160a12bc020911d0722118c7498afd08f62bd2126c29d0b5e15647ad824d1605069e81c868b06360a1c14e8ea7034e17c457f84690082234c2d78559049a2c34127c52f1eb509362d7824c834f17c481c868b06360a1c7708f810a4214d42318b0d00823d6c2d788d28207226c0818261049d040e44d81030b4a069c7e0824f8be22afa0d3c5f114f9040e44d85f1157e01e42f88aff13e211a47e8408985be0224576810322322bd2081cb070a5206445848abb0d1a16b4143831b040e40e44f586910d261a2c13586610bf23d6c1278b03121a3dac86b844f15ea3a8c57e4089880e0b7c1838287063640e4348868b0cb6040c5788529061e2bcc34685ad13ce3d6c0448aef034e14d47b58423099d0c3e2f88af082070b7c2038307020645241874103913a0ff42a3852920721a4435786d70d160c6c14381030b623c947ad84e90ade09ac18b868d13d23c4437b89ee862f13a457d8b0f0dee13bc58841038a5240e4348865b0d16081c18d82870b923a9c0818afb063e2c442d783171eb627cc587808909de44f218fc6d70dba3bbc58783970a6a3b845804317853a156c2d78f5b161e0936277913082070ff42a390390d221b5c346810313d2093478889ee849b1b7437b89ed09d21ad2081c52920721a4435786d70cc2196c103831b04d61b1c04481030ade06f40d384e90b663bc4585824d14f10c1e183831703222afc56083fd156e3c441c0888f06ee39e218bd119061f17c457b430795e20b9455a42f792ce0b962f8819085c7260c346893685bf3a9c41842d983ca19e2075c0eb01d235aa163cb1908ee11cc237890e83cf2c740f342c5804a009c14d4057870a015a160ce07025a351215ec1331b8235b40aa8cfe83cf079c5928b4c8123383c6f98da51bae398466e814d01210ade1ca843b081e221a155ca69050a28ba154ca75050a)) (q (ReplayFast.packedGroup 6 0xef47708011064e0c6475383d110ae220446b883d11b60f4e13580d887a32b542328ada879f29dc19a89ea878b257419a893c8777081c2999045005e2c7a1dcc4970266375c02781c887230c1c0fe88cd1116178c3868e9d02220e3681c81b486ff0044197832714722c240ae8aba85b7035c035422582020eea012c369000a172c01280ac8267207c4458133117507961958225124a2cf423e8b4c815b03ec08e402586d2001422f85cb015a05dc0d6835f004a16c4793842320123ae42ec82db0a0a139a056c45f015a00940d6c4231ed500961b98025023d06ae0f282a30359065e263903e822303f40cb886e815b02b47b78f8100220cbc83b811106d2001422f83271d4e172c2d882f90b6e108c80481a7080e079c2ec828305b606ec1b985050a1a148401084e7012e3ae412f81870652216c431886910c2217c81a85c903550ca6127832906fe0a8c6b183a91acd0dfe73683a91cd50ca670983a91c29093e65e8cd70546332a0c3c011065e217412788a0815b0da4002845f00220cbc75380ad0b620be421181a70bb20d7c1b08505006103e620e831a815b011c22f811f004a03e41b9853509e644240cc80ad030d0c6e1b48373000a3ce2172c2870d920ce408c42ab80220cbc193815d0556093a12dd0e70ff10626023804905b906168248189030a0354035401d803a0a6a03cc079147906ee008832f1d4e06ec81f825985fa17020dcc28514d906ce02481f500d506462f88a70825f080412c806a819309740648182812b17c44c940118bba117400840798be228fa008c0791d5e00442ed8505012a3d345a840959d5e01e40088b4f0be22d12008c095025e01e400885db0a4222fc45d819105ca22220c8c1b305c616bc45e409580f23a9c4cb8ea700f226742ed85050be23d344cf407980f2176c28686bd012903962a285531285037e1ca8553040a00bc35d87110af210ea04ac0950322176c2828eaf1e9a234204ac19101be171c09780110bb614840dc828720720394347859f0b5a025412ac40f117106e60c885db0a0a3d3444a419181be0d1409781910022176c2908eaf050e0c6c10390390d22196c0dc84ad0d920394591802f0b5e15942a588d28373233c2f888c481bf037c75381b5906e17c441d40df9d4e037c41e412f825e176c282886b036a065e2f88864832304bc0088ef502cf022442e407980f204c409780110bba113c0c8816714b2065c06f8a5a832f15140cb8a4a82cf064403c8131025e00442ee844f1dea06e4234807702ce17e4207843f072a28da0dcc079025e176c28281b59e9a21ba0c8c079025e176c2828a5114a617c47a68a5480f3176c282819108c617a403c8ef50a1622ec58e837f04b60e440b8838d0652083c1ab419180f23a9c2ee8ef5026200442278eaf011222ec1ca843f0d761ae435f8f211e1e1a544648837207206d456e8b37032215140cb41b5802240e47df84e91e4a176c2828eaf1166222c8338879081e06442d2825480f304bc00885db0a0e3abc77a85dd1d4e172c03c83b9078a1094878841b0b2e06d40d081b8878b0ee403c80111dea17742128ea721e204bc75785bd036a3b9c1aa43b987720ef62f8848285c70a1c072c31b01c901e61dc82e30bba04c4008844f00f221542a985f1117e065c45a42e38772177c09785db0a0e3bd42ee85cb08360514033849302fe05cc1ab82e305f216fc2de81230202165c82990a8877306440088ea70bb6141475783b887773dec0a443b99e9a20f444a904311a10ede753808912910ed62a485470a8627ea1d8c997074717c44ce438d8722035c1ac437f828a0cac1128190865305c41ac425b8a161414022804b07e908a6114846908de2922114ca5108f6292a112c2251662246a112c481122906d66ab8e711c1e08940da412f8bb6141c2ee82fb04b6162475440cb87fe0fe445640519192226c1fd88a68023176c28385dd025e004417d903104b50046028801104520ca419c80ca865301442ee845d002208a41948079068b22442f8888a86530d142f8832910f90d1643c83298686210a0aec28702b901462ed85051e9a3bd44508ea70bb614147a680110452177422e819110de09a42908eaf00a202dc4cf8975134e2594256859d050e26540b7c5ab0b0101460b78895038a236c46885c90006081c1ca856300a10c5e1bf8a7707f62a82189c3fb13090a9640f827d8be2208a137c353125d098619c80b4809f013c19f832884533a9c2d882f91e4a0c5c11481ff00c20a020e4c291068a013c2f8890682df22540b7883c838b230c444833910ed06d6152882a82df0c6c437833910b104f64ef834314dd031e0638a2280233bd4171801081d311740f340118bb614141aa8359038a066417c801102e241540ee82611dea142c0b9839102de3afc0da812f1e9a3abc75381c911a60d241d685e1027a03a43558313071a0d0c515827d07f209ba1c6ca0d13e20424502431393fa0d0c54241c983920bde0c88894839317842f880e90746270c1a18a28838b176c2828f4d025e0d641aa82f9036a004417b8f6d0322048475f82fd0336035482a8313039e0e340e281c907471784137856d1c8e0a946a641c990fa0d0c0e4438d8bba110424b41c58bc203a66858e031a8a37f46be824905a203a40928165018100460da835505f20d640978ef51d4e) (q (ReplayFast.packedGroup 6 0x41c18b89cb067227ca083c2070b92041c1c783391436287c503820b13fd041e2e4833d066a2ab45588a9304162a22075cee10a0e11747b5845f00220cbc19385cb0dd60b141b980e588223d5c21440df8b5e1bac162829b06f606942734077840e01dc06f80e51e22230c19e827081cb172407283351516438c0c840e5941a28044fa89f70416282a06fc533040e037c0728849072a17247a786bb10a23bbc42340e58a66081c19e833501ca3d342a0887501d33d3c35d802f095e21ea072caad1526042454440df9e22031e0c2827080ef211419a887080b7117c00883271d4e016c18385ad21ae3d342f38f111da214142a084630bb2113c03b888b01be039406383ce81cb2a3419a8a0281bf282419a8a94818f0e54207843b0d760eec25788c680ef0f144b7405b88be00441938ea700b623342d690d70bce3c44768846300ee265c4d1898512fa24f44c789a512de171c104820a80ef3b442d690d700220c9c426820511161724008832f0b5a3d342f38f110a0a150423185d9089e01dc51c8a4114ae29641058a4a80ef022481c86910d260eec2fc84af0afa13fc21d8b4680b70044197832706323a9c2ef80c700ee006c24691171116016c4e18a03229227e202dc5df00ee006c38581311d4e004418c8327018e0a4c34a87150bc615ec02d407788c63e0403b40c792ba24f44c7896f01ca169479b86950e2a178c231847b1f02265a03bc8b308f622ea00dc03100220c9c4458031119a00441978ea7003620dc02dc0110632081c18186950e2a213443c85a503c100c622f80211d4e0094018883d074601dc2fc8f4f106900c6012803100b601e62f888be80b714cc1ca807708a217e421d8f4f0afa037c2f88a0480630094008832f064e230c44a83190036081c18186930bf23d3c45c402188c63e041de88c308ca22e2002c00508be0044193832f0042061a002c1531d4e117c00882a91fb20d3c193832f09d2000c01085bf0b9616e412684f5207e01a40ec81f51f2210340888079021e03a4002846303ce0f54282850b0bae00c4214859506c90016063814b00220d3c002805b07fe39fc72e8e0d1aaa38ac6d08173054603ac16782ee80b70044193831900b60d141a4405ba246236c34a83050e2a0782002c2a702e6001402d83ff10a5031e09e81a9018e09c2074c25d0162079c0b3812280f3117c274800300220cbc15481530b723a9c2df824d207e13d40fa8f9100d21034088814b1fb20d3c19385cb082a041c7ab842900f2090c12e8179016203a40b382a680f3004420a8003065e16e42e585bf1d4e117c1548fd902a6093427a81f500d210347c8814b09d240fc08881071eae10a42eb844f02020d3c0c583d500f206a40da828d11b60ffc25586c510de3c847df88d0836b001402d83ff04ce29945b4853305c5016e72e8e0d1aaa392466d8e2b0442016a0d4c011065e0c9c18c8ea7146a25d457289e50a460d2203cc011065e0c9c753830503fa04f403c8066827b004419380c704e217c44f0410781ce13a45b2810717f645640638271059a04a406041119d4e00447ec834f065e0c9c2e5811f02ea409c12e8137020e254408880c704e204f40d4829e82a73a9c22f801105523f641a785bf065e0c9c2e5837f0b72054c12684f5023e01a4813840d0399054e22f85b9049a13d446681f502a61764282850d04be06d20a9c45f0b72093427a8069081a3e440fa88cd207e06d412e80b101d2054c09141b5860a0c1c1c8822909062b3c88981b505c63f8c59b43058b4a16842d18a8e839b2d940e642a98b7e00441978ea706b616e40d3426983ca0ee446641a783fe2dac0d384f4839b0c1c08341b995722b3436c8ac283232a5c54c8a8b04162a02010c11100420a1c1428191055106b62f88ae280430a1c0dc401b850e0442002cdd31baa0e9c662400388be004419783270b9606b420e800305f216ec18d400380223a9c22f81ad06e60d8420e835f065e0da400284e9064e172c1ef801b08ba3a4c77090990896118c2828521091a4364098835b04d23ae42d784e70636165c0de81cd0506000c182802086130ffc1894305863204441be903506121a44182884d206e215a182c5c9067a22c441e88d10726378a010c31902220df418286910d2a008438a85710b3a15cc0f088d086fb210c448882f0a462232010cf210cc212f405b884f0d8e233a001c02100220cbc193810306fa000c190ca3f145e0cf44df400380060c8455d437d957a2c3c19e89ec8643000c1be401b8022117c0d68373083a0cbc1b48005064e172c00d82c51ff50c5e19a833d14fd09c61c7833910ad031e0c28011065e0c9c18c8ea7018e065c13883490a462b92138c13d0686148c5384197853e25d20c2c335067a22020b3c24304ba05e4058832100720fe41c14153860e090c12e817901620c8401c88cd06720c5a091c24304ba05e415340798bc61c443868f211d3a17c41c6827080cf00441978110804b0044197808900f20dfa00dc3dd00220c9c22f81ad06e6019c1ef8ea7004a0cbc211801b0bb10086008832f02cd006e21383730042025c00d835f032e0b7401d81f51fca3b7412d8123092606141f08329103a228444b815310890f8640b886f10be054c41f43df88463d2c2ec43dd88c60db4231845f035a0d841af81e70062141421185d887ab) (ReplayFast.packedGroup 6 0x6c2d882f91e4a000c02d824d0b96106c0338283052a01e40c34077962a27cc4c18a3f0a462c3a033c2f90b6201da020c01b05f216c42e580670836010403bcf3f0426165a020c01b1d4e004419785b105f23c94001805b049a019c14a80790506113c02084e905920c9c03b883d11b622544688533023101e679282f90b6200441978ea70d1a179c78881a71ffe459479390d105b901de7538011065e16c417c824d064e20ac432886310de219c07e885b10c2081c2e383950d961a347889057076a4432033c011065e006c2d88f250006016c0208ea708be0be412681bb0312172c2ec85050a0e142c7e38f570852165479f804d03ea13d4035809b1dba066412d8f2707de43ec24981e7065221ba02dc5cb08ba3b8428380e48083006c17c85b100220cbc753824d00820ec402d8095131d016e2d18ea7016e1714008832f081e20dc7a786bb0d723c842f880cf0466253a020c011065e002479284e90b6200c445f88c910d6233c45a82870b3a12b414740318be2231429982e510c900260088327111600441938008805f0a1c1448a2c80430e5410385c90a6612b42ce82550c0d006e017801b0d1a031c010845f00622284008832f064e0aac5178339144900c600883270062233443c8339111500c60188039816a2202018c011064e00c44688339035900c60088327095a0714033859d050a05bc4438339117100be02d801a8043006c346824308be3a9c01080df005e101c0188309134a0fe44c5402f88be008406f801b0d1a004419783271d4e12342b080b10082031c2cf85af016e0014256852d00ee098c82a819504ba080c28e85d9037a41342068423007244e42318375004a099c13b85e30e221b5c01784d9133500967408e0d097639d2010c01b08be00441938021091a158402085af004a01dc0ca840c808302c42b0848d00220c9c2e58041096643f403c85c109e204ba03cc34b069a032482a8080808302c42b0848d0d1a0044193800500ee170417e8210804b006c010803908c61a3424680b10ac2117c008832f064e3a9c2cf85af00ee098c0ca825d0406147404c904d004a383466d82211c91009622f8011064e0c6401288cd008201e42a2854b16b901e643c85e31d3e18f2020c88f15be159c26a4025804a0ffc46988db095e009429980790082152c017871080ef0d3c13c827b216a0804858814921e500e6058856100220fb477e851d0736064c1318ebd069642ac2e040218042006c346824308be004419783271d4e101c018805b0072124c01281e71916217c81c869101962cac88b83ba8043006c346824308be004418c8ea70796101c01082070062016c249802503ce322c1fc85330aa2233202dcf811dc21c2c18f817f04024152018c14b08be00c422e8f810e1639f4878817302fa05fc66d8df11b4234942538127017d008622f83cb080e1a3400883270072008444785af01d600c624981e71cfd00861e58039080e222c1b184d107960ddc1c08e788037117c00883271d4e016c03b80e9080e00c400d8039111e320c6438089020e0084421410792d225cc4b585f1021225d44b681038b5a435a010c02111090226008832f064e02245174021840a153c29983931d321a8c37688868037016c03b803108be03a4008832f00360084423885f20721a4433088ab115a40844394021880e004419780210206041c04489be820f153425782070b9214cc1c990450a061a4435490390dda2702081c40700422142018c5af1e2203ac0184021840e1724008832f0632155401081030a660e4c1fc8c830d821a4481c8f3710b1040e008832f011228f451d85f11e2228fa010c011065e0c640108089144a0f4c51e4021895e155410385c90a660e4c82285030d221aa481c8f370dda289a00dc5c908be01dc02d8011065e0c6475380df003620ac01083931052082437386910d4e3bbc3768527132500860748ea7004224e2074c07700b63b4424680308043117c03b80df0036134402d8ea70a9e0824010896312b2255c29380e9091a256a010c011063201dc753832f08be037c00d882b0dce1a5438a86910dae016c0c685a90d0e0ba427485c10b5a008401881e1091a263206fc011065e0eda00dc45f01be0f2c20385c900ee016c00883191d4e0e4c1fc801b190624ec4ac89930a923cdc10485271dc9037e03b805b1d4e037c0188f111da2262206fcea7091a03ac2d78988803701dc02d845f1d4e0f2c23683f9080e39fc06f801b08ba1c2c73e8173094e37c206fcf11107101de02d845f00220c9c75380770206037c14685ad21ae3d347888ed10a0a048c05b8107022204e44a0833512c104e608486d909d62672088c93b066a2562083c939066a255a06fc19712d616b486b8f111da225b4447810912d101de008832700ee041c22e8f81091e03ac7b585af01bd041e03b845f00220c9c441807700b6117c008832f064e3a9c08385ad1e9a179c7888ed10a0a1504231888f00721764227812302222242091c5d900220cbc753824d0b7e3dd2088c88d0a6613ac0dc85c7072a0adc35d8f210d3e1abc88582a1075e08742b7410780ee004419383ad05ed037e44783ad00220c9c1a48ae509d606a2063c5351ed63de40028f7480ef016c03b8ed1018d01de02d845f00220cbc19380771f023b84247870b08c61414283813901be)))) (q (q (ReplayFast.packedGroup 6 0x2f0c0fb822b1ee6165a021d0cb0c9a02d201ec043007903361c3838b1b51032604a890c80c7018c69840c7818e39746d082cf1c55031e0638d970596360a063c2cd05a23892060c2cd05a2389a055c2cd05a23792037d087092241f2036c06f00d902362da80aa81170334045406d811a01b467c81651ad102fe1658d6e816b12dc2cb4049809207c403540b187ae179c2f28505020902b66638cdb02c632ea054c04505b501be036806f02b6055c675409b8ace365204cc15f1b1d025e66a856719a102561ff83fd12150246682810b1be1022e7f08d011a2d02266f485671bd5021e6a785671a9501e604181de80e704ac0c7403d807a33ca031c15502b6369a025c7e109d61f92023c56d19c5000603c8087093e000407080870b9a160c28d85110b9600dc031804500960fc45d88ca3079a1f3c2f787cc8003021c039842319320e2c2128bc918c203442b68c6117a602240cd804717e600042e785d1191e09b463a81e9059a19e2023c14b008e3f2c0ba806b180e2ec464781d904923142039c4a300e502262e7851b0a12172c23084231f25021e044858f0b06146c288808b07e20354043817505c20774173408b9da632aa044ccab0b9e17342e88087012a05d40b88c8917da300c044809108ce11cc56d8a9b0602022a044c087012a05c4601817517da322465585cd0a363bf404b8099060231f444082cd0111026665580970b9e17342e883d0812f173c2e88469012e29ac1a189da812f0ce419e89cc812b32ac28d851107e23b4a048ccab0b9e172c04885ef08fd02462e688b081170b3463e8089869a31ba043ccab0b9e17341954079810e12a403c40879956128460d40818b9a173c24b407b8a0e145c1e14079893e308203bc2b300a501ce24f8cb0806b0494166803521120bb2037cd6b1b7e055467d406d80da058c0a8816119d901b6046814f029a33c2033c36700c20ac410f84cf01063ffc28a82150d39015e8618494805700fc05e802b00ce35446ae8d591a92352c094805680cf01b405e913f010d017e6e28e491c3e092c039405d9b62365c69b8dab00860e1409683f280b716b476885e50aae0e0202ac15f1fad013e0018892803b06fc2428377003901362f98890808321cc43c887d10ea21dc43d803b87fa08b201cc84b109a2114423884902122142018c87f0bda2202017c02f06760cdc420402f902a0cd440c4021881e3d8c751401d813a155478190ed0cf614041ec400d808a003200dce910932095c2f24009803e0072001c45f00220cbc193801b00061174208870b1ed6426475f911e8007000c2d685e700363e3a001c01b0012125c0f28003004204846d24021803607940048003092e004419381451bae04cc00280210be2318c44a402190fa044c45a4005854a00ba001c01b00220024001834b069a16fc09081e5092e00441938145000a008413780311bc215a46e4403182c200be6318908804307940a28041077100160f2849700220c9c0a28dbd1ada364c6bb81330ad205441378261120d000e00480c70036079424b8011064e0514004845f065e3a9c00185c10b3e001401080311bc1008643e82910ac6013c2f88a7f15362aa44378965005e0082018c2910266098463140058242004419783271d4e0b4c00280311b3635b40f682cb1b0e01248268d7d05be08041ad8d931fb2066c06a8569198633dc1a9806f0cc900c616682d11b9e38a40b08049209a381c16f820106b639147ec856919ae088447240059b7a0b3473740038036079424b8011064e0514004845f065e3a9c2e58003000a40fc13484b30b5e13c40908f571fba00c401c803b1b3635f4151886f008309840e4403b8242000481f82cd05a204947038e651c520b7c0248ebd09b601ac1008e69017a02a41ad8e4506ba0e1404b80e303c6017c66b83a71cd500c66a98d3d1a720b4c0948161059a03b406082611205002600d845f00220cbc1938ea70b960b242d882f91e4a000c02d824d028a06ec03384251fba443c24b81e500120d3c7ec819b017a455406a80e3015a000416e803b009a00c402a80411ab632f46b18ce91abe35342b6808a80ab0b047098e111a16370c6be83cd04c901060208e6b1c8a335c7328d1f1cd215b41e6808a8083000415181ab05b20c841b5805d1b5e03b46ec40319fba383c7308e771aae39fc1c582d88013006c008832f0b623c94001805b221e079424b8067084a3a9c22f82f9049a06ec19381450b9600241ad8d57191a43ec05680908013015400d8011065e16c4792800300b6443c0f28497064e0514753845f05f2093427485cb03120d6c5b58201006e02b419080d7008221bc0048031067e23ca02ac01b00220cbc2d88f250006016c8878067084a3a9c22f82f9049a06ec16483270b96051424b81e51a7e01dc099807b17a201e40568f291a720154127407b828a125c0f280770266429c313861109520204794840d2036093c05e915500de015404380ad00f6364a040ce13054639aa03cc4a91ac501de6e78d3d0546370a033c5b100220cbc17c8f250006006c2e585d90a0e3d5c05684290b2a0b82020c8df12960af44a3401b88be0044197832706323a9c2e5801b0b620be479284e90006093402080670bb214142838fc71eae10a42ca8f3f03ea13d404d80771106057442e406780823a9c008832f08be) (ReplayFast.packedGroup 6 0x5c7a2829b09f201ea016c5130a0a038c06d8038801716b42f285570a82144c282803d07ae052c1cc845f008a0d342e08043081606cc1a7804907860efc227802d00be076427981fb00da031c03e8079006a021472e8d1d1cc637347338e05049201c4076835d033a002a042c12905e21a04316908b022a03b469d40359a96034472080351c9101e66878e331c3e37ec7188e2500f2352203ec03d1b1e36ac6d88d371b2e33d46bd8079870a030c16c406d85ba052c2b6807900da01f406f85f3152a2a0c54f8a8d153a103c37c407d859e0b4471f406d9bee386c6a3806d1c2d01e601e80cd1afe33bc6c68d891a6a0314165867880db0a8c01a405fa2b600cc1188f8880930b741cc842306e213d40fd80fd05ba15b402f84a3114e21344638879037e012202fcd911c8601e471080851c01012668683cd1c39010e7ff83711f2500e60938f9280570bec15f401b86b20d5c06e820e802304842da805e801300ac00485ad00221184247848b00720d6400d811900be01b201cc4070022066c7c880e101b6035402180e900a2046404c8049007101ce453884d10f202cc45940498d1a3d341aa80ad0b7e032c111803f224220ca01ccd9d1a42057c6e8402b801217742d6802b0012049402480731f1e004e80d868d1da201441ab8f111cfa0bf417c8eb3007202a4009407380120d62024c00900e6406c070835100923c447a690d105ba15740824073824a01cc887819b0242038c06a811900fa15b46ed8db502be34ba03ecd191b22057c6e340739da2101c039402b891e00aa039c3550b7e0092033d03d1f8d017e0e080e880a73d5c1578052806f037401b405d8ada026a02cced1091e101c0928024808f025c2b4804680af15a46dc40559f6e0232015c5e51f1a144c86140098012109401585ad0b9a01dc1a58b6a805700242d685cd0056101c1ed80550bb2141c03b40558b5a101c22685cd081a01dc02c915518ba15a4659402b801216b42e6802b089a0152015c00900ae16b42e684951e0a01da012c02b0049015e0048ed1080e123c2d685cd084a015603b85070a2e176402c8c5d0ada329a022c5ad0b9a17942878076805715b40154043896612c427a80a0807f345c2b48d308057159c72c40259caa15a474640098b5a0114004844d1f1900260048045004a16b400d84950822173487d83d70696179478885c116d6141428983811d7207fc7fd80e900ae0a04046842300ce02d2012c045080e16b4012802b07ae12cc25880a11ffe02e2015c5ad008a1254375802500120f5c05c80bb00d202f406a807d00ae108c01582fb1db900ae2d684070e160f5c14183331ee63d347e285050aae0d6c26782e90b7e02241d0805110aa00ac13580cf00e6021a015c813105a02dc41c81511e1500960e385ad0012011424a870b004a1bac074802b1e6a0cca015c5ad07ae101c7e2829706b601b40f985bf007e02241d0808b00e6017402a4025808a002424a84110b5a17347ec8f910336071c1eb834d0dd603a42f28f110066170428285130702023402b8423099e019c7b94009808a16b42f28f8d0a1e15742af86eb065a0c9401280b901763b7417c8008804b16b47c684110bca143c07485132186108c192832d0aba101c3758f110702157c2e6802b00da00fc012871903d500961ad85bf05f20bf4828804310420444012405d8ad23592015c325065a16b42f2855d080e157c28a85051e22086c7c8819b069a038405e80db0b82023411d84e903aa42cc0738051018e017c0eb805d019202b40158cfd02c23492064c8f911f6240447f86d911f9015602a8d8f1c920b4470f40b5816a133a051c06b216a13d400c829b1f0d0116022848f01e206cc2df85ad1da23c4405180a5a1e600dc1ad40a3880e05dc0974079814a028c0648e4a808b123c768814b017a01140bc80d7027a16b42f28513080e0e8404480030265011602280e50b7e455403080690b5a17342f280330a2a144c0cc8183204e047c7e2800306b60ccc8b490e11e3e06bc03c40a1a0ca02842b48c5881cb16b42e685e50a1e06640c18f252051011624785ad07ae3b44072804502f241f42f285050a2a04e40358037041a08ec0fd85c082733b442d685e50a26052c05e80d7027204f62df8edc8273101c1d08089066204ce230805900a201cc6b040e581ca03c42df813306b643cc0f5413381ca123c07881b30b7e3b4420385ad0bca05dc2ab812f85ba0412078c5ad0b820d3487980f6811337d404440e5833203942df827f06b503960cc809f891e3b442d685cd1e4a09d4814818280f7027c20d842300f6165a04fc00701c9016604f805901e104b61cf8ef8825743d4199412788464052092c09f00b222ea064c24b1c41025626484cb1ee6402201fc09501920fec488403d807e00f2091c19f0385046640f85f310490446017881a814b0294051410b891e094c861401f803e06da084c73507fa1ca203bc0771ead041e258842701ea133a082c05101fb031c02040f581ea184c02940eb802a0502074c5cd023a04842da902681971414812405180a2032c1fe889681cb40241e0407f846e402432681a10a720dbc014807f047902666e280991a2d037e55183fd150d01566a58dc51a2e01546c7405f9a2e017c6684073a19201ca068cd4b1c820a8c6ff40cf9c9237a40a88dc4816b)) (q (ReplayFast.packedGroup 6 0x1b8c17c835b03e201140018061002a13bc0e88217215e0db403fc0390091005617c835b008a174403f811d08b61b8c0f884f503960052038c003104a208c0388007104500560518014814b028c09d406181460802014c0a30051017602e80ab00c1017602e8d728147028c001874881471d0c2f98734814316a4139409f8b2a16347d782f500ee0b0a04dc5532299015e104805680a304fc02840999242026c04c89248137001c4904099800617b449140958b52025204bceb5033e3b6c27140958a9e06fc38040939b6e39ac1678e38812317cc4f140199e4a020c00c40578b4e015a029c17b0b6a3f1c888828b05ea105c029408d80062be457a85f315ed015e1bb84af0b92103c1cb86ef0da6181c351805709ed022e0018eeb109901d6046892f011601d2046c08b122e121c23d891c811712042438b3280d70ddc03540598bda21aa00ac01500b101de00a8076811300548144087802a02c2042c0151ead020e00a90ac80ff005407d407d802a3fea03dc0150dd501e600a859680eb2d5c23e8b4280e70c8c7c5406d8afe01b2038c5ed104d01be236814680db169c21a406b88f20082032c55710d100562c2850f0092000c2f28137002a3f6a031c0631f2a21f2031c87d2256241a030cded059e379a02fc8ed12520634483402d818200b46cc405d817e35c202dc5f1047101660ef8fc280af092c7d34053806e0b0a024c0530006012202ac2490496388a029c0071191014610c808280970b1c59e8925090a2caa024c8cb21ba2332022c5b121b500e600a8038805f00bc4218045068e0d0c40c404591020d0441340439e2201545b182dc807f36ec6998dde807b298c2298a5280733f6c46d400b80ba002a01bc1ef024500d61a090ec806701c409a402d859a0b2c6c2401f83663c9200dce5b061e3a3a00ac0150be617c446e4015919a17b44654013892e12641ce90c2801f003c7458ce5074e3a1a007c00f19be0e94670400f87520eac741400987560022006c0eb044d0026729856d1d09001e1b68009000e03cc212800f001a109c03a85ad0026405c768848b0285004e87c85e4801f0024003842501e617342d6800d00ea043c83f905b21e200dc03b805301ea01941d9810b0291003600785bf001a001c20f84270b5a173478885e50a0a143c2cb80771e7a13cc26782b51ee5003e2d685c105f6001c75f8008801b001c004800d0b7e16b42e68f110bca141428a810700663ae4839400d883e109c2d685cd20a2170415c85e503f2143c007859705761932005c0571b1d001e2d68007001619bc80b400b800e16b4004800b0b7e004c7888f8d0bca122c2208407081600341b88ffe801700542d685c105f6000c0058009000e17347c685e50886122c22084450a1e102c2cb812b1c1500562d685c105f63c9400480070b9a12440b9848f080e416413a85e506b200541868224802b143c120859708360032005c0070012002c00a8f5d20b100562df811b06b5004e248817320b20d6a005c0070b5a00242e082fb05fa002c2e68491091e101c205905904ea17947a3853f1c16040428a83250476007c0a4400b8b9a3e342f284430916110428285150a1e165c214840720b208ec1b882ac800f001c0048013002a05642df800a802b004c00385bf001205cc005c00b06ad004e00980070b7e16b400490af1e223e342f2801509161104282855f0bb2006400d835b1d66014406388790be621fa00dc0070b7e004c2d68f8d001200542f285050abe173428784431ff611042ec90af0032122c78884630036062c274813103363e4407081d506aa0c6402880c7019200b42f98a8713aa05ac539402d94da2a0c0b589ce8037111422090f5033603841aa40199e22451402a401380123c4400385bf215e16b41eb817306b607fc04681d50bca44ec248848f0209002e117835a800f00b4001868d0026002c2d680071e8e01bc00490af0b9a3c447c685e50886122c28785970202006400d8109006a0244031804b0be61d2201ac7510be61d62016c0130b5a002400a80078b5a00242e680131f4611040038101088610a480485c10d1a122c78882fb1e4a000c85785e50a0a00b485984cb01f100b61418f590232014442a80730be622bc45b88d510fe00761a0801c803301d418681408027002400585ad0bca004c89d80750a1e124478883d7091e118c2e681011e4a0524016841b0032165a016cf110bca143c00484630b9a43e4804801981fe006c42a80410e521cbc39d81470e55004e2478013002f000c23040138b5a179428285d90b82123c005812500b20d2c009400b8b5a00240b98159001600567c685e508824052005c00902e616b47c684410b820d4422184290bca143c2e6810109163bfc2af8505000642bc0cd8f910126018479282fb069a01fc04a80f90232014442a803f00e602742f988ae801300241cc800b1f45003628283c68017003400585ad002a16fc05240158b5a43cc12c806a801b002c03485ad0012173400a85bf22aa00348148f110bca00cc763851306e2412c793400d801200340c14015813e003603485ad001a034c89d85e4801716b41eb84910012118c2e6805b0bca05dc0bc85150a26143c2ab800b1f9a00b42058015036616fc16e835503fe3ae414081b11df6106c05140159e8e170402980f71e4a0bec1a88019002a) (q (ReplayFast.packedGroup 6 0x16b400085e50aba0f5c7888003002a018c055808b0152019c0378064800701ac447803d012a00ec02f40018002000c02485f30b5a17942ae83d71e2222fc45688b50116234c037887c800701242f985ad0bca15741eb836d1e22123c0048015009217cc2d685e50aba0f5c7888091111e2b2456889070006000443e4005800e0012000c2f9016e0034000835a801b01fc346800f001a3c441a580a51e9a1574003801100863acc43e805d09524164063400f801a3c4404c8f4d0b5a1574043800707022ce45088b5d164e000c1bb809d10fa348c00a833b15bd00361a5800d0d1a3d240ff8f11047e3b4482c8f4d019a123c89d8017001601242d6868d1da2173405280151d6602240168040801b0c940054001801617440198083008a066c06a8f9100920294006800f0822000414b807d1e92032a000c0a500663e440cd80d5001617440418045001e01c402480c904ba0064000800709163c44004c00910f900060528049006601c40cd80d50016174404180451f22032400c825d0116036c0008499005e004c010801b11021b7c46b401b814a032412e808b001a01cc02c804901361c3c78c80310bde0a140d1806280330974045836d003e0152007c00b1f1e3e8c0f290cd0192097400740138b5e009c2ac80791e9a125c1ce807b052e0144014400f80aa022a006c06d00fe0be42de800d1e22001c1b68f8d10fa122c004400d80fe0d3405a800b80fe001c03080ad00920064024804d009d002603888ad11a622d4001808a800b016c43e80b100a6015c01c8003837e153c00e40018002001400180770b7e02da002c5cd00fd000600180a1014e038c0428049033202040004003884a028406d80e3084e0f0420f80690b7a16b42d785b118fe000c75f810f0046074c0cc80130062112401f4003814216e42d88c7f0b7a1094213819901c2038c2d885af0b5a036c1e0818b000a004c0988031001e002c0468003015e009402385690011002e1e081130016234c01b800d02d2023a007c0b3013100366da81db1b59001608680e101c616c42d6858901b60f0406a8005006a04b4006802b21560bfc04b83ed078200c403a804b0036003c04984a3160d01d60128075018900fe04f81e50189001685c8311013e07946ef803f000902860cd8033819a012403f80071da23c442478061116a22b44698033117d00de58a8b070bde00da001c003018100c60018030813f000c092408f8006023a04ac003159501ae0018ad280cf000c4604065800621fa031c00311a9018600188d880bf000c56c405b80062d0202bc003165d014e0018a1c807b000c573403980062db201bc003162500d60798ebf06460032010c00300b5007e23b84711171006601080190be6007c43e403388a601aa00fc5f3003e00d478885ad014e13a414e88d3066a0a24104854f0cfe3e741858095037e1a1c09481e905e603b436d86810bf61854316863704a2045c0618fdf00de00ca01ac03509a200da01ac01f003217cc01a854f007a040c76880bf00a6166c143831d00720cd45488a9900ae2a12029ca2b149a294c0378a448073170c2cd8287063a3ee4348868f0cc21b5c338823500722a443788a9880733c64143854f041206fc2d4818d01b23e6c34380a10c62094416b81e905d600e201ec54f0412090c17f85c310fa018c3a9875511e60a240df85a90b360c747dc863100be0364348868f025207a433086d71f36094434380a1007303bc061842b071217d201bcf11006b007c00c85f3155624a452f833502063b447dc8b53167e2cb434984530bf23a8a00fcf11003e0bec17485f3003221f47d88f9f05120cec1048f09031a1a3c16a8b3e803f16b43378f490be6006443e88ad067613a403082890412155404e88b511a6044c2d580350302155c278816d037a0dd41e44019803e052c01085cd05f216c400c40218ba600e200fc5f30bde028c02988db0be6174c7e381031f9e007c5228065007a294c0108a4c803f3f1c2d88067003e00dc04f4053925e014c47940a3814602f42e785f30bde174c05d8103007102ee17c85b1003224ba051c5d3014602ec7e78038814717cc2e9846700723c44051831d0aaa0a1c2cd805711a502e6003887c810704842d8808280d7169c035405580aa02e2066c36d00fd032e001803880ab015468982451a3502ce00180b28193073c76d8662818b36ec71e82cf1cd901d618a807481832d0c5a085ef167100b602e80c7094a00b205fc0bf1642119458d40bf88da119c59940bd8be622fa05dc5f31159016602c800310d9016605d805910dd02ee003886a80430ddc2d38020817338bc72682471a51018614482090a9e06fc343830b0cfe1b6c0af9124804f009c030409783de025a03cc5d100f102de05b83548043119c01040878b9a021a05bc0a506ad016e02d88b88097126c0254031806221f2059c27d016502961a880a500ff000c03f40b59dc605cc7e640a58b5a0292059c92f0be624c2052c0a50b8102c6001892c80db0124001868d007100b60168e2d005a368c1678e5e803b0074089848506ee01b2056c68d011502ae00188ae814722d400180a3116d02a600188b6814717cc4594079882a0a6403c409193ba2784001809080c315641bc401f8b6a444200ac0450b62174400a801f0332020a00fc01f0dc5005617c85b10b82) (ReplayFast.packedGroup 1 0x1fc00082ff001500060008003000a02e400a8007007900162d685e50aba0db424783d71e220b2400240038092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21747 : (runProg 6 (evenMask 217) (s21747,get4 s21747 0) p21747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h64 h78 h95 h96 h106 h108 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u106 Z2271 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2280 106) 108) 124)
  have u100 := (R u124 (R u108 (R u106 Z2282 106) 108) 124)
  have u76 := (R u124 (R u108 (R u106 Z2284 106) 108) 124)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21747 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),(R Z5277 u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2052,Z6270,Z2052,Z2052⟩,⟨Z3352,Z7508,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4812 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1231 u120 120),Z5456,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2417,(R Z6570 u95 95),Z2417,Z2417⟩,⟨Z3581,(R Z7785 u95 95),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z431 65),Z4961,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1450,Z5686,Z1450,Z1450⟩,⟨(R u53 Z2735 53),Z6934,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3874⟩,⟨⟨Z749,(R Z5134 u120 120),Z749,Z749⟩,⟨(R (R Z1816 u100 100) u107 107),Z5978,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2929 57),(R Z7218 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4225 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4745 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5312,Z1088,Z1088⟩,⟨(R u106 Z2167 106),Z6340,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3412,Z7574,Z3412,Z3412⟩⟩,⟨⟨Z303,(R (R Z4848 u14 14) u78 78),Z303,Z303⟩,⟨Z1300,(R (R Z5490 u112 112) u120 120),Z1300,Z1300⟩,⟨(R u64 Z2464 64),Z6642,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3677⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5038 u112 112) u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1518,(R Z5728 u120 120),Z1518,Z1518⟩,⟨Z2753,Z6995,Z2753,Z2753⟩,(R (R Z3987 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z5172 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),Z6054,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z3010 57),(R Z7259 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4341 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4769 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,(R Z5366 u112 112),Z1128,Z1128⟩,⟨Z2325,(R Z6414 u95 95),Z2325,Z2325⟩,⟨Z3470,Z7637,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4881 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1337 u122 122),Z5531,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2585,Z6760,Z2585,Z2585⟩,Z3749⟩,⟨⟨(R Z646 u78 78),Z5068,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1570,(R (R Z5812 u107 107) u120 120),Z1570,Z1570⟩,⟨Z2806,Z7087,Z2806,Z2806⟩,(R (R (R Z4035 u14 14) u78 78) u120 120)⟩,⟨⟨Z938,(R Z5199 u107 107),Z938,Z938⟩,⟨Z1972,Z6126,Z1972,Z1972⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z7304,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩,(R Z4499 u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4790 u14 14) u78 78) u107 107),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1178,Z5411,Z1178,Z1178⟩,⟨(R (R Z2398 u78 78) u112 112),Z6484,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3540,(R Z7702 u95 95),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z377 68),Z4909,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1390 u95 95),(R Z5571 u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2659,Z6871,Z2659,Z2659⟩,Z3803⟩,⟨⟨Z717,Z5097,Z717,Z717⟩,⟨(R u65 Z1692 65),(R (R Z5848 u112 112) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2848 117),Z7159,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4133⟩,⟨⟨(R u4 Z980 4),(R Z5231 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2012,Z6190,Z2012,Z2012⟩,⟨(R u64 Z3221 64),Z7395,(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R Z4652 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4718 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R Z5285 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6286,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3359,(R Z7522 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4818 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1248 57),Z5463,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2421,(R Z6580 u95 95),Z2421,Z2421⟩,⟨Z3586,Z7821,Z3586,Z3586⟩⟩,⟨⟨(R Z464 u42 42),Z4978,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1472,(R Z5692 u112 112),Z1472,Z1472⟩,⟨(R u117 Z2739 117),Z6953,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3880⟩,⟨⟨(R Z757 u95 95),Z5143,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u4 Z1828 4),Z5998,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2938 121),Z7227,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4751 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R Z5320 u112 112),Z1101,Z1101⟩,⟨(R (R u106 Z2187 106) u122 122),Z6358,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3418,Z7585,Z3418,Z3418⟩⟩,⟨⟨Z310,(R (R Z4853 u14 14) u78 78),Z310,Z310⟩,⟨Z1310,Z5498,Z1310,Z1310⟩,⟨(R u64 Z2474 64),Z6662,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3686⟩,⟨⟨(R u4 Z554 4),(R Z5047 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1531,(R Z5736 u112 112),Z1531,Z1531⟩,⟨(R u53 Z2757 53),(R Z7006 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4008 u14 14) u78 78)⟩,⟨⟨Z882,Z5178,Z882,Z882⟩,⟨Z1939,Z6077,Z1939,Z1939⟩,⟨(R u57 Z3014 57),Z7265,(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4362⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4775 u14 14) u78 78) u107 107),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R Z5382 u107 107),Z1137,Z1137⟩,⟨Z2344,Z6434,Z2344,Z2344⟩,⟨Z3489,(R Z7654 u95 95),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1341,(R Z5538 u120 120),Z1341,Z1341⟩,⟨(R Z2607 u122 122),Z6800,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3775⟩,⟨⟨(R Z650 u78 78),Z5076,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1574 u32 32),(R (R Z5819 u112 112) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u53 Z2810 53),Z7101,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4044 u14 14) u78 78)⟩,⟨⟨Z952,Z5208,Z952,Z952⟩,⟨Z1976,Z6140,Z1976,Z1976⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7340,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4545⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4794 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,Z5419,Z1182,Z1182⟩,⟨Z2404,Z6502,Z2404,Z2404⟩,⟨Z3547,Z7715,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z389 1),Z4921,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z5583 u120 120),Z1394,Z1394⟩,⟨Z2666,Z6898,Z2666,Z2666⟩,Z3827⟩,⟨⟨Z728,Z5104,Z728,Z728⟩,⟨Z1712,(R Z5859 u120 120),Z1712,Z1712⟩,⟨(R u64 Z2877 64),Z7173,(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R Z4163 u112 112)⟩,⟨⟨(R u4 Z987 4),(R Z5249 u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2023,Z6206,Z2023,Z2023⟩,⟨(R (R Z3261 u95 95) u128 128),Z7428,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩,(R (R Z4658 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4730,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z5294 u112 112) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6306,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3376,Z7549,Z3376,Z3376⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4822 u14 14) u78 78) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1271 121),(R (R Z5477 u107 107) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2447,(R Z6594 u95 95),Z2447,Z2447⟩,Z3594⟩,⟨⟨Z493,(R Z5005 u112 112),Z493,Z493⟩,⟨(R Z1496 u95 95),Z5701,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u117 Z2743 117),Z6967,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3884⟩,⟨⟨(R Z780 u14 14),(R Z5159 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1871,Z6018,Z1871,Z1871⟩,⟨(R u121 Z2942 121),Z7234,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4250⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4756 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1119,Z5329,Z1119,Z1119⟩,⟨(R Z2212 u44 44),Z6374,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3425,Z7606,Z3425,Z3425⟩⟩,⟨⟨Z327,(R (R Z4858 u14 14) u78 78),Z327,Z327⟩,⟨Z1319,(R Z5505 u120 120),Z1319,Z1319⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6692,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3719⟩,⟨⟨Z599,Z5056,Z599,Z599⟩,⟨(R u96 Z1541 96),(R (R Z5789 u107 107) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u53 Z2762 53),Z7025,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R (R Z4021 u14 14) u78 78) u112 112)⟩,⟨⟨Z908,(R Z5183 u120 120),Z908,Z908⟩,⟨Z1949,Z6092,Z1949,Z1949⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7272,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩,(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4779 u14 14) u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1155,(R Z5390 u112 112),Z1155,Z1155⟩,⟨Z2350,Z6454,Z2350,Z2350⟩,⟨Z3500,Z7663,Z3500,Z3500⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4893 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1358,(R (R Z5555 u107 107) u120 120),Z1358,Z1358⟩,⟨Z2613,Z6823,Z2613,Z2613⟩,Z3782⟩,⟨⟨Z708,Z5087,Z708,Z708⟩,⟨(R u96 Z1649 96),Z5827,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2820 53),Z7122,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4096 u112 112)⟩,⟨⟨Z966,Z5216,Z966,Z966⟩,⟨Z1995,Z6158,Z1995,Z1995⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7356,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4801 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1205,(R Z5427 u120 120),Z1205,Z1205⟩,⟨Z2408,Z6518,Z2408,Z2408⟩,⟨Z3566,(R Z7738 u95 95),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z415 65),Z4937,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5659 u120 120),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u124 Z2701 124),(R Z6908 u95 95),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3837⟩,⟨⟨Z733,Z5109,Z733,Z733⟩,⟨(R u106 Z1755 106),Z5868,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 Z2914 57),Z7191,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4174 u120 120)⟩,⟨⟨(R u68 Z1002 68),(R Z5254 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2027,Z6222,Z2027,Z2027⟩,⟨(R u64 Z3272 64),(R Z7455 u95 95),(R u64 Z3272 64),(R u64 Z3272 64)⟩,(R Z4669 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4736 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),(R Z5303 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2128 121),Z6326,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,Z7568,Z3385,Z3385⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4841 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5484 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6620,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3613⟩,⟨⟨Z517,(R Z5028 u107 107),Z517,Z517⟩,⟨Z1500,(R (R Z5718 u107 107) u112 112),Z1500,Z1500⟩,⟨(R u117 Z2748 117),Z6978,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R u96 Z792 96),Z5166,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u117 Z1905 117),Z6038,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2951 57),Z7244,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4296⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4763 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,(R Z5356 u112 112),Z1124,Z1124⟩,⟨Z2299,Z6394,Z2299,Z2299⟩,⟨Z3462,Z7620,Z3462,Z3462⟩⟩,⟨⟨Z332,(R (R (R Z4875 u14 14) u78 78) u107 107),Z332,Z332⟩,⟨Z1326,Z5524,Z1326,Z1326⟩,⟨Z2560,Z6721,Z2560,Z2560⟩,Z3737⟩,⟨⟨Z638,Z5062,Z638,Z638⟩,⟨Z1566,(R (R (R Z5798 u107 107) u112 112) u120 120),Z1566,Z1566⟩,⟨(R u117 Z2786 117),Z7050,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R Z4029 u14 14) u78 78)⟩,⟨⟨Z915,Z5192,Z915,Z915⟩,⟨Z1963,Z6110,Z1963,Z1963⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7281,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩,Z4417⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4784 u14 14) u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1167,(R (R Z5399 u112 112) u120 120),Z1167,Z1167⟩,⟨(R (R Z2370 u14 14) u42 42),Z6470,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3530,Z7683,Z3530,Z3530⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1375,Z5564,Z1375,Z1375⟩,⟨Z2639,Z6845,Z2639,Z2639⟩,Z3791⟩,⟨⟨Z712,(R Z5093 u107 107),Z712,Z712⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5839 u112 112) u120 120),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u117 Z2844 117),Z7146,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4116⟩,⟨⟨Z970,Z5223,Z970,Z970⟩,⟨Z2003,Z6174,Z2003,Z2003⟩,⟨(R (R Z3205 u122 122) u128 128),Z7374,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩,(R Z4613 u107 107)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z4806 u14 14) u78 78) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),Z5448,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2412,Z6538,Z2412,Z2412⟩,⟨Z3575,(R Z7776 u95 95),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z424 65),Z4954,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 (R u96 Z1427 96) 124),(R Z5678 u107 107),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R u53 Z2723 53),Z6917,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3861⟩,⟨⟨Z740,(R Z5129 u107 107),Z740,Z740⟩,⟨Z1803,Z5962,Z1803,Z1803⟩,⟨(R u57 Z2921 57),Z7205,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4187⟩,⟨⟨(R u68 Z1010 68),(R Z5261 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2032,Z6242,Z2032,Z2032⟩,⟨Z3337,Z7491,Z3337,Z3337⟩,Z4690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4713 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R (R Z5278 u107 107) u112 112),Z1023,Z1023⟩,⟨Z2053,Z6272,Z2053,Z2053⟩,⟨Z3353,Z7509,Z3353,Z3353⟩⟩,⟨⟨Z225,(R (R Z4814 u14 14) u78 78),Z225,Z225⟩,⟨Z1235,(R Z5457 u112 112),Z1235,Z1235⟩,⟨Z2418,(R Z6577 u95 95),Z2418,Z2418⟩,⟨Z3582,Z7805,Z3582,Z3582⟩⟩,⟨⟨Z436,Z4965,Z436,Z436⟩,⟨Z1469,(R Z5687 u112 112),Z1469,Z1469⟩,⟨(R u53 Z2736 53),(R Z6937 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3875⟩,⟨⟨(R Z752 u95 95),Z5137,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R Z1817 u107 107),Z5982,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2935 121),Z7221,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z5313,Z1090,Z1090⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6342,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3413,Z7575,Z3413,Z3413⟩⟩,⟨⟨Z304,(R (R (R Z4850 u14 14) u78 78) u107 107),Z304,Z304⟩,⟨Z1302,(R Z5492 u112 112),Z1302,Z1302⟩,⟨(R u64 Z2468 64),Z6644,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3682⟩,⟨⟨(R Z545 u107 107),(R Z5040 u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1527 96),Z5730,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u53 Z2754 53),(R Z7002 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z3992 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z5173 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R u57 Z3011 57),(R Z7261 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4353 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4770 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,Z5368,Z1129,Z1129⟩,⟨Z2334,Z6418,Z2334,Z2334⟩,⟨Z3471,Z7639,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4882 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1338 u122 122),Z5534,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2598,Z6761,Z2598,Z2598⟩,Z3756⟩,⟨⟨(R Z647 u78 78),(R Z5069 u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1571,(R (R Z5813 u107 107) u120 120),Z1571,Z1571⟩,⟨(R u53 Z2807 53),Z7091,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R (R Z4036 u14 14) u78 78) u120 120)⟩,⟨⟨Z940,(R Z5201 u112 112),Z940,Z940⟩,⟨Z1973,Z6130,Z1973,Z1973⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7317,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4506⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4791 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1179 u95 95),(R Z5413 u120 120),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨Z3543,Z7706,Z3543,Z3543⟩⟩,⟨⟨(R u68 Z378 68),Z4915,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1391,(R Z5573 u120 120),Z1391,Z1391⟩,⟨Z2660,Z6872,Z2660,Z2660⟩,Z3806⟩,⟨⟨Z719,(R Z5098 u120 120),Z719,Z719⟩,⟨(R u65 Z1698 65),(R (R Z5849 u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2864 64),Z7160,(R u64 Z2864 64),(R u64 Z2864 64)⟩,Z4143⟩,⟨⟨(R u4 Z982 4),Z5233,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2016,Z6194,Z2016,Z2016⟩,⟨Z3237,Z7408,Z3237,Z3237⟩,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4719 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),Z5287,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6294,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3372,Z7528,Z3372,Z3372⟩⟩,⟨⟨Z251,(R (R (R Z4819 u14 14) u78 78) u112 112),Z251,Z251⟩,⟨(R u121 Z1265 121),(R Z5473 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2441,(R Z6589 u95 95),Z2441,Z2441⟩,⟨Z3589,Z7837,Z3589,Z3589⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4991,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1473,Z5693,Z1473,Z1473⟩,⟨(R u117 Z2740 117),Z6956,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3881⟩,⟨⟨Z758,(R Z5144 u120 120),Z758,Z758⟩,⟨(R u4 Z1831 4),Z6002,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2939 121),Z7228,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4239 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4752 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,(R Z5323 u120 120),Z1113,Z1113⟩,⟨Z2204,Z6362,Z2204,Z2204⟩,⟨Z3420,(R Z7599 u95 95),Z3420,Z3420⟩⟩,⟨⟨Z315,(R (R Z4854 u14 14) u78 78),Z315,Z315⟩,⟨Z1313,(R Z5499 u120 120),Z1313,Z1313⟩,⟨(R Z2476 u44 44),Z6664,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3690⟩,⟨⟨(R u4 Z557 4),Z5050,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,(R Z5737 u112 112),Z1533,Z1533⟩,⟨(R u53 Z2758 53),Z7010,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R (R Z4016 u14 14) u78 78) u107 107)⟩,⟨⟨Z885,(R Z5179 u120 120),Z885,Z885⟩,⟨Z1942,Z6078,Z1942,Z1942⟩,⟨(R u57 Z3015 57),Z7266,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4366⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4776 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R (R Z5383 u107 107) u112 112),Z1146,Z1146⟩,⟨Z2346,Z6438,Z2346,Z2346⟩,⟨Z3493,(R Z7656 u95 95),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4887 u14 14) u78 78) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1346,Z5540,Z1346,Z1346⟩,⟨(R Z2608 u122 122),Z6803,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3776⟩,⟨⟨Z705,Z5080,Z705,Z705⟩,⟨(R u96 Z1643 96),(R Z5821 u112 112),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2817 53),Z7112,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4046 u14 14) u78 78)⟩,⟨⟨Z958,Z5210,Z958,Z958⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7341,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,Z4546⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R Z4795 u14 14) u78 78) u120 120),(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨Z1186,Z5423,Z1186,Z1186⟩,⟨Z2405,Z6506,Z2405,Z2405⟩,⟨Z3548,Z7720,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z392 1),Z4923,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1397,Z5586,Z1397,Z1397⟩,⟨Z2667,Z6901,Z2667,Z2667⟩,Z3829⟩,⟨⟨Z729,(R Z5106 u107 107),Z729,Z729⟩,⟨Z1724,Z5862,Z1724,Z1724⟩,⟨Z2878,(R Z7179 u95 95),Z2878,Z2878⟩,Z4165⟩,⟨⟨(R u4 Z989 4),(R Z5251 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2024,Z6210,Z2024,Z2024⟩,⟨(R Z3263 u95 95),Z7432,(R Z3263 u95 95),(R Z3263 u95 95)⟩,(R (R Z4660 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4733 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R Z5297 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6314 u95 95),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3378,Z7554,Z3378,Z3378⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4824 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1274 121),(R Z5480 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6602,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3595⟩,⟨⟨Z512,(R Z5021 u107 107),Z512,Z512⟩,⟨(R Z1497 u95 95),(R Z5703 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u117 Z2744 117),Z6968,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3885⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z5161 u107 107) u120 120),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u53 Z1874 53),Z6022,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2943 121),Z7235,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4252⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4757 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1121,(R Z5336 u120 120),Z1121,Z1121⟩,⟨(R Z2214 u44 44),Z6378,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3427,Z7612,Z3427,Z3427⟩⟩,⟨⟨Z328,(R (R (R (R Z4869 u14 14) u78 78) u107 107) u112 112),Z328,Z328⟩,⟨Z1320,Z5508,Z1320,Z1320⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6694,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3721⟩,⟨⟨Z615,Z5058,Z615,Z615⟩,⟨(R Z1551 u78 78),(R (R Z5792 u107 107) u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u53 Z2763 53),Z7031,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R (R Z4022 u14 14) u78 78) u112 112)⟩,⟨⟨Z911,Z5186,Z911,Z911⟩,⟨Z1954,Z6094,Z1954,Z1954⟩,⟨(R u121 Z3036 121),Z7275,(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4405 u120 120)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1158,(R Z5393 u120 120),Z1158,Z1158⟩,⟨Z2351,Z6462,Z2351,Z2351⟩,⟨Z3501,Z7665,Z3501,Z3501⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1363,(R Z5557 u107 107),Z1363,Z1363⟩,⟨Z2623,Z6825,Z2623,Z2623⟩,Z3786⟩,⟨⟨Z709,Z5088,Z709,Z709⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5828 u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u53 Z2821 53),Z7125,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4105 u120 120)⟩,⟨⟨Z967,(R Z5218 u120 120),Z967,Z967⟩,⟨Z1998,Z6160,Z1998,Z1998⟩,⟨Z3158,(R Z7362 u95 95),Z3158,Z3158⟩,(R (R Z4606 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4802 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1207 u32 32),Z5429,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2409,Z6522,Z2409,Z2409⟩,⟨Z3568,Z7756,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z418 65),(R Z4948 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5662,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u124 Z2707 124),Z6910,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3839⟩,⟨⟨Z735,(R Z5111 u120 120),Z735,Z735⟩,⟨(R Z1761 u100 100),(R Z5871 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2917 57),(R Z7193 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4175 u120 120)⟩,⟨⟨(R u68 Z1004 68),Z5257,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2028,Z6224,Z2028,Z2028⟩,⟨(R u64 Z3278 64),(R Z7458 u95 95),(R u64 Z3278 64),(R u64 Z3278 64)⟩,(R Z4670 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4737 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,Z5306,Z1076,Z1076⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6328,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3386,(R Z7569 u95 95),Z3386,Z3386⟩⟩,⟨⟨Z281,(R (R (R Z4842 u14 14) u78 78) u112 112),Z281,Z281⟩,⟨Z1282,Z5487,Z1282,Z1282⟩,⟨(R u64 Z2457 64),Z6622,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3620⟩,⟨⟨(R Z540 u76 76),(R Z5029 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1505,(R (R Z5721 u107 107) u120 120),Z1505,Z1505⟩,⟨(R u117 Z2749 117),Z6979,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z3977 u14 14) u78 78)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z5167,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R u117 Z1909 117),Z6042,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2953 57),Z7245,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4298 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4764 u14 14) u78 78) u120 120),Z88,Z88⟩,⟨Z1125,Z5358,Z1125,Z1125⟩,⟨Z2316,Z6402,Z2316,Z2316⟩,⟨Z3463,Z7621,Z3463,Z3463⟩⟩,⟨⟨Z333,(R (R (R Z4876 u14 14) u78 78) u112 112),Z333,Z333⟩,⟨Z1328,(R Z5525 u112 112),Z1328,Z1328⟩,⟨Z2576,Z6725,Z2576,Z2576⟩,Z3738⟩,⟨⟨Z639,(R Z5064 u107 107),Z639,Z639⟩,⟨Z1567,(R (R Z5800 u107 107) u112 112),Z1567,Z1567⟩,⟨(R u117 Z2787 117),Z7062,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R Z4032 u14 14) u78 78)⟩,⟨⟨Z916,Z5193,Z916,Z916⟩,⟨Z1965,Z6114,Z1965,Z1965⟩,⟨(R u124 Z3087 124),Z7287,(R u124 Z3087 124),(R u124 Z3087 124)⟩,Z4418⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4785 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1174,(R Z5402 u112 112),Z1174,Z1174⟩,⟨(R u106 Z2379 106),Z6471,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3531,Z7685,Z3531,Z3531⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1381,Z5565,Z1381,Z1381⟩,⟨Z2646,(R Z6850 u95 95),Z2646,Z2646⟩,Z3792⟩,⟨⟨Z713,Z5094,Z713,Z713⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5842 u112 112),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u117 Z2845 117),Z7149,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4122⟩,⟨⟨(R u4 Z973 4),Z5227,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2005,Z6178,Z2005,Z2005⟩,⟨(R (R Z3206 u122 122) u128 128),Z7384,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4808 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1216 96),Z5449,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2413,Z6546,Z2413,Z2413⟩,⟨Z3577,(R Z7780 u95 95),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z427 65),Z4955,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R Z5679 u107 107),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u53 Z2725 53),(R Z6923 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3866⟩,⟨⟨Z742,Z5130,Z742,Z742⟩,⟨(R (R Z1813 u100 100) u107 107),Z5966,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2922 57),Z7209,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4188⟩,⟨⟨(R u68 Z1012 68),Z5263,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2033,Z6250,Z2033,Z2033⟩,⟨Z3339,Z7495,Z3339,Z3339⟩,Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4714 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),(R (R Z5281 u107 107) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2056,Z6278,Z2056,Z2056⟩,⟨Z3355,Z7516,Z3355,Z3355⟩⟩,⟨⟨Z228,(R (R Z4815 u14 14) u78 78),Z228,Z228⟩,⟨(R u57 Z1239 57),(R Z5460 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2419,(R Z6578 u95 95),Z2419,Z2419⟩,⟨Z3583,Z7806,Z3583,Z3583⟩⟩,⟨⟨Z440,(R Z4972 u112 112),Z440,Z440⟩,⟨Z1470,(R Z5688 u112 112),Z1470,Z1470⟩,⟨(R u117 Z2737 117),Z6940,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3876⟩,⟨⟨(R Z754 u95 95),(R Z5141 u112 112),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u4 Z1822 4),Z5986,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2936 121),Z7223,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4749 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z5315,Z1093,Z1093⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6350,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3415,Z7582,Z3415,Z3415⟩⟩,⟨⟨Z306,(R (R Z4851 u14 14) u78 78),Z306,Z306⟩,⟨Z1305,(R Z5493 u112 112),Z1305,Z1305⟩,⟨Z2469,Z6646,Z2469,Z2469⟩,Z3683⟩,⟨⟨(R u4 Z548 4),(R Z5041 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1528 96),Z5731,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u53 Z2755 53),(R Z7003 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R Z3993 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5174 u112 112) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1935,Z6070,Z1935,Z1935⟩,⟨(R u57 Z3012 57),(R Z7262 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4355 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4772 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R Z5369 u120 120),Z1134,Z1134⟩,⟨Z2336,Z6422,Z2336,Z2336⟩,⟨Z3472,Z7640,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1339 u122 122),(R Z5535 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2599,(R Z6770 u95 95),Z2599,Z2599⟩,Z3761⟩,⟨⟨(R Z648 u78 78),Z5072,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1572,(R Z5817 u112 112),Z1572,Z1572⟩,⟨(R u53 Z2808 53),Z7092,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4041 u14 14) u78 78)⟩,⟨⟨Z941,(R Z5204 u120 120),Z941,Z941⟩,⟨Z1974,(R Z6134 u95 95),Z1974,Z1974⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7337,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1180 u95 95),(R Z5414 u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2402,Z6494,Z2402,Z2402⟩,⟨Z3545,Z7709,Z3545,Z3545⟩⟩,⟨⟨(R u68 Z379 68),(R Z4917 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1392 u95 95),Z5576,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2661,Z6878,Z2661,Z2661⟩,Z3808⟩,⟨⟨Z722,Z5101,Z722,Z722⟩,⟨(R u65 Z1700 65),Z5856,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2866,Z7161,Z2866,Z2866⟩,(R Z4161 u112 112)⟩,⟨⟨(R u4 Z984 4),Z5234,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2021,(R Z6198 u95 95),Z2021,Z2021⟩,⟨(R (R Z3259 u95 95) u128 128),Z7412,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩,(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4720 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R Z5288 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6298,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3373,(R Z7533 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4820 u14 14) u78 78),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z5474 u107 107) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2442,(R Z6590 u95 95),Z2442,Z2442⟩,⟨Z3591,Z7838,Z3591,Z3591⟩⟩,⟨⟨(R u106 Z476 106),(R Z4995 u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1479,(R Z5694 u120 120),Z1479,Z1479⟩,⟨(R u117 Z2741 117),Z6959,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3882⟩,⟨⟨Z765,Z5147,Z765,Z765⟩,⟨(R u4 Z1834 4),Z6006,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2940 121),(R Z7229 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4245⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4753 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,Z5326,Z1114,Z1114⟩,⟨Z2207,(R Z6366 u95 95),Z2207,Z2207⟩,⟨Z3422,(R Z7601 u95 95),Z3422,Z3422⟩⟩,⟨⟨Z316,(R (R (R Z4855 u14 14) u78 78) u120 120),Z316,Z316⟩,⟨Z1316,Z5502,Z1316,Z1316⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6666,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3691⟩,⟨⟨(R u4 Z560 4),(R Z5052 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1537 96),(R Z5743 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u53 Z2759 53),Z7020,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4017 u14 14) u78 78)⟩,⟨⟨Z888,Z5181,Z888,Z888⟩,⟨Z1943,Z6079,Z1943,Z1943⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7268,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩,Z4368⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1151,(R (R Z5386 u107 107) u120 120),Z1151,Z1151⟩,⟨Z2347,Z6442,Z2347,Z2347⟩,⟨Z3495,(R Z7657 u95 95),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1347,(R Z5551 u107 107),Z1347,Z1347⟩,⟨(R Z2610 u122 122),Z6808,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3778⟩,⟨⟨Z706,(R Z5081 u112 112),Z706,Z706⟩,⟨(R u96 Z1644 96),(R Z5822 u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2818 53),Z7115,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4048 u14 14) u78 78)⟩,⟨⟨Z961,Z5214,Z961,Z961⟩,⟨Z1984,Z6146,Z1984,Z1984⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7347,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4797 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1195,(R Z5424 u112 112),Z1195,Z1195⟩,⟨Z2406,Z6510,Z2406,Z2406⟩,⟨Z3550,Z7727,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z398 1),(R Z4933 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1415 u32 32),(R Z5656 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2691 u60 60),Z6902,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3830⟩,⟨⟨Z730,Z5107,Z730,Z730⟩,⟨(R Z1734 u42 42),(R Z5864 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u64 Z2879 64),Z7185,(R u64 Z2879 64),(R u64 Z2879 64)⟩,Z4167⟩,⟨⟨(R u4 Z990 4),Z5252,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2025,Z6212,Z2025,Z2025⟩,⟨(R u64 Z3266 64),(R Z7435 u95 95),(R u64 Z3266 64),(R u64 Z3266 64)⟩,(R Z4665 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4734 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),(R Z5299 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6318,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3382,Z7561,Z3382,Z3382⟩⟩,⟨⟨Z277,(R (R Z4825 u14 14) u78 78),Z277,Z277⟩,⟨(R u121 Z1276 121),(R Z5481 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6606,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3596⟩,⟨⟨Z514,(R (R Z5022 u107 107) u112 112),Z514,Z514⟩,⟨Z1498,(R Z5704 u120 120),Z1498,Z1498⟩,⟨(R u117 Z2745 117),Z6972,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3886⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5164 u107 107),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u53 Z1879 53),Z6030,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2944 121),Z7236,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4272⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4759 u14 14) u78 78) u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1122,Z5339,Z1122,Z1122⟩,⟨Z2215,Z6386,Z2215,Z2215⟩,⟨Z3428,Z7616,Z3428,Z3428⟩⟩,⟨⟨Z329,(R (R (R (R Z4872 u14 14) u78 78) u107 107) u120 120),Z329,Z329⟩,⟨Z1322,Z5521,Z1322,Z1322⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6702,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3722⟩,⟨⟨(R Z621 u14 14),Z5059,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1564,(R Z5795 u107 107),Z1564,Z1564⟩,⟨(R u117 Z2784 117),Z7041,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R (R Z4024 u14 14) u78 78) u112 112)⟩,⟨⟨Z913,(R Z5188 u120 120),Z913,Z913⟩,⟨Z1961,Z6102,Z1961,Z1961⟩,⟨(R u121 Z3038 121),Z7279,(R u121 Z3038 121),(R u121 Z3038 121)⟩,(R Z4407 u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4782 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,Z5396,Z1161,Z1161⟩,⟨Z2356,Z6466,Z2356,Z2356⟩,⟨Z3505,Z7674,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4896 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1364,(R Z5558 u107 107),Z1364,Z1364⟩,⟨Z2634,Z6827,Z2634,Z2634⟩,Z3787⟩,⟨⟨Z710,Z5090,Z710,Z710⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5831,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u53 Z2822 53),(R Z7139 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4107 u120 120)⟩,⟨⟨Z968,Z5220,Z968,Z968⟩,⟨Z2001,Z6162,Z2001,Z2001⟩,⟨Z3183,(R Z7364 u95 95),Z3183,Z3183⟩,(R (R Z4607 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4804 u14 14) u78 78) u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1208 u32 32),Z5430,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2410,Z6524,Z2410,Z2410⟩,⟨Z3569,(R Z7770 u95 95),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z421 65),Z4951,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1421 96),(R (R Z5673 u107 107) u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2715 u100 100) u120 120),Z6911,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z3840⟩,⟨⟨Z736,Z5114,Z736,Z736⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u57 Z2918 57),Z7196,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4181⟩,⟨⟨(R u68 Z1006 68),(R Z5259 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2029,Z6226,Z2029,Z2029⟩,⟨Z3325,Z7477,Z3325,Z3325⟩,(R Z4679 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4739 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z5308 u120 120),Z1079,Z1079⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6334,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3388,Z7571,Z3388,Z3388⟩⟩,⟨⟨Z301,(R (R (R Z4845 u14 14) u78 78) u120 120),Z301,Z301⟩,⟨Z1288,(R Z5488 u112 112),Z1288,Z1288⟩,⟨Z2458,Z6630,Z2458,Z2458⟩,Z3641⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5032 u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1507,(R Z5724 u107 107),Z1507,Z1507⟩,⟨(R u117 Z2751 117),Z6986,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R Z3984 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z5168 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1911 117),Z6046,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2955 57),Z7251,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4767 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,(R Z5359 u120 120),Z1126,Z1126⟩,⟨Z2318,Z6406,Z2318,Z2318⟩,⟨Z3467,Z7627,Z3467,Z3467⟩⟩,⟨⟨Z334,(R (R Z4878 u14 14) u78 78),Z334,Z334⟩,⟨Z1331,Z5526,Z1331,Z1331⟩,⟨Z2581,Z6745,Z2581,Z2581⟩,Z3739⟩,⟨⟨Z641,(R Z5066 u112 112),Z641,Z641⟩,⟨Z1568,(R (R Z5801 u107 107) u112 112),Z1568,Z1568⟩,⟨(R u117 Z2788 117),Z7065,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R (R (R Z4033 u14 14) u78 78) u120 120)⟩,⟨⟨Z917,Z5194,Z917,Z917⟩,⟨Z1966,Z6118,Z1966,Z1966⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7290,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩,(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4787 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1176 u95 95),Z5407,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2380 106),Z6478,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3533,(R Z7699 u95 95),Z3533,Z3533⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4903 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1388 u95 95),(R Z5566 u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2649,(R Z6853 u95 95),Z2649,Z2649⟩,Z3795⟩,⟨⟨Z715,(R Z5095 u112 112),Z715,Z715⟩,⟨(R u1 Z1663 1),(R (R Z5843 u112 112) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2846 117),Z7152,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4125⟩,⟨⟨(R u4 Z976 4),(R Z5228 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2008,Z6182,Z2008,Z2008⟩,⟨(R (R Z3207 u122 122) u128 128),Z7386,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩,Z4642⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z4809 u14 14) u78 78) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1219 96),(R Z5450 u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2414,Z6548,Z2414,Z2414⟩,⟨Z3578,(R Z7783 u95 95),Z3578,Z3578⟩⟩,⟨⟨(R u65 Z428 65),(R Z4957 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5680 u112 112),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u53 Z2728 53),Z6926,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3868⟩,⟨⟨Z744,(R Z5131 u112 112),Z744,Z744⟩,⟨(R Z1814 u100 100),Z5970,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2926 57),Z7212,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4197⟩,⟨⟨(R u68 Z1013 68),(R Z5264 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2038,Z6262,Z2038,Z2038⟩,⟨Z3341,Z7498,Z3341,Z3341⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4717 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),(R Z5284 u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6284,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3357,Z7519,Z3357,Z3357⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4817 u14 14) u78 78) u107 107),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1242 57),Z5462,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2420,(R Z6579 u95 95),Z2420,Z2420⟩,⟨Z3585,Z7812,Z3585,Z3585⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4975 u120 120),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1471,(R (R Z5689 u112 112) u120 120),Z1471,Z1471⟩,⟨(R u117 Z2738 117),Z6949,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3877⟩,⟨⟨(R Z755 u95 95),Z5142,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u4 Z1825 4),(R Z5994 u95 95),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2937 121),Z7224,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4237 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4750 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,(R Z5318 u107 107),Z1098,Z1098⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6354,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3417,Z7584,Z3417,Z3417⟩⟩,⟨⟨Z307,(R (R (R Z4852 u14 14) u78 78) u112 112),Z307,Z307⟩,⟨Z1308,(R Z5495 u120 120),Z1308,Z1308⟩,⟨(R u64 Z2470 64),Z6658,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3684⟩,⟨⟨(R u4 Z551 4),Z5046,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1530 96),(R (R Z5734 u112 112) u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u53 Z2756 53),(R Z7005 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z4001 u14 14) u78 78)⟩,⟨⟨Z864,(R Z5177 u112 112),Z864,Z864⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨(R u57 Z3013 57),(R Z7263 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4361⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4773 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,Z5372,Z1135,Z1135⟩,⟨Z2342,Z6426,Z2342,Z2342⟩,⟨Z3475,Z7649,Z3475,Z3475⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1340 u122 122),Z5536,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2602,Z6773,Z2602,Z2602⟩,Z3763⟩,⟨⟨(R Z649 u78 78),Z5074,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1573,(R Z5818 u112 112),Z1573,Z1573⟩,⟨(R u53 Z2809 53),Z7095,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4042 u14 14) u78 78)⟩,⟨⟨Z942,Z5207,Z942,Z942⟩,⟨Z1975,Z6138,Z1975,Z1975⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7339,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4793 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1181 u95 95),Z5417,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2403,(R Z6498 u95 95),Z2403,Z2403⟩,⟨Z3546,Z7712,Z3546,Z3546⟩⟩,⟨⟨Z387,Z4920,Z387,Z387⟩,⟨(R Z1393 u95 95),(R Z5582 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2665,Z6895,Z2665,Z2665⟩,Z3823⟩,⟨⟨Z724,Z5103,Z724,Z724⟩,⟨Z1706,(R Z5858 u120 120),Z1706,Z1706⟩,⟨(R u64 Z2876 64),Z7167,(R u64 Z2876 64),(R u64 Z2876 64)⟩,(R Z4162 u112 112)⟩,⟨⟨(R u4 Z986 4),Z5247,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2022,Z6202,Z2022,Z2022⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7414 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩,(R (R Z4657 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R Z5293 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2095 57),Z6302,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R Z7536 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4821 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1270 121),(R Z5476 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2443,(R Z6592 u95 95),Z2443,Z2443⟩,⟨Z3593,Z7840,Z3593,Z3593⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5003 u107 107),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R Z1495 u95 95),Z5697,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u117 Z2742 117),Z6965,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3883⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5158 u107 107) u112 112),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u4 Z1837 4),Z6014,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2941 121),Z7232,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4246⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4754 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1116,Z5328,Z1116,Z1116⟩,⟨(R Z2210 u44 44),Z6370,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3424,(R Z7602 u95 95),Z3424,Z3424⟩⟩,⟨⟨Z317,(R (R Z4857 u14 14) u78 78),Z317,Z317⟩,⟨Z1317,(R Z5504 u120 120),Z1317,Z1317⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6690,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3696⟩,⟨⟨(R u4 Z563 4),(R Z5053 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1539 96),(R Z5748 u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u53 Z2760 53),Z7023,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4020 u14 14) u78 78)⟩,⟨⟨Z899,Z5182,Z899,Z899⟩,⟨Z1948,Z6086,Z1948,Z1948⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7269,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,Z4376⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4778 u14 14) u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1153,(R Z5389 u107 107),Z1153,Z1153⟩,⟨Z2348,Z6450,Z2348,Z2348⟩,⟨Z3498,Z7661,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R (R Z5552 u107 107) u112 112),Z1349,Z1349⟩,⟨(R Z2611 u122 122),Z6821,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3780⟩,⟨⟨Z707,(R Z5084 u120 120),Z707,Z707⟩,⟨(R u96 Z1646 96),(R Z5824 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2819 53),Z7116,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4094 u112 112)⟩,⟨⟨Z964,(R Z5215 u112 112),Z964,Z964⟩,⟨Z1986,Z6154,Z1986,Z1986⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7350,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,Z4552⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4798 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),Z5425,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2407,Z6512,Z2407,Z2407⟩,⟨Z3563,Z7730,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z402 1),Z4936,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1418 u60 60),Z5657,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2694 124),Z6905,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3835⟩,⟨⟨Z732,(R Z5108 u112 112),Z732,Z732⟩,⟨(R u106 Z1746 106),(R Z5865 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2882,Z7189,Z2882,Z2882⟩,(R Z4173 u120 120)⟩,⟨⟨(R u68 Z999 68),Z5253,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2026,Z6218,Z2026,Z2026⟩,⟨(R u64 Z3267 64),Z7441,(R u64 Z3267 64),(R u64 Z3267 64)⟩,(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4735 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z5302,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),Z6322,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,Z7567,Z3384,Z3384⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4838 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1279 121),Z5483,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2450 u107 107) u112 112),Z6618,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3611⟩,⟨⟨Z515,(R (R Z5025 u107 107) u120 120),Z515,Z515⟩,⟨(R Z1499 u95 95),(R Z5717 u107 107),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u117 Z2747 117),Z6976,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z3959 u120 120)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5165 u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u53 Z1885 53),Z6034,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7242,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1123,(R Z5354 u107 107),Z1123,Z1123⟩,⟨Z2295,Z6390,Z2295,Z2295⟩,⟨Z3441,Z7619,Z3441,Z3441⟩⟩,⟨⟨Z330,(R (R (R Z4874 u14 14) u78 78) u107 107),Z330,Z330⟩,⟨Z1325,(R Z5523 u107 107),Z1325,Z1325⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6717,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3735⟩,⟨⟨Z637,Z5061,Z637,Z637⟩,⟨Z1565,(R (R Z5796 u107 107) u112 112),Z1565,Z1565⟩,⟨(R u117 Z2785 117),Z7047,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4025 u14 14) u78 78)⟩,⟨⟨Z914,(R Z5189 u120 120),Z914,Z914⟩,⟨Z1962,Z6106,Z1962,Z1962⟩,⟨(R u121 Z3040 121),Z7280,(R u121 Z3040 121),(R u121 Z3040 121)⟩,Z4414⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4783 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1165,(R Z5398 u112 112),Z1165,Z1165⟩,⟨Z2362,Z6469,Z2362,Z2362⟩,⟨Z3527,Z7675,Z3527,Z3527⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4897 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1367,(R Z5559 u112 112),Z1367,Z1367⟩,⟨Z2635,Z6836,Z2635,Z2635⟩,Z3789⟩,⟨⟨Z711,Z5091,Z711,Z711⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5834 u120 120),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u117 Z2843 117),(R Z7142 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4114⟩,⟨⟨Z969,Z5221,Z969,Z969⟩,⟨Z2002,Z6170,Z2002,Z2002⟩,⟨Z3204,(R Z7367 u95 95),Z3204,Z3204⟩,(R (R Z4608 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4805 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1210 96),(R Z5447 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2411,Z6526,Z2411,Z2411⟩,⟨Z3574,(R Z7773 u95 95),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z422 65),Z4952,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1424 124),(R (R Z5676 u107 107) u120 120),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u53 Z2722 53),Z6914,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3854⟩,⟨⟨Z738,Z5127,Z738,Z738⟩,⟨Z1782,Z5958,Z1782,Z1782⟩,⟨(R u57 Z2920 57),Z7199,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4182⟩,⟨⟨(R u68 Z1008 68),Z5260,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨Z3331,Z7489,Z3331,Z3331⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,(R Z5309 u120 120),Z1087,Z1087⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6338,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3390,Z7572,Z3390,Z3390⟩⟩,⟨⟨Z302,(R (R Z4847 u14 14) u78 78),Z302,Z302⟩,⟨Z1299,(R Z5489 u112 112),Z1299,Z1299⟩,⟨(R u64 Z2462 64),Z6638,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3675⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5035,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1509,(R Z5725 u112 112),Z1509,Z1509⟩,⟨(R u117 Z2752 117),Z6989,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z3985 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z5171,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1914 117),Z6050,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2999,Z7254,Z2999,Z2999⟩,Z4310⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4768 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,Z5362,Z1127,Z1127⟩,⟨Z2319,Z6410,Z2319,Z2319⟩,⟨Z3469,(R Z7634 u95 95),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4879 u14 14) u78 78) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1336 u122 122),(R Z5528 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2582,Z6754,Z2582,Z2582⟩,Z3741⟩,⟨⟨Z645,Z5067,Z645,Z645⟩,⟨Z1569,(R (R Z5807 u107 107) u120 120),Z1569,Z1569⟩,⟨(R u117 Z2789 117),Z7079,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R (R Z4034 u14 14) u78 78) u120 120)⟩,⟨⟨Z935,Z5196,Z935,Z935⟩,⟨Z1971,Z6122,Z1971,Z1971⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7298 u95 95),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩,(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4788 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1177 u95 95),(R Z5408 u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2391 106),Z6482,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3539,(R Z7701 u95 95),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z373 68),Z4905,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1389 u95 95),(R (R Z5568 u112 112) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2658,Z6860,Z2658,Z2658⟩,Z3801⟩,⟨⟨Z716,Z5096,Z716,Z716⟩,⟨(R u65 Z1689 65),(R Z5846 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2847 117),Z7155,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4127⟩,⟨⟨(R u4 Z978 4),Z5229,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2010,Z6186,Z2010,Z2010⟩,⟨Z3211,Z7392,Z3211,Z3211⟩,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4811 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1222 96),Z5453,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2415,Z6562,Z2415,Z2415⟩,⟨Z3579,(R Z7784 u95 95),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z430 65),(R Z4959 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z5683 u120 120),Z1447,Z1447⟩,⟨(R u53 Z2731 53),Z6929,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3873⟩,⟨⟨Z746,Z5133,Z746,Z746⟩,⟨(R (R Z1815 u100 100) u107 107),Z5974,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2928 57),Z7215,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4206⟩,⟨⟨(R u68 Z1015 68),Z5267,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2044,Z6266,Z2044,Z2044⟩,⟨Z3351,Z7506,Z3351,Z3351⟩,Z4706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21747 ok21747)
