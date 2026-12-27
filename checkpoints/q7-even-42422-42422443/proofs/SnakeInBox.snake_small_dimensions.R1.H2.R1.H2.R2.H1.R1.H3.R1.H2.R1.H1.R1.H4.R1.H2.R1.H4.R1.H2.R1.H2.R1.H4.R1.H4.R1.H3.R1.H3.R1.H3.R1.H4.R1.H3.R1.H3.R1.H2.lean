import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s29261 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457381) (lf 90119) (lf 90119)) (node (lf 11879653541) (lf 16643981340) (lf 11879653541) (lf 11879653541)) (node (lf 13893214411) (lf 9372062984415078187066) (lf 13893214411) (lf 13893214411)) (node (lf 16175177933) (lf 8117306059743079727116) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812062219) (lf 131950455947292) (lf 1812062219) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 100067101294636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 9298276037806919712880) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 8191093041535610290198) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 95666437914670) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 119860592590926) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 1022439171270885398) (lf 122610245001371) (lf 122610245001371)) (node (lf 1139548161054572732) (lf 6936768495413189017636) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 51129505521685) (lf 1144026464464650316) (lf 51129505521685) (lf 51129505521685)) (node (lf 2089143) (lf 9298122879135705120814) (lf 2089143) (lf 2089143)) (node (lf 9076870068535266394310) (lf 1022435875017654328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457325))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 1080962874132037660) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 9372062994310682837068) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 8191345237617185357836) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017446539126980612) (lf 13691314252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 113261375242286) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1022438071088152588) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 6493974574551758274586) (lf 8121147495) (lf 8121147495))) (node (node (lf 819738705199775878) (lf 963869285229969460) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639145) (lf 136354072559706) (lf 12416639145) (lf 12416639145)) (node (lf 14832853197) (lf 1022407286104293408) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 8560181059691454447664) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 1144031962022789206) (lf 1319057) (lf 1319057)) (node (lf 13356277955) (lf 8855355988668131672116) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404841) (lf 1022439174357893188) (lf 132506789404841) (lf 132506789404841)) (lf 3424567))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 963883575726948380) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197967) (lf 9298140915524447191126) (lf 13893197967) (lf 13893197967)) (node (lf 132507192074417) (lf 5903651739295679725588) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113811198713999) (lf 17046741118) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550824083) (lf 136351522422836) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 1130512367651176462) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 7969840201240773361690) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 100064618643510) (lf 10268893333) (lf 10268893333)) (node (lf 11585104750433446215706) (lf 139654620758136) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 17114587343) (lf 1022424878559035428) (lf 17114587343) (lf 17114587343)) (node (lf 3293453) (lf 8191345279398627213400) (lf 3293453) (lf 3293453))) (node (node (lf 810740302977712260) (lf 139646903238756) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217785703672605851654) (lf 9371981916323250487348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 5682263784414951669772) (lf 909387) (lf 909387)) (lf 3293509))) (node (node (node (lf 1384583) (lf 98964972404764) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 126450683117596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679505) (lf 9298276025712291807322) (lf 1679505) (lf 1679505)) (node (lf 111830139851395718072385586) (lf 6936714443421567451156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187983) (lf 1080958477495304236) (lf 1187983) (lf 1187983)) (node (lf 101716973625493) (lf 12483067962) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043033) (lf 1022438071625023508) (lf 136903762043033) (lf 136903762043033)) (node (lf 9187586568371679461560) (lf 8117360113933724549152) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 119857170497674) (lf 1080966174076698682) (lf 119857170497674) (lf 119857170497674)) (node (lf 68723570810925) (lf 9150548925446248644652) (lf 68723570810925) (lf 68723570810925)) (node (lf 122060556402848) (lf 1022418282294476848) (lf 122060556402848) (lf 122060556402848)) (lf 3326231)) (node (node (lf 8486322024707295297670) (lf 1144050653250650119) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 9298194941127789690934) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 7969687071156861091852) (lf 1859755) (lf 1859755)) (lf 3227993)))) (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 1035922479140667420) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 8855401037858544992332) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 8117360102938608271372) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 139646903238684) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 117659287601196) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832836757) (lf 1022398488668962828) (lf 14832836757) (lf 14832836757)) (node (lf 8121131061) (lf 8191147084731138834454) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182728842672787832836) (lf 1080959577006932014) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16577388711) (lf 136353267253326) (lf 16577388711) (lf 16577388711)) (node (lf 9224362949183415074970) (lf 1022407285701640218) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529118) (lf 8191237164420267802660) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 33537050976269) (lf 1117005966212005966) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548465) (lf 1144009971320258606) (lf 1548465) (lf 1548465)) (node (lf 62129454243941) (lf 1044959920468590648) (lf 62129454243941) (lf 62129454243941)) (lf 3457327))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 927841584031383580) (lf 12550758563) (lf 12550758563)) (node (lf 14832738445) (lf 8855419053356566134862) (lf 14832738445) (lf 14832738445)) (node (lf 16175194287) (lf 6493974567954688507918) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552835723) (lf 14630838362) (lf 112711552835723) (lf 112711552835723)) (node (lf 8855234388183685070992) (lf 126455514972206) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641470487) (lf 1022399588314824718) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800663) (lf 8117288053041151606810) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870385950048390) (lf 1035926879268028468) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297241) (lf 16107044964) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353229) (lf 1022420480244023328) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 8560289146082511536176) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1080983766262743130) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 9298086853637220974644) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803241) (lf 1022439174492110918) (lf 136905372803241) (lf 136905372803241)) (lf 3277113))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 1117005965339246620) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972559) (lf 1144031961552814166) (lf 14966972559) (lf 14966972559)) (node (lf 16175177905) (lf 7969687075554907602964) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837190414786694) (lf 810742499986800684) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538930286613) (lf 112162400469046) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 1044959917650018318) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 8117459189826991996954) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 1116992772072472630) (lf 10805780629) (lf 10805780629)) (node (lf 12685107355) (lf 9297969755648862617644) (lf 12685107355) (lf 12685107355)) (node (lf 140202699579599) (lf 1044959919126413348) (lf 140202699579599) (lf 140202699579599)) (lf 3244303)) (node (node (lf 30239724216359) (lf 1117019160351539302) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 9372080995515052818484) (lf 127008023060679) (lf 127008023060679)) (node (lf 614443) (lf 6936642381429482881036) (lf 614443) (lf 614443)) (lf 3342663))) (node (node (node (lf 1384581) (lf 102263507337244) (lf 1384581) (lf 1384581)) (node (lf 26941189349391) (lf 139646433263644) (lf 26941189349391) (lf 26941189349391)) (node (lf 1080977173958426768) (lf 1135033558256894052) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2007251) (lf 6936804515414115024916) (lf 2007251) (lf 2007251))) (node (node (lf 1319057) (lf 1135001672419213319) (lf 1319057) (lf 1319057)) (node (lf 9002857885867424759956) (lf 138550948364346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711885001) (lf 1022407285433204758) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 7305757417884556427296) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236565) (lf 1144016568860000314) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 9298140892434703007788) (lf 12685107373) (lf 12685107373)) (node (lf 1859779) (lf 1022424879364341808) (lf 1859779) (lf 1859779)) (lf 3277089)) (node (node (lf 3825541159) (lf 11543085084) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 9372080996614564446262) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 6125039685380314759180) (lf 1941613) (lf 1941613)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 1144008871808172060) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 9298140910026889052236) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 8117396131735627300876) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 11678031918) (lf 11476885643) (lf 11476885643)) (node (lf 11879702701) (lf 131952938975276) (lf 11879702701) (lf 11879702701)) (node (lf 16443482261) (lf 1022407284762116108) (lf 16443482261) (lf 16443482261)) (node (lf 16980582645) (lf 8117414151631694954518) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147925139) (lf 1144009971790233646) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136309) (lf 126458199326806) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 1022420479841370138) (lf 51133398229021) (lf 51133398229021)) (node (lf 1148555360443678942) (lf 7969840207837843128358) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1318945) (lf 981902375571374166) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 9372062977818008420398) (lf 1450145) (lf 1450145)) (node (lf 66528037642343) (lf 1022435875286089788) (lf 66528037642343) (lf 66528037642343)) (lf 3309873))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 26941055131661) (lf 927843783054671900) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 1080977167783592014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 6936714440123032567822) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046280383705464964) (lf 15436144742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 139649654702126) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 1022408384407977998) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 8117306067439661121562) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410071) (lf 1135006071070359604) (lf 3825410071) (lf 3825410071)) (node (lf 136901614280873) (lf 131956831289446) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825364451415) (lf 1022438072430329888) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 8191327247407931654200) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 126452763508836) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 9371927873127721943092) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129196200) (lf 1044959922616074328) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391803))) (node (node (node (lf 204817) (lf 3539327) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 1035945568885194780) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174932173) (lf 9298239994716249522262) (lf 16174932173) (lf 16174932173)) (node (lf 958547) (lf 6493974571253223391252) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 837764097751072812) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 131953610063926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900403601495359512) (lf 1022407285298987028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66527500640313) (lf 8560262112390119358490) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563942553) (lf 1144014369836744758) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 8855274919476792344620) (lf 1548349) (lf 1548349)) (node (lf 14967087265) (lf 1130506871703568422) (lf 14967087265) (lf 14967087265)) (lf 3195157)) (node (node (lf 88858040197222780681601030) (lf 1144040758115811430) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 9371873831031705026614) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 8559955859918876213260) (lf 2056429) (lf 2056429)) (lf 3359055))) (node (node (node (lf 1646737) (lf 119855693643804) (lf 1646737) (lf 1646737)) (node (lf 11142328842320922066958) (lf 1117024657037197340) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6107586579) (lf 1135043453861691492) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 8191345242015231868948) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 819750798618968110) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 119860458373196) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1130500273559961622) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 8560181050895361425440) (lf 2089211) (lf 2089211))) (node (node (lf 15944730714125) (lf 112159112331340) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091061) (lf 9372062976718496792620) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 1022438073504071728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309861)) (node (node (lf 7046766629) (lf 12482723868) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 9298086856935755857978) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 7969714092754625363980) (lf 7584194605) (lf 7584194605)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3539307) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 1144009971319816220) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 1144026463994675276) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 8560136003903971360780) (lf 7449927759) (lf 7449927759))) (node (node (lf 42333143965709) (lf 12214902838) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 98967723868206) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070428668052) (lf 1022420478901846028) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549813) (lf 8117540252421261557782) (lf 16980549813) (lf 16980549813))) (node (node (lf 10256632912558071889926) (lf 837768495663366196) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511308765289750265880) (lf 139652339056726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1567320846287601692) (lf 1022438072027676698) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 8389599345) (lf 7231970450385677025328) (lf 8389599345) (lf 8389599345))) (node (node (lf 158331889221648) (lf 1117010364258517078) (lf 158331889221648) (lf 158331889221648)) (node (lf 12416589985) (lf 837768493448773684) (lf 12416589985) (lf 12416589985)) (node (lf 108807751456828358694338600) (lf 1044959920737026108) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473717))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 1144016568389681180) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 9298276019115222040654) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194609) (lf 8191201123528620867598) (lf 7584194609) (lf 7584194609))) (node (node (lf 43433863553039) (lf 16912449541) (lf 43433863553039) (lf 43433863553039)) (node (lf 12148170899) (lf 119858847760436) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 1022420479036063758) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130743) (lf 6936804518712649908250) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972893717) (lf 918834388467810358) (lf 5972893717) (lf 5972893717)) (node (lf 9150418326558640242840) (lf 136355548954736) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967070927) (lf 1022413883442593828) (lf 14967070927) (lf 14967070927)) (node (lf 3178765) (lf 8191345268403510935620) (lf 3178765) (lf 3178765))) (node (node (lf 99517145063587) (lf 136348368306276) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 1135006070466183220) (lf 1630279) (lf 1630279)) (node (lf 1007725) (lf 1044959923018727518) (lf 1007725) (lf 1007725)) (lf 3522875))) (node (node (node (lf 79791760605869320014184452) (lf 1105948) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 1080983764853276700) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174932113) (lf 1135026961187111002) (lf 16174932113) (lf 16174932113)) (node (lf 974899) (lf 8117288049742616723476) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 94566926286892) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 112162668904506) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885015) (lf 1022420479438716948) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 6936714450018637217824) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738724379) (lf 981886982274367546) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064438813) (lf 9298077842039919706156) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810649) (lf 1022435873809694758) (lf 1810649) (lf 1810649)) (lf 3162391)) (node (node (lf 6715398561535624495238) (lf 1135043454465704056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 8855419040162426601526) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 5903651734897633214476) (lf 2056431) (lf 2056431)) (lf 3490127))) (node (node (node (lf 7379454317793767374980) (lf 126450682527751) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702671) (lf 1144050653250650140) (lf 11879702671) (lf 11879702671)) (node (lf 1728659) (lf 9372026979807314968678) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 8117288050842128351254) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 927837189810274350) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 136353133035596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357895706) (lf 1022425977131155478) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389369917) (lf 8560280130087163756576) (lf 8389369917) (lf 8389369917))) (node (node (lf 51129237069837) (lf 1080976069681348684) (lf 51129237069837) (lf 51129237069837)) (node (lf 1532087) (lf 9298077843139431333934) (lf 1532087) (lf 1532087)) (node (lf 108203214782563847118798886) (lf 846777891659677752) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260711)) (node (node (lf 11342766245) (lf 14630469660) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 9371927876426256826426) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 6125057699778824273932) (lf 8389501005) (lf 8389501005)) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 16912449564) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 9372080998813587701818) (lf 14698520779) (lf 14698520779)) (node (lf 16175177901) (lf 8191093036038052151308) (lf 16175177901) (lf 16175177901))) (node (node (lf 9597722763) (lf 136348368306204) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 102266124582956) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 9372081028500401651824) (lf 14564352197) (lf 14564352197)) (node (lf 2007157) (lf 8117315072439892623382) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 95666572132398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 13825245262) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 1130525562327777302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548160517701820) (lf 8117360116132747804708) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537319477261) (lf 963883579015348302) (lf 33537319477261) (lf 33537319477261)) (node (lf 2089135) (lf 9298140893534214635566) (lf 2089135) (lf 2089135)) (node (lf 9076870068535266394278) (lf 1022438074040942648) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522861))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 1116991671687872540) (lf 12550774955) (lf 12550774955)) (node (lf 14832738501) (lf 8855401038958056620110) (lf 14832738501) (lf 14832738501)) (node (lf 16175194343) (lf 8560280119092047478796) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017453136196747268) (lf 13825515598) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174686381) (lf 117659421818926) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 1022439170599796748) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 6789122479731647971354) (lf 8121147479) (lf 8121147479))) (node (node (lf 963853893275631750) (lf 981883683739484212) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416639129) (lf 138553095848026) (lf 12416639129) (lf 12416639129)) (node (lf 16980353243) (lf 1022408385615937568) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 8117540266714912718896) (lf 3326211) (lf 3326211))) (node (node (lf 2617548835) (lf 1144031962157006934) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 9298077846437966217268) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915977) (lf 1044959921273897028) (lf 136904835915977) (lf 136904835915977)) (lf 3473719))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 981897974504865820) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 9371927891819419615318) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 6493947549655459119124) (lf 16175194289) (lf 16175194289))) (node (node (lf 783705509597364358) (lf 17046757502) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6863008549520194945170) (lf 138550545711156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076770979996205891734) (lf 1022435872199081998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 8117414153830718210074) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780631) (lf 1035927978779656246) (lf 10805780631) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 139654889193596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245099727) (lf 1022435873675477028) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326221) (lf 8560289168072744091736) (lf 3326221) (lf 3326221))) (node (node (lf 810742502000967812) (lf 139647037456484) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 9150666023434607001652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 5903624713299868942348) (lf 909355) (lf 909355)) (lf 3342661))) (node (node (node (lf 1646727) (lf 98965106622492) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 131948912345116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174915729) (lf 9372063002007264231514) (lf 16174915729) (lf 16174915729)) (node (lf 2023669) (lf 6936768486617095995412) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 1116987274514333740) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 126456320278586) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777865) (lf 1044959918052671508) (lf 1777865) (lf 1777865)) (node (lf 1121531562716496056) (lf 6936804522011184791584) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 119859250946194) (lf 1116994971095728186) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570810909) (lf 9298122878036193493036) (lf 68723570810909) (lf 68723570810909)) (node (lf 827491) (lf 846773493613166640) (lf 827491) (lf 827491)) (lf 3178785)) (node (node (lf 1384489) (lf 1144050653854679160) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 9371981917422762115126) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 8117261023746805940236) (lf 2056363) (lf 2056363)) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1080958476085461020) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 9298122895628379537484) (lf 14698504387) (lf 14698504387)) (node (lf 1135039063399170220) (lf 8191147079233580695564) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10403045515) (lf 139647037456412) (lf 10403045515) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 119858310889516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564237461) (lf 1022399588180606988) (lf 14564237461) (lf 14564237461)) (node (lf 8389566565) (lf 6936804516513626652694) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836931263069331460) (lf 1116988374025961518) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076626847213796245654) (lf 138552290541646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 1022408385213284378) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783983) (lf 8191345250811324891172) (lf 17114783983) (lf 17114783983))) (node (node (lf 51129237020685) (lf 1135020364721520718) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548449) (lf 9298194936729743179822) (lf 1548449) (lf 1548449)) (node (lf 66527500755045) (lf 1022424880169648188) (lf 66527500755045) (lf 66527500755045)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 963870381587218460) (lf 12550758539) (lf 12550758539)) (node (lf 15906480269) (lf 9150566958536455831630) (lf 15906480269) (lf 15906480269)) (node (lf 17114718439) (lf 8117288046444081840142) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 1089636) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 131953073193006) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1130485979371716622) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 8191075029336124031002) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 1080962875541815348) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 16643981412) (lf 12416622761) (lf 12416622761)) (node (lf 16980353229) (lf 1022424878290599968) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 7231970454783723536440) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 1117012563281772634) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 8855401024664405458996) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465800) (lf 1044959921408114758) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3309881))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 1135020364117164060) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532684431) (lf 9150621006130030886998) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175145137) (lf 8117261028144852451348) (lf 16175145137) (lf 16175145137))) (node (node (lf 927837190347636870) (lf 819749699107340332) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339638464533) (lf 113261912113206) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248486510664) (lf 1022399588717477908) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8121032793) (lf 8560181047596826542106) (lf 8121032793) (lf 8121032793))) (node (node (lf 12416393365) (lf 1116992772206690358) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 9371756731943835041836) (lf 103916399583387) (lf 103916399583387)) (node (lf 1144036915530088654) (lf 1022413883576811558) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3260687)) (node (node (lf 56628540153895) (lf 1117019160485757030) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 9371783759039157452854) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 7969660049559096819724) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375437))) (node (node (node (lf 1646725) (lf 112159112134684) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 1080990361923141660) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1144040757645852772) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 8191183112428646236180) (lf 2007219) (lf 2007219))) (node (node (lf 1450129) (lf 1135001673158066220) (lf 1450129) (lf 1450129)) (node (lf 9002839869819446395028) (lf 139650460008506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711884953) (lf 1022408384944848918) (lf 16711884953) (lf 16711884953)) (node (lf 1007707) (lf 8117414157129253093408) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 927853682350473292) (lf 18143888236557) (lf 18143888236557)) (node (lf 16980091067) (lf 1144008871808630828) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 1022425978875985968) (lf 1859747) (lf 1859747)) (lf 3195173)) (node (node (lf 7046766631) (lf 11677319196) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 8855355991966666555450) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 6493974566855176880140) (lf 7584194661) (lf 7584194661)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 3020251171) (lf 95664222879772) (lf 3020251171) (lf 3020251171)) (node (lf 51132458688581) (lf 9371927886321861476428) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 8191183108030599725068) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 11678048302) (lf 13624369291) (lf 13624369291)) (node (lf 97318524526737) (lf 136350985551916) (lf 97318524526737) (lf 97318524526737)) (node (lf 1098999269854691524) (lf 1022408384273760268) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2040053) (lf 8191237156723686408214) (lf 2040053) (lf 2040053))) (node (node (lf 12147957909) (lf 1144009971924451374) (lf 12147957909) (lf 12147957909)) (node (lf 11511025036863824265240) (lf 131955757547606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605853) (lf 1022424877887946778) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523849849) (lf 8117414160427787976742) (lf 8523849849) (lf 8523849849))) (node (node (lf 1297054836503805968) (lf 117656670470230) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12685090993) (lf 9372080992216517935150) (lf 12685090993) (lf 12685090993)) (node (lf 62129454243881) (lf 1130522266342981692) (lf 62129454243881) (lf 62129454243881)) (lf 3326257))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 102261292744732) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1135020364117344334) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 8560081961807954444302) (lf 16040714415) (lf 16040714415))) (node (node (lf 918828891447050372) (lf 16107217008) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 102266661453876) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 1130494775464869902) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 6936768489915630878746) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893719) (lf 1135006071204577332) (lf 5972893719) (lf 5972893719)) (node (lf 136901614280857) (lf 136354877866086) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364451407) (lf 1022439171941974048) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260681) (lf 8560289150480558047288) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 126452897726564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 1035926877187637300) (lf 13758931139) (lf 13758931139)) (node (lf 9150666052579047833768) (lf 999920070199853148) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440955))) (node (node (node (lf 335889) (lf 3342721) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 1117010363385823260) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695945) (lf 9298276023513268551766) (lf 1695945) (lf 1695945)) (node (lf 958515) (lf 6789122476433113088020) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 918828890909671468) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 136351656640566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1549304248486395928) (lf 1022408384810631188) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 113643491687329514818043960) (lf 8191345245313766752282) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14564139161) (lf 1144014369970962486) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 9150422824656682041388) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827033) (lf 1022424878693253158) (lf 1827033) (lf 1827033)) (lf 3227925)) (node (node (lf 88859811084653856798556166) (lf 1144040758250029158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 8486466144289054965814) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 5903633720499123699724) (lf 1941707) (lf 1941707)) (lf 3408207))) (node (node (node (lf 1384601) (lf 6711115783) (lf 1384601) (lf 1384601)) (node (lf 97318524510375) (lf 1135039055815114780) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761491) (lf 1144050653250650212) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 8560280123490093989908) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 819750798753185838) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 13691027532) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189211) (lf 1022420479572934678) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056411) (lf 8117540257918819696672) (lf 2056411) (lf 2056411))) (node (node (lf 33537051025429) (lf 112159246549068) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091053) (lf 9372080991117006307372) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076771388835266596) (lf 1022439173015715888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162407)) (node (node (lf 3825606697) (lf 13690830876) (lf 3825606697) (lf 3825606697)) (node (lf 1777865) (lf 9298122885732774887482) (lf 1777865) (lf 1777865)) (node (lf 8389501029) (lf 8117288045344570212364) (lf 8389501029) (lf 8389501029)) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 3959775267) (lf 927840484519739420) (lf 3959775267) (lf 3959775267)) (node (lf 12249124504285601153092) (lf 9298239989218691383372) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449927727) (lf 8117540246923703418892) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 12214919222) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 100067235512366) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269451923604) (lf 1022424876948422668) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007221) (lf 8191345243114743496726) (lf 2007221) (lf 2007221))) (node (node (lf 10256777027746147745798) (lf 837768495797583924) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 14630551642) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810651) (lf 1130524463084568602) (lf 1810651) (lf 1810651)) (node (lf 211114689265776) (lf 8117414165925346115632) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 158331889188880) (lf 1117010364392734806) (lf 158331889188880) (lf 158331889188880)) (node (lf 103366442483872) (lf 8855274923874838855732) (lf 103366442483872) (lf 103366442483872)) (node (lf 108807751488355205487591464) (lf 1022425980218163268) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522869))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 112156897542172) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920488879339946054) (lf 9372062995410194464846) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584161841) (lf 8560280120191559106574) (lf 7584161841) (lf 7584161841))) (node (node (lf 9961448974183116652550) (lf 16912523388) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 12080414772) (lf 12550856883) (lf 12550856883)) (node (lf 135804653068439) (lf 1130506870092955662) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 7969822186842263846938) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825475609) (lf 927841587722567734) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 1022418281489170468) (lf 17114587355) (lf 17114587355)) (node (lf 3195149) (lf 8117540278809540624454) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499043) (lf 136348502524004) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151028807) (lf 1144013269855141940) (lf 56630151028807) (lf 56630151028807)) (node (lf 893003) (lf 5903597691702104670220) (lf 893003) (lf 893003)) (lf 3350935))) (node (node (node (lf 1106053) (lf 94566925828124) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 1117012562409111580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679561) (lf 9371981937213971415130) (lf 1679561) (lf 1679561)) (node (lf 811091) (lf 8191075026037589147668) (lf 811091) (lf 811091))) (node (node (lf 9731956877) (lf 94564711235591) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 113262180548666) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384969) (lf 1022424877485293588) (lf 14564384969) (lf 14564384969)) (node (lf 1121531563521933528) (lf 6936723457217891975200) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 120409073868947) (lf 102263507681338) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860077) (lf 8855364991469339918380) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832836769) (lf 1022438072832983078) (lf 14832836769) (lf 14832836769)) (lf 3211543)) (node (node (lf 8486285992611741450374) (lf 1135043453861691399) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 9371927874227233570870) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 6493947545257412608012) (lf 1958091) (lf 1958091)) (lf 3424599))) (node (node (node (lf 1138699) (lf 126452897726492) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 1144052852273938460) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 9298276032309361573990) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 8191075027137100775446) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 963865986695086126) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 138552156323916) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584816600607743361050) (lf 1130512368188047382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 114852565098911132447113276) (lf 8560289137286418513952) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569883) (lf 1117004866700378188) (lf 51131384569883) (lf 51131384569883)) (node (lf 1532079) (lf 9371864819434403758126) (lf 1532079) (lf 1532079)) (node (lf 108203214782563297027211302) (lf 1022420481854636088) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309863)) (node (node (lf 11879653543) (lf 819228) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 1080966172667314234) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 6493992581253686394892) (lf 8389500973) (lf 8389500973)) (lf 3375461))))) (node (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 17046683676) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 9298086866831360507980) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 6936723446222775697420) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403029131) (lf 136347495137287) (lf 10403029131) (lf 10403029131)) (node (lf 26941189365777) (lf 112161729380396) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564352149) (lf 9372081032898448162936) (lf 14564352149) (lf 14564352149)) (node (lf 8389599349) (lf 8191102048734865047574) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 1035923580733145134) (lf 1220629) (lf 1220629)) (node (lf 12282388631) (lf 126457662455886) (lf 12282388631) (lf 12282388631)) (node (lf 9224371956933029675162) (lf 1044959918186889238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 6936804524210208047140) (lf 2089087) (lf 2089087))) (node (node (lf 51129505521677) (lf 113258623959118) (lf 51129505521677) (lf 51129505521677)) (node (lf 139650460467374) (lf 9371927869829187059758) (lf 139650460467374) (lf 139650460467374)) (node (lf 9076870067985174806694) (lf 1022439173552586808) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408175))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 1135006070465789980) (lf 11611234443) (lf 11611234443)) (node (lf 15906480325) (lf 9150548944137946316878) (lf 15906480325) (lf 15906480325)) (node (lf 17114734831) (lf 8117243010447808053262) (lf 17114734831) (lf 17114734831))) (node (node (lf 81000834017453136398098436) (lf 13825531982) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16174686377) (lf 119858445107246) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 1044959917515800588) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 6936696432321592819738) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026202252887867526) (lf 98964972798004) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 139652607492186) (lf 16711622839) (lf 16711622839)) (node (lf 1810637) (lf 1022413883174158368) (lf 1810637) (lf 1810637)) (node (lf 3416479) (lf 8191345257408394657840) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 119855693725786) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 9371864822732938641460) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915945) (lf 1022435875957178438) (lf 136904835915945) (lf 136904835915945)) (lf 3178809))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 113256409186332) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 1080981565830103126) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 6789095454835348815892) (lf 16175177961) (lf 16175177961))) (node (node (lf 927820697673220230) (lf 783720902088310828) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1482805) (lf 139650057355316) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 1022438071222370318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 8191201130125690634266) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393367) (lf 1080963975053443126) (lf 12416393367) (lf 12416393367)) (node (lf 11585104749883086422042) (lf 9371729710346070769708) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612375) (lf 1022438072698765348) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162383) (lf 8560289170271767347292) (lf 3162383) (lf 3162383))) (node (node (lf 810742502202318980) (lf 1080990363332509798) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 98531217821735768226848774) (lf 9372026952319524274228) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 6493920523659648335884) (lf 811083) (lf 811083)) (lf 3227975))) (node (node (node (lf 1187973) (lf 100064484048924) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 136347495727132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974473) (lf 9372081016405773746266) (lf 1974473) (lf 1974473)) (node (lf 2056437) (lf 8117360107336654782484) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 1116987274648551468) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 131953878499386) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2040025) (lf 1022401787874983958) (lf 2040025) (lf 2040025)) (node (lf 1121530463204868280) (lf 8117396142730743578656) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 119859250946186) (lf 1135009369605242938) (lf 119859250946186) (lf 119859250946186)) (node (lf 68723570745373) (lf 9371909854331165917228) (lf 68723570745373) (lf 68723570745373)) (node (lf 843875) (lf 1022420481317765168) (lf 843875) (lf 843875)) (lf 3211553)) (node (node (lf 2751782949) (lf 1144052852743716988) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 9372026953419035902006) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 8191048000041778364428) (lf 1663147) (lf 1663147)) (lf 3293529)))) (node (node (node (node (lf 1138821) (lf 3506535) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034123428) (lf 1116987273641295900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504331) (lf 8855419052257054507084) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 8560081960708442816524) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 11543814188) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 11543543852) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443449493) (lf 1022401787203895308) (lf 16443449493) (lf 16443449493)) (node (lf 8389566517) (lf 8117396137233185439766) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516071190675) (lf 1135002772535476270) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 139651802185806) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1022413882771505178) (lf 1810525) (lf 1810525)) (node (lf 17114783967) (lf 6936804525309719674918) (lf 17114783967) (lf 17114783967))) (node (node (lf 51131384569877) (lf 1135020364855738446) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515697) (lf 9371981913024715604014) (lf 1515697) (lf 1515697)) (node (lf 57731273498697) (lf 1022425979681292348) (lf 57731273498697) (lf 57731273498697)) (lf 3211569))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 1135007169977434140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 9298140911126400680014) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 8560009904213916385294) (lf 16040911055) (lf 16040911055))) (node (node (lf 774698310208405636) (lf 1106020) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 136351119769646) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1022405085873045518) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 8560009910810986151962) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 1116991672560844852) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 16912449636) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1022425977802244128) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 7305757431078695960632) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1135026961791287386) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 8855419039062914973748) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117024664621465768) (lf 1022438076188426328) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3326265))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1144027563506122780) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092016033906830) (lf 9298194958719975735382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1085498367919587504) (lf 8191048004439824875540) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1187857) (lf 819749699241558060) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 119858981978166) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549287205854838808) (lf 1022401787740766228) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8121032761) (lf 8117540254620284813338) (lf 8121032761) (lf 8121032761))) (node (node (lf 14563877013) (lf 1135007170581987382) (lf 14563877013) (lf 14563877013)) (node (lf 12550758555) (lf 9371765739143089799212) (lf 12550758555) (lf 12550758555)) (node (lf 14967087321) (lf 1022418281623388198) (lf 14967087321) (lf 14967087321)) (lf 3293455)) (node (node (lf 30239724199971) (lf 1135033558861054054) (lf 30239724199971) (lf 30239724199971)) (node (lf 7896134315035445444742) (lf 9371864823832450269238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 8117234002149041668108) (lf 1958125) (lf 1958125)) (lf 3440973))) (node (node (node (lf 1253521) (lf 117656670355484) (lf 1253521) (lf 1253521)) (node (lf 11142328842871013457958) (lf 1117019159478976540) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 6107619411) (lf 1135039055815114852) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 8117414150532183326740) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1144008872278605868) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 113263388508236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885001) (lf 1130494776001740822) (lf 16711885001) (lf 16711885001)) (node (lf 1007675) (lf 8560136014899087638560) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477275) (lf 963882479369502796) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399665325) (lf 9371981911925203976236) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731139018789) (lf 1130512369932877872) (lf 57731139018789) (lf 57731139018789)) (lf 3227941)) (node (node (lf 3288670245) (lf 12080021532) (lf 3288670245) (lf 3288670245)) (node (lf 1646789) (lf 9150503897146556252218) (lf 1646789) (lf 1646789)) (node (lf 8389533805) (lf 6789122472035066576908) (lf 8389533805) (lf 8389533805)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3441003) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 1035923578652311580) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 1080976068271964236) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 8117414146134136815628) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 12080685108) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849709) (lf 138550008840236) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679371776148) (lf 1022413881831981068) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16712114357) (lf 8117459187627968741398) (lf 16712114357) (lf 16712114357))) (node (node (lf 810731505810817156) (lf 819754097153851444) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289750364184) (lf 136353804124246) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725718491165) (lf 1022425977399590938) (lf 68725718491165) (lf 68725718491165)) (node (lf 8523849841) (lf 8191201136722760400934) (lf 8523849841) (lf 8523849841))) (node (node (lf 1297054836503805968) (lf 1035945571099918422) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12685090977) (lf 9297978767246163886132) (lf 12685090977) (lf 12685090977)) (node (lf 66527500754985) (lf 1022438074309378108) (lf 66527500754985) (lf 66527500754985)) (lf 3375413))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 1080966172666970140) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104534087) (lf 1144027563506303054) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974385) (lf 6936804512115580141582) (lf 1974385) (lf 1974385))) (node (node (lf 918828891648401540) (lf 16107233392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550840499) (lf 112162266251316) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 1022413881966198798) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 8117360110635189665818) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797333) (lf 1144013270325116980) (lf 2214797333) (lf 2214797333)) (node (lf 16711622825) (lf 138553901154406) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418639) (lf 1044959918857977888) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293449) (lf 8117459208518689669180) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 131950321729636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758963909) (lf 1080962874132430900) (lf 13758963909) (lf 13758963909)) (node (lf 1117024664621220008) (lf 1022439175968505948) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473723))) (node (node (node (lf 598033) (lf 100064484048903) (lf 598033) (lf 598033)) (node (lf 103915460010125) (lf 1135024762163740700) (lf 103915460010125) (lf 103915460010125)) (node (lf 1974479) (lf 9372062999808240975958) (lf 1974479) (lf 1974479)) (node (lf 974947) (lf 6936696429023057936404) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 963864887183458348) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447603) (lf 138550679928886) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777879) (lf 1022413882368851988) (lf 1777879) (lf 1777879)) (node (lf 136905775456441) (lf 8560280126788628873242) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7969822190145161576596) (lf 918836587491065914) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064504349) (lf 9371783753541599313964) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967054497) (lf 1022425978204897318) (lf 14967054497) (lf 14967054497)) (lf 3277077)) (node (node (lf 88859811120682653817520134) (lf 1135039056419192944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 9298122883533751631926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 8117243009348296425484) (lf 1941675) (lf 1941675)) (lf 3440975))) (node (node (node (lf 1646745) (lf 9060515868) (lf 1646745) (lf 1646745)) (node (lf 11879702695) (lf 1144046255204073500) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 1144052852273938532) (lf 1794259) (lf 1794259)) (node (lf 2056419) (lf 8191048005539336503318) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 837765197128482862) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968695334) (lf 126457528238156) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 104576584825608357357961290) (lf 1130506870629826582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056379) (lf 8560262115688654241824) (lf 2056379) (lf 2056379))) (node (node (lf 51129237069845) (lf 1035940073407561804) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100905971885) (lf 9371756733043346669614) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273252903) (lf 1130525564072607792) (lf 57731273252903) (lf 57731273252903)) (lf 3211559)) (node (node (lf 7046832169) (lf 13825064988) (lf 7046832169) (lf 7046832169)) (node (lf 1908937) (lf 8855419042361449857082) (lf 1908937) (lf 1908937)) (node (lf 7315693645) (lf 8191075021639542636556) (lf 7315693645) (lf 7315693645)) (lf 3342685)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 3959775243) (lf 98962757812252) (lf 3959775243) (lf 3959775243)) (node (lf 12249124504285601153036) (lf 9372026965513663807564) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523735119) (lf 8191327223218675843084) (lf 8523735119) (lf 8523735119))) (node (node (lf 80999653353768227677749252) (lf 12483338298) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686313) (lf 102266258800686) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854576788) (lf 1022425976460066828) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023543) (lf 8560280124589605617686) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 918833288956182580) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 126458467762266) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 1022439171539320858) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 8191201142220318539824) (lf 3162371) (lf 3162371))) (node (node (lf 1297054836503805968) (lf 1135024762768031830) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4765294659) (lf 9371783757939645825076) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803303) (lf 1022435875822960708) (lf 136905372803303) (lf 136905372803303)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1117004865827602460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920488879339945998) (lf 8855419057754612645974) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577312605488510992432) (lf 5903633724897170210836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961593089371192508422) (lf 16912449543) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282388627) (lf 126455917625396) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 1022424877082640398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 8117396139432208695322) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972959257) (lf 963870384875814966) (lf 5972959257) (lf 5972959257)) (node (lf 11585104750433446281258) (lf 139654083887216) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14967038159) (lf 1022420480512458788) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 8191345269503022563398) (lf 3244301) (lf 3244301))) (node (node (lf 99517413531813) (lf 138547391594596) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 8855473082258443518004) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 6493893502061884063756) (lf 892971) (lf 892971)) (lf 3547567))) (node (node (node (lf 1187975) (lf 95666437472284) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 1135026961187029020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174915785) (lf 9298239996915272777818) (lf 16174915785) (lf 16174915785)) (node (lf 811059) (lf 8560009907512451268628) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 1035922481221517356) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 117660227125306) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885015) (lf 1022425976996937748) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933496) (lf 8117315077937450762272) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120409073868939) (lf 102263641899066) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860061) (lf 9298086849239174463532) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810593) (lf 1130525563401519142) (lf 1810593) (lf 1810593)) (lf 3227927)) (node (node (lf 8486322021408760414342) (lf 1144050653250650117) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 1035927976699265078) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 6789095450437302304780) (lf 1958059) (lf 1958059)) (lf 3178841))) (node (node (node (lf 1006739467) (lf 131950321729564) (lf 1006739467) (lf 1006739467)) (node (lf 11745452175) (lf 95669054717996) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 9372063008604333998182) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 6125057705276382412822) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 963865986829303854) (lf 10403111059) (lf 10403111059)) (node (lf 12416639143) (lf 139651667968076) (lf 12416639143) (lf 12416639143)) (node (lf 104576584825607806998102042) (lf 1022435872735952918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548161054703836) (lf 6936723459416915230756) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 18143888187405) (lf 1117004866834595916) (lf 18143888187405) (lf 18143888187405)) (node (lf 2089147) (lf 8486430111093989425198) (lf 2089147) (lf 2089147)) (node (lf 128108608413863) (lf 1022424879901212728) (lf 128108608413863) (lf 128108608413863)) (lf 3375405)) (node (node (lf 12416524455) (lf 15435874332) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1144016568390025274) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 6789140486433576091660) (lf 7315497005) (lf 7315497005)) (lf 3391845))))) (node (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 810742494416699420) (lf 12416589993) (lf 12416589993)) (node (lf 14698537163) (lf 8486466156383682871372) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 6936768482219049484300) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 138547391594524) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 113261241024556) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832836805) (lf 1022395190134030348) (lf 14832836805) (lf 14832836805)) (node (lf 8121131109) (lf 8117360108436166410262) (lf 8121131109) (lf 8121131109))) (node (node (lf 83417800140907063963435012) (lf 1035923580867362862) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282290327) (lf 131955220676686) (lf 12282290327) (lf 12282290327)) (node (lf 9224371956933029609626) (lf 1022405086678351898) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523735135) (lf 7231970443788607258660) (lf 8523735135) (lf 8523735135))) (node (node (lf 51131384602653) (lf 1080977169192976462) (lf 51131384602653) (lf 51131384602653)) (node (lf 1548473) (lf 1135002771931299886) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 1130525564609478712) (lf 1908841) (lf 1908841)) (lf 3440943))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 1144013269854748700) (lf 12550791339) (lf 12550791339)) (node (lf 13758931085) (lf 9298122896727891165262) (lf 13758931085) (lf 13758931085)) (node (lf 16175194319) (lf 8191029986742780477454) (lf 16175194319) (lf 16175194319))) (node (node (lf 95117487743115) (lf 14362402902) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686353) (lf 11677761582) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 1022398488803180558) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800679) (lf 7969714100451206758426) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870386017198214) (lf 98965107015732) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 136901614297257) (lf 15435874404) (lf 136901614297257) (lf 136901614297257)) (node (lf 2072797) (lf 1022418281220735008) (lf 2072797) (lf 2072797)) (node (lf 3482023) (lf 8560280138883256778800) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 119855827943514) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 8855364995867386429492) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803273) (lf 1022438074980466758) (lf 136905372803273) (lf 136905372803273)) (lf 3227961))) (node (node (node (lf 1171591) (lf 3383707) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 1035941170838618140) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893165199) (lf 1117010363385938006) (lf 13893165199) (lf 13893165199)) (node (lf 132507057856689) (lf 6936669407425293664276) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7600842263877932630150) (lf 810742499852582956) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 102266795671606) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 1130525561790906382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957162926262) (lf 8560172040397571784730) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14563877015) (lf 1080963975187660854) (lf 14563877015) (lf 14563877015)) (node (lf 12685107371) (lf 8855247897879028072492) (lf 12685107371) (lf 12685107371)) (node (lf 140202699612367) (lf 1022439172210409508) (lf 140202699612367) (lf 140202699612367)) (lf 3211535)) (node (node (lf 1368103) (lf 1117019159478976517) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 9372062981116543303732) (lf 118211393167559) (lf 118211393167559)) (node (lf 811051) (lf 6789068428839538032652) (lf 811051) (lf 811051)) (lf 3260743))) (node (node (node (lf 1253509) (lf 100064618266652) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 138546787418140) (lf 1433647) (lf 1433647)) (node (lf 1974417) (lf 1117019159478976612) (lf 1974417) (lf 1974417)) (node (lf 2007267) (lf 8560081965106489327636) (lf 2007267) (lf 2007267))) (node (node (lf 1187981) (lf 1135001673023848492) (lf 1187981) (lf 1187981)) (node (lf 9002857885867424759972) (lf 136351925076026) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777817) (lf 1022405086409916438) (lf 1777817) (lf 1777817)) (node (lf 1024123) (lf 8191183119025716002848) (lf 1024123) (lf 1024123))) (node (node (lf 981886983751221386) (lf 1135009369739460666) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107381) (lf 8855419034664868462636) (lf 12685107381) (lf 12685107381)) (node (lf 1892579) (lf 1130506872374657072) (lf 1892579) (lf 1892579)) (lf 3244321)) (node (node (lf 3288670247) (lf 1144052852877934716) (lf 3288670247) (lf 3288670247)) (node (lf 1646791) (lf 9372062982216054931510) (lf 1646791) (lf 1646791)) (node (lf 9224444023323630321834) (lf 8559982881516640485388) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342681)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1135001672419213340) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 9150566957436944203852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211047) (lf 6936804511016068513804) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 11543830572) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 126455380754476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832672917) (lf 1022405085738827788) (lf 14832672917) (lf 14832672917)) (node (lf 7852564533) (lf 8560117995003019984918) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268876947) (lf 1135002772669693998) (lf 10268876947) (lf 10268876947)) (node (lf 31339772813353) (lf 119861129461846) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605901) (lf 1022418280818081818) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114718431) (lf 7231970444888118886438) (lf 17114718431) (lf 17114718431))) (node (node (lf 51131384569869) (lf 1144027563976278094) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515681) (lf 9372026949020989390894) (lf 1515681) (lf 1515681)) (node (lf 57731273498665) (lf 1130512370738184252) (lf 57731273498665) (lf 57731273498665)) (lf 3260721))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 1144014369366392860) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 9371927887421373104206) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 6125057700878335901710) (lf 17114718415) (lf 17114718415))) (node (node (lf 918813498284261508) (lf 15436128358) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 138550143057966) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 1022407284896333838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 6936714446720102334490) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797335) (lf 1116991672695062580) (lf 2214797335) (lf 2214797335)) (node (lf 16711622837) (lf 17046683748) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938767) (lf 1022435873407041568) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 8117414170323392626744) (lf 3211529) (lf 3211529))) (node (node (lf 29140078338083) (lf 1144034161046044762) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953832472922519257092) (lf 9298140896832749518900) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1080992019110232232) (lf 1022439175700070488) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359035))) (node (node (node (lf 139271) (lf 3506559) (lf 139271) (lf 139271)) (node (lf 130304007577765) (lf 981902372551442460) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695949) (lf 9150666042126304673878) (lf 1695949) (lf 1695949)) (node (lf 958563) (lf 8559982885914686996500) (lf 958563) (lf 958563))) (node (node (lf 1140973581) (lf 837764097616855084) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 12214632502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248486510616) (lf 1022405086275698708) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8120901689) (lf 8191327230915257237530) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416458905) (lf 1135007170716205110) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 837764095402262572) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827037) (lf 1022420480646676518) (lf 1827037) (lf 1827037)) (lf 3178773)) (node (node (lf 56628540203047) (lf 1135033558995271782) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 9298086854736732602422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 8191020978444014092300) (lf 1941731) (lf 1941731)) (lf 3457357))) (node (node (node (lf 1384593) (lf 117656804573212) (lf 1384593) (lf 1384593)) (node (lf 11142328842871013457934) (lf 1144040757645852700) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6107586627) (lf 1144046255204073572) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 8560136008302017871892) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 810743599364210734) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 117661435084876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711884953) (lf 1022413882503069718) (lf 16711884953) (lf 16711884953)) (node (lf 2072827) (lf 8117459193125526880288) (lf 2072827) (lf 2072827))) (node (node (lf 51129505521691) (lf 981896877879017548) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685058221) (lf 9372026947921477763116) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076773038304280644) (lf 1022435874480783408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260709)) (node (node (lf 3825541157) (lf 12214255644) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 9371864826031473524794) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 6936696424625011425292) (lf 7584194637) (lf 7584194637)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 3020251147) (lf 1080959575597105180) (lf 3020251147) (lf 3020251147)) (node (lf 51132458688525) (lf 1135019264605716556) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735143) (lf 8191201122429109239820) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 139649520484396) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854691476) (lf 1022418279878557708) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2072821) (lf 8191246163922941165590) (lf 2072821) (lf 2072821))) (node (node (lf 1237015) (lf 819754097288069172) (lf 1237015) (lf 1237015)) (node (lf 94300641405253634983526424) (lf 138552827412566) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1567303803656044572) (lf 1022435873004388378) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 8523817073) (lf 6936804530807277813808) (lf 8523817073) (lf 8523817073))) (node (node (lf 158331889221656) (lf 1080981567239487574) (lf 158331889221656) (lf 158331889221656)) (node (lf 12685025441) (lf 9371765743541136310324) (lf 12685025441) (lf 12685025441)) (node (lf 66528037642341) (lf 1022439173821022268) (lf 66528037642341) (lf 66528037642341)) (lf 3424565))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 1116994970222805020) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 9298194954321929224270) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210993) (lf 8117414147233648443406) (lf 7584210993) (lf 7584210993))) (node (node (lf 1171471) (lf 16644104312) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 113261777895476) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 1022418280012775438) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 8560081968405024210970) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410069) (lf 837769595174993974) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 139653412798566) (lf 16711622809) (lf 16711622809)) (node (lf 14967070935) (lf 1022408385884373028) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 8560280145480326545468) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044227608580) (lf 136347495727109) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 918844288368394372) (lf 1116991671688265780) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893027) (lf 1044959922884509788) (lf 893027) (lf 893027)) (lf 3506491))) (node (node (node (lf 598041) (lf 1089564) (lf 598041) (lf 598041)) (node (lf 130304812884133) (lf 1144031961552699420) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695889) (lf 1080983764853358682) (lf 1695889) (lf 1695889)) (node (lf 974931) (lf 7969714097152671875092) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 981879285692973100) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 139650191573046) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384969) (lf 1022418280415428628) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 6125057710773940551712) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 963872583899070522) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 8855355984270085161004) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826977) (lf 1130512369261789222) (lf 1826977) (lf 1826977)) (lf 3293461)) (node (node (lf 127005875314855) (lf 1144046255673950320) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 9371909859828724056118) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 8191029985643268849676) (lf 1958115) (lf 1958115)) (lf 3457359))) (node (node (node (lf 1646761) (lf 126452763508764) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 1135043453861691420) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 9298240003512342544486) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 6789122477532624715798) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 918829990421299246) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245968695318) (lf 131955086458956) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 104576584825608357357961242) (lf 1022424877619511318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 8191345248612301635616) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 1035940073541779532) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135011022429913260) (lf 9371783754641110941742) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798918) (lf 1044959919931719728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227943)) (node (node (lf 7046897705) (lf 14362001436) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 9298140900131284402234) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 8560009903114404757516) (lf 7315693613) (lf 7315693613)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 1035926877187244060) (lf 11745468587) (lf 11745468587)) (node (lf 13758980237) (lf 9298276018015710412876) (lf 13758980237) (lf 13758980237)) (node (lf 8523735087) (lf 8560262104693537964044) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000833945388945089052676) (lf 12483354682) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833321) (lf 112161863598126) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 1022435872064864268) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 8560289131788860375062) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 927840488210939956) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614297269) (lf 131956025983066) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353243) (lf 1044959918455324698) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 8117459201921619902512) (lf 3195139) (lf 3195139))) (node (node (lf 1319065) (lf 1135024762902249558) (lf 1319065) (lf 1319065)) (node (lf 5570601027) (lf 918833286741590068) (lf 5570601027) (lf 5570601027)) (node (lf 132506789404873) (lf 1022438074846249028) (lf 132506789404873) (lf 132506789404873)) (lf 3408183))) (node (node (node (lf 122887) (lf 3473789) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 1144026463994478620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198023) (lf 9150566962934502342742) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 6789077440436839301140) (lf 16175194345) (lf 16175194345))) (node (node (lf 81605370723237347941498886) (lf 16912539772) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 131953475846196) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 1022425976594284558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 8191183115727181119514) (lf 17114783927) (lf 17114783927))) (node (node (lf 5973155865) (lf 100064484425782) (lf 5973155865) (lf 5973155865)) (node (lf 11585104750433446281242) (lf 138555109113976) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17114587351) (lf 1130506871569350692) (lf 17114587351) (lf 17114587351)) (node (lf 3260685) (lf 8560280150977884684358) (lf 3260685) (lf 3260685))) (node (node (lf 774711505958748292) (lf 138547525812324) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630687948871) (lf 9150620987438333214772) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 8117206980551277395980) (lf 909411) (lf 909411)) (lf 3178821))) (node (node (node (lf 1253511) (lf 95666571690012) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 1144034160575987740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1974477) (lf 9372026973210245202010) (lf 1974477) (lf 1974477)) (node (lf 679987) (lf 6125057704176870785044) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 1035922481355735084) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 119859250413626) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043081) (lf 1022435872601735188) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521802424) (lf 6936768493214165762080) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102264984453258) (lf 1035930177802911802) (lf 102264984453258) (lf 102264984453258)) (node (lf 33538661785629) (lf 8855401020266358947884) (lf 33538661785629) (lf 33538661785629)) (node (lf 1777825) (lf 1044959919260631078) (lf 1777825) (lf 1777825)) (lf 3277079)) (node (node (lf 8486322024707362447494) (lf 1144050653720461432) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973286981) (lf 1144014369366769718) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 6936669403027247153164) (lf 1859787) (lf 1859787)) (lf 3211609))) (node (node (node (lf 1812045835) (lf 131948911755271) (lf 1812045835) (lf 1812045835)) (node (lf 11745419407) (lf 98967589650476) (lf 11745419407) (lf 11745419407)) (node (lf 14698569923) (lf 9372081023002843512934) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 6936714444521079078934) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 981880385204600878) (lf 12013723795) (lf 12013723795)) (node (lf 12416639127) (lf 117661569302606) (lf 12416639127) (lf 12416639127)) (node (lf 122610379350171) (lf 1022438071759241238) (lf 122610379350171) (lf 122610379350171)) (node (lf 1139548161054703804) (lf 7305658340891777351716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537319477269) (lf 1135019265209892940) (lf 33537319477269) (lf 33537319477269)) (node (lf 1499311) (lf 9298086850338686091310) (lf 1499311) (lf 1499311)) (node (lf 131407143297191) (lf 1130512370469748792) (lf 131407143297191) (lf 131407143297191)) (lf 3440941)) (node (node (lf 15637749927) (lf 16107044892) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 9372026955618059157562) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 6936714439023520940044) (lf 16980517101) (lf 16980517101)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p29261 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1764277855308aa13744818f950092011c0258281196623cc6788d03195633ec135843911f123ce02388f31982260c66348f399660124336867900960c2c2ec85e3008e0a0467689831b0e23cc6ba4983895a260a676c0490cda19e4025830b0bb2178c02382811ada23cc6bf49838de61bc44c189a30a662642659c04b008e01246598ced1aae357469fc4ad0872260a479c2f304d623ca5ccc0ef023523ae475903492cf051c090473b9f661cea499c3d10899240e277904091d725745cc85a9120625042f1832f066e23ac4998f7f003207041c3825c9267178c073838704c123ae0e290410dea259c475893306a606c41c38d3e972b0abc1588b948f4320c43d050438d1e40f64189037904e19823f0c82d0fc11d164198744a04f20b43b34c41a06e409c62050378a6214d46164f898d4e185c26184c10a5a0ee43848fdb0aed2ee680c87b49733192c4ae4b4f906a1cea4aec5d912ba19324dfc35b06ae231a4aec6650cda0e3436e49039282176481a8903040e16a432649418cda19942d3892787e61b6a481d035071a40d481e90370bc6176437a864d0b3a1b644df8903124e039c130832f12822d3c5cc494186ae2ee2493c32f124e3dfc4ad83571249249e4ae8357124d240e2f185d9064a119c7c48d512086011c4d989410502073c48150438cee19947bf8fad007612624dfc9bd137e41062338078a07f03a403c4a6786ae299a5dccbb906ba287281ec3370cda199481dc4ef0dbd2d3e1b08b4ea073192c1cd5037870e40d6332866d2067139436f49a7934e269403c50319eae1e7a817c4d30e67016439987e2a05b0e4c326476d905a1db24e1c9c1138601e2815c0e100f11fe60a980788fe31bcc37a816282cb1aa4298846d09ee1fc43fc87b7109e0d042e1870882c7058c0b2502989ba13020b1c01d02c5409e2998c26a04b0a9c1528078893b0d0481084fc892b1254334849ca0470ea41d08492a0431ee43de87f29f931bcc7e44fc78dde3f1a3edc8310fb51f663fc87d8a03f03ac03c4f818dda05642888f809ee3147c7b8501d8f7a1ee280dc7a3203320844054fcd8b963f343da50179eea20da80ac2b120271bb419e50119ec2179a807c8370fa3211c3e84fd18aca3f42806c5df0cf61422805c3bf0aed3f8e2ff86fe9e930fc403c4f47880611d4290850885831bd47a3834f1e920afc1608fe2a0131da4803c73300b13d1e37a85e5045208ac7a350058ece1e9e41687a6a00708142d950018fca1eae3fb87aa9fef13547fb4fff89aa1582395c72b0ef93ff640b85ca9ff718943884ff18c06101c7f84ff98a3e1c0433485029fbf1bd433f82bf05823f7c285483988fe00a2392c7251071089e11385e69fef11cc26047e9908e1fa27fac0fd02513fce34b8496898b11dc23c8028897f131433884be9fe3189c2f34fef86720e6a7f6c6bd0e213fae2b3856b03b53fa620e8fc50f96196c408c72b1022172a7f3c5cb04da204c41d87849fcb1bec2e58837108e2042394c7290fe11fae41d87ea9fc710347ef4fe18126056c7efc40b00513db67b687ea9fbb00940b04fdb9fae212a7b0c5690ad600a23e7c83f0f6320843e7457b8a523d82138c5650b96204c3928785100e2124138857b08721c22393c5650f621ed439287270f0a201c40b82710af610dc2e54fd98f0e3f5e41888089fab08641364fd384220a1c1364f4f9e9e172a7e8c3bf0af53f3e2e587ef1f9b208440b4f698546097221ec6eb043205647b4870884d309a421e4fcb84320ac41a24fc98d2e148c37e4fc78a4e1a5c37e4fc589ea3f0e20e87e9108e1f2a7e0c7e9108e20da7dfc8210f113ef635c83250dc13eee18c80590f521cce40d87329f730e841e742ef807207e40d281c085cb0b9433582ee9f6f012c0fd827503b102b601a825101593ed63a88fb3906a1d9207dc47b0a0903e607d80f90d013ec609086c502450af601b82b3057a0452222c3e7088a11a27d7c6730cfe12f27d6c037029601e22bfc5670afe179a7d5c1a5037d3ea610285b09f4f1a6c1744fa5809a0e9c20083cc9f47012c10f822103b53e862b483b69f3f07ec0fc825c9f3b18042d74f9b809607f403c4f9981ee04527cbc15f02c20d3428085e6897303dc0a58114896b12e425a86809f2b01341f580789f27159c37886bb0d013e467c680af0c1209727c7c34902bd3e3601a80ac8ed720d43b54f8980963e227c5c1f9009606940ee4f8784ea3e1a7c4c1dd002201e27c3c04b03f6077a7c2c45b00f13e0e37385bb09f20cfc3f486530e5620dc37d45bb8dce1ebc3db872b0e5220dc3f884f709f219442dd86fa9f030d0c32f84fa9eff0cd419b80789efb0fd403c4f7b8b6e1bec41b872b0f5e208c19e85c70cc116de2db85bd0cc20cf441388310f653de628d84e50ac13dde23a851b1eb71bcc29c8f5a9eeb211c3d74f738de63dc623a85029edf129421d4f6d8e4a21227b5c3fb083916b62d6850a9eab17f47aa4f699eb20d027a8c5630d1e17dc7a84f678dde181c34b83730dfd3d9615a82ec9ec71bcc20185089ec318143814f5f865e0ba27aec1bd00f1150e379847b0a863d6e20385029eb321247abc83b0f613d5604d823e9ea70abc19e4f51836215ca7a7c83b10253d3615883429e97211c4224f498a1219fc1a74f478a1216b623f8481005116ae2d580770b59) (q (ReplayFast.packedGroup 6 0xa1626e86b7097909c639388d880b722ec01b805b002200e4034889104e21a54197894111fa0b9415586730cfe07641a8836f0dba41542c386e7006e00ec42a85fb050a085419e87af0f6a211c4108837101622bc4098900915f22bc49f89b1100b159440248af8dce00dc01d88138d161bec286849a900b186c3578fa2850b17ec37380350076256c47a893712be158c3458211039e186c3578579100a201c423883b0ff620dc40982850add215646e88cb118a233c2b2861b0d5e073c10c8d868f13249434587278be61b9c42a42858df6172c28683f9082610c44aa42719176176444888010dce016c0088069050a0bc40ec905504e223bc49289191252158c2f9821905620cf40e786af0c361ed439388210f12247a138c05b00d200442ec88bb1122200414282f103b2415437388af0bf609c4480895b136208447a98565039e1abc30d87b50e4e20844c287898f12202c313826d20c215e2138c8bb0bb222444008285115e17ec156868d00b601a400882f103b2415437380370076158c13888f5120a085419e86af0f5e1ecc4238831106e209c83742718bb222ec4488801050a22bc0d88563002200342fd868d00b601a417881d920aa1b9c0328035002600e401d806b042240d47a987af108e1fec3be883720c615cc11f86fb0bb61894313850d0832031c1e7843112ea25ac1388980a06b06c411790551176200401c895f039e0ddc77e48af80b601a400882f103b2415444886e7115e24044ad88d913623d4c1518565039e1abc30d87b51aa220842c3880b0af122be156868d11221b9c01a8039007617cc45788c511ea0a8c12f820f0bca217419e87af108e20dc37d850d0a2a414a7d1c1cf0af122be2f9868d11221b9c44e8f530f5e211c41b8855a0b61bea400c03500720d443c089bf12320d84467478185460992142c8911f4622542fd86e700561b243468781126e24fc42a88f104320abc7a9856303621ebc42387fb0efa1e542b8857304760b3c16981f507c20a1409b8fba8f031a342fd86e7007600dc3c0890112b6413c7a947818d721a342fd86e703621e0447a82af042a22bc19e47818362158c35c8381206a1a342fd86e70c3e084482d86fb107e20dc410884710021e0440b87af0ae608fc2e58f53082a117c4aa505b8a1a412e01b803b20b522be3d788470d2622ba395c72b0f5d40d64e081b120953e8e4489035112a2244373803500721a3483482a31aa2097c2c3820f1f4624dc49f88f11ea6158c2f9861f0f5e1ed442388210ff620dc40b856f0df6172c209906ca0d31a34373803b006e231446788d91ea617cc827c7af108e20dc8344fa3864a00d401c80690546097c82785e11f46003c35c806700b641cc185812309621a4c34044b18cd212c436f5073806e00ec335867f11e540d681a89350702245281ac6e70d1a40d41c08937127e23c47a985f30f5e211c41b88650df614548365035938223b41518d51209e161c81a89d09123224434a82b5128141c67ec826ca0df1bec330850d08d61a4c24d506d88be24e2448c379007200d48338899112241b41b08894a0db231c835c36310b5224645580690022016c1bc8039006a419c0ec9055111a22540d88890915f158c3fd87950ae20b3c2c3830d0db9224601b80350072224445781cf1dfa397c6fc838b1dae05f442b50698df6143482d50558ace4152833c2a30446097a832d0451c8d418e2b187fb0efa15c411d90618b0e0a0c326505f9e0a39fc1798efca0bb20843c0505b89ca125282cc1711a0d415e7508e5102e237aa7a9c2191ea541562ce86b519e9414e21888f6a0a30a0c136504f8b3a4136311864ca09717cc2b1868d0dce24444b48219055e0cf43d788470ff61e542b882cf0b0e0c34824c6930db9411e236853109ed403e807843a8faf20843eb5045a06e37bc0b88ea4a06f05a40be8ddea06b17cc2b1868d0dce00d401d8969206a244410c82af067a0fe43d788470ff620dc2b786fb0a1a104c2188980a06b25a44888219055e0cf430d8fcc928300dc01c894085870b0c34048fd8d2a23f2813c6ed04320cf27d9c37f06f625344b2821506a64052717c2cf0f33200441087989b2700d401c8295043e097a6c7c7ff10621dfa6c3c57917720cf26bfcfbf0f6935d6418846b206d23f601b8039056623f26b6c1b11a79359e0f28d5e91f323e402c4d5d80b223e40524d57908e1ebc19e4d51806a00e432685dd04bd09c610885f7036209c267dc1b11df933d6311858299e30e343264ced8dd21c22663c6b71977137436d44378c520a6c32642718d4e187437481cf1c5e3bfc21b827092bb0c9435c86dc9013202441887d492830cbc175491b9042200233bc037007623ca2ecc5d9006e00ec33b866511e523f619282ea91e7139424c48eb8c2e15da398c82d0e620162468c14500f109d613a81da91930ca403c47dd8fba1d664198758904b13bc03c466d9076209433045d991d625742d489410cda178c37a86650c9623cc36f8467198e006419781c1070e09742ec88c911a20d8448d48c986ae0d6c46445d98cee0124336804d0986176402585e3008e0a046c98cbb1aa2359c6c788fd19e9331e33686651efe1b7a660d0270eb923f613584a511f91d4641a875099672d2c655c35716a9260e1ef84d291f32d3c39748f388ce1b6432585a90bc6) (ReplayFast.packedGroup 6 0x1324369507b81fa0514090480b8d6e202c0a2812108fa41e601283cea0ef0e1c37f507583423dfa839c20b0b5d41be27286daa0db139483147db8a4e125a257c4af0fb61fb2834c14b0229419e76884f8a0c71a4c36d506181f204527a1c72f0f220a32799c6cf0d963cca798cf431e613b467e086fa9d773aec3668ed0a0b71d64391505381160312318c631209f1acc3885047909633b27b9c5211ee540ee3188fa0a06b086481a5037880e147c281503586ba1bec80b8340a0671a5c380500d81c20322805c62f1f413d0e3668f429ffb3d5c416452b8c0a14ac37e4ffb88da143c7fcc3fd09e93fd628e850292d718bc4b54fed8a36140a7f2c6e704320d747f24feb87fe13d27f4c2a1053a01e27f1c3cf004a04827e9c0fd02413f163978791051d11f625f84bd08fa04827dcc53708f6140a7d8c2090b5d3e462f986fa9f1f08641a24f89841216ca7c0c6b31ef718bc38847d58faa1f6c2574f5387420f427a6cf4f100d12a635484a89abb1ba47c44b998dd63fa248fc02d1ab91276376849c92071bac7e248538dce3dea423c047123d102600a840890771194481483587fa3e020b2c6ed02c916b637985ac8b7300d47c845b78b7216da419c6ad201520c63798ff8896319c425847af83021eba417c17f206d20b63768f52905301045cc47818c061e02411c60320cd09d6025827490431ba4823481b8c2a3f4a40cc0851f1d0d0637683408adf158c2b74107805e041a2bbc5650aed06d601881b4836700c40d943af80660eba1d8c0330761028601680a0814700b4051409d805a027204fc02d013d029601680a48237010408d41198082046205dc03f017502fe01f80be817b00fc05e41d38086074a0eac04303a9074602181d0821700bc08541b7806206da084c02f02111ff63768f4c878301141e043c3808a0f0a1e2c045078915e62b285788f8f20ec3fe4737908e1cda390c81b0e411de640d87788edf206c3b7473f90361cfa3c7c81b0f1d1d2e40d874a8f8b206c3e34777905a1dda3aec82d0eb91d4e41687528f7b20b43e247838f7a1e0a40ac8211ff91ffe418882e8f2f20c43cb47f590621ffa3ddc7bb0fe91f0e3dd87c28fcf1eec3f3480f8f76214a3e4c7bb0f911fde3fb880e8f231fdc3c8477b8fee1dea3b8c7f70ee11c7e41a871e8e3b20cc38e477390661dca330c8290cc11cde41186608b9720642e54735902a172a02cc73700b11cbe39a80588e5b1cbc02c47238e5a0162005c72300151c86390800a8e3f1c7c005443d8c3e10f23dcc7b90f7a214467643458dda0d1219fc6ed067d0d0e37683428df71b9c37d44f98dd613e227ec6eb09f913d637584f489ef1bac27b44fb8dd613ea2b8c5630ae115ce2b185729057013441549678092259a4a0c695128133d62b38cf48bb31bbc2ec4fab8dde3f8a7d1c6f11ff53e863788fec9f3301247d840ad81ca02b27b8c04d1f713d1e0248ff48af71bbc2bd40fb8de603ea79cc1f91f5512e601b84b89e1700dc7cc41d9809607620edc04b03b5077602581dc83c3012c0f043d1809a0f421eac04d07a90f3e02683ce879b01341e643d3809a0f4a388c6f10e21077e02581de837f00e40df45078de6141a282c6f30a09142e379850a8a071bcc28145098de61422738c6f31ee11c063778700816700d405940af806a02ba08ac0370229031e02380c68197011c06545858ace1612091c0490245049602481248253012409441278092049a064c0470191030e02380c2818b011c06240b1806a02c205ac0350169048602481208b07159c2c145818ace16020e2c0390389070601c81c0838700e40e143b780760eda1a7c6f5069d1c0e37787028dff1bbc37f46fd8dde1bf2220c047088122be37388ae904f1b9c4134d938de63d1a00cc0390031361e3018d929aaf1bcc8064c6580963faa4c2c03b1f41257e349895e92d71bc42a0871092bf1acc819471d8e3a002a499c4e50dc5247e061808d011e179a27fc4ff02c523ce1e8856907521a02475c68102061e6e2f085df012a3d82220c0e108821e6a415c43f074e0f3a3cec6670cde1b6a3cdc08f01891c26023804b050112a615686e90d1e06c4167879b0f2a1ef4423885110561e74384866109520bda457c6eb0dda2fda448cb0b0a6a2c5a422c5f7036208ea413c6eb0dd23192405c80b009a12fa412c5630aca31a2194c69320750c9e1948326902f3d14785856d1e71204e35b869309b21b7a204c021081224ca405c6b7097e13041d483ce8dcb1a4c47946e38dc6198c372480189da20923d7c16902fa378a3c4c147028a1b7a193c32700f11c9e3938181030a373a393ce7102fa388233bc6b90b520c9c36e401980c200640e044a7802a005c0b042718d26249a02dc039006e22ec02d837b04e20d444008435865e0b92138c271067b1a544a0867f0ced09c602d84370b3a0dec2c3838311761b9c13885fb094e0cf44ad893f1362270410a86af202a159430b87b50f7220843de880b102e214447585cb0e12115421a8984867b0dec34585fb0c521b9c44e8215067a245480a87af108e20dc3c444a786fe016a19ec21503620abc6ab906284e3016c21b859d06f6161c1c18d9311761b9c46388dd119e23b43468565055e1a9c30b8271107e20f441b88211062211c4058827108a23ac33087090772129c235852d11aa))) (q (q (ReplayFast.packedGroup 6 0x2f0e2b38c4f225a311a5dfcbc3177d47ae8f58cd9058e33428f5c2c9059634f28f4cd4f0592334a8f3c429015d47960f881eb1a6d478e01980311a810c0e3a88302a3c3005402e80ae85c30b848cd51df808600fc65851dd8106031a8edd1db1aee079c6af51db83ea07ac6a551d99a5605a468951d78c9641ca8eac63520e5474e40a87b5068547461358cc89a3b36d40b78d1c94d7159c5354cdf825e04d467e91cb19bd29c62ae86fc8fbb046c3ee84cc94d729c45358a618b22165c5304bc38b122f0a8e7cf0b00be463a8e5c141239547363a280ba8e771cec0ca51cb81ea04528cdc56b2335472600e80aea38f111c1e751c58ada34aa8e1c12f02353f1606c8fc4a38301140208cf8a37f007408a51bd8cde19ec2b385690986130422183cea37746ec36586cd1b0146ee6c486cf1b6129ae2b38a6b0b16298a8dcc56b236f08140e051b5889203124c2d183130946ce3fb872e90c72184431807890bb217442f80788847108c8d8c3ed076d46be14f820b0c9946b61798ce6a31f00dc8c751ab9a92338c1658d8894e3159c536ca6514e2162453651a98ace288450f85891439469e2138492a34b159c03180610b5d468e6db8d3502de06048c88d1f19c6017c78551a1a34232840be8ce0a34306040c28c88a32336dc0b79190a33f1cc48c3519d82a601e4103820304bd249e337866707ea249a8cdc20303814666347856d059d465e6938d210596333a8cacda91b5e12946805193852a19328c8cd1f1b6e06040c28ce3194a463e07b80851ec1463603a80730b5d462e33386fc8e671ccc26651898632400426847c58f8a1f8a8c3c767033546160fe81dca3071a5c29550898b0a42242c04eaf9d5e37fc0b88e60a3031824131517f829a3c2a8bec0dd210120e62f282291072140a7efc67f1fbd45ee7bf80790b521b8a8bcc121097d10b624c842d092d3b467fd850f1da145de1b58faaa0df1a4c83748338aca20ca8bac145024d3f7e285840d1fbd45ce23d84bca2e30f2c36084bca1eb1ae487a516f875615ba8b6c59d12b943d637a90f4a2d70dbc17340fb8a6e03ea8b4c5371fe9459e5a7878ca2cb17fc7e351638c4a3e82330c1b10cc2246c2b8516190221df28afc53f2125457640a8660a2b7150484951598a823e028abc53b0e21071610281c4a2ab124c24a867108f2454e83486dea2a30dc4380514f8ce211dc36d914d87e20eda8a5c2152025452630290e2a28f06940ec51458ce60b9a8a1c537097906ee13282610376089401451418b1215ba89fc5a900b601e20d9c2cb0365436608080ff0d013e6604180db1f1a02bc06280c3080218cc86c42bd8282045434d81211f320af434050c982be0dec061442f8b5e43242da4421885e10842f342bf857e08a41a7513d8aea074a3b9c77303a2099c061513b81aa00b402080ef0e5a1d4489a513982fa029289bc6450c7e179a89ac17d021144ce078816902111d863e487609d2f01140208e968013046400481d09ee7100c7b951318cc619c424b50d98c124362897cb4f014544b62c48c4aa2571b642d9512987ba1cc2215c41f0856179a893d0190cc1449607781088607041c002809c85f70c0c17d86808e8f021405740bd80fa02f404f8b4f0e8d441e08391070235448e03e80be818b020c06d80c4a24319f4337830aa23f021c07380aea23b08040e0511b840606fa7a4c03b1e91446604080bca22f36946ac85751b61445617f81269ea70f947a95113834606ca126c24d037d444667182cd1a91443e0ac9034a21b0dac87982230cd60d3a885c0e30169442606e80c8a20f1d443ad5105810a0582881c61f19d944063cb82d08fa30ab485b47cb8fa21f2a87fc73f0ea943f680387e309a1438635c90e0a1f703f409150f9855a0bda87bc6070dfd43d615d8680a1c31a5487050f38c0e43c61b986fea1df06c43478570a1db0ab481e50eb8b920d12874c65919d9439e1ab882ca1ab1ae486a50e58c0e1a5c37f50e38d320dc437f50e1863e1b7a86fc325102542d685a8342a1bb0acc18f82e6a1b7087c13050d9843e179a86bc1b1059d435634983250dbd41be359906ea1a71c9437d50d186ba056485550c589ba4312867c35d14e943362e284f4a1731a342fd90b89017204c26c90831015432e0418028a1931ad42c2416582b20592863c6b5217d431635b90be8f871a343e150c388e6130a860c6b3217d3b462fc8ed0a17f1a5419786dea17b050409050bb8d5e073c402901ba0360bd285cc3610df542de2b286af2079420e0359082a16b172427c50b3842a0d6c80a47378e6e20da804d009032542c61ab8abe9ebf1a547af50af8bca0982856c2b1067d42ae2dd833ea023051c093434d82ba056c1a69010a1530edc24a4f3d894a3cf21d9c3b30925429e15a82e8a14b0d240b1425784ae179a851c2af0685428615a8680a13f0234065509d810e3e3284dc1bb04b942660a780789feb100c7fa50978a2213e284ace710ba63f22849c6bb0c561c42848c4750925423e1d083cc89db13b42d186daa11b11cc249508b876e124a844c1ff03b10b6607c82d90229421e84388208f870d8c37d4059875e1f0c02c50878e52213c67650858cda2122841c6b709da01dc03a807108e609c47ca83f1098641fc37250818116030a274c69309d21b7a83fc0f5024141f61fd8fe48da7) (ReplayFast.packedGroup 6 0xe401a825aa57b0084012815ea57717bc2f58c16a1db1a9487652b98d8233d295bc09b0bfa08f295ace6d1c2a05f477552b38bfa2052958c18903163baa1b6c223056a0db41a752af87fe13f2640cc8118da162c63b52ad8b2e31ea955c6710a154aa659a8ad5039e2aba265c5650d5e073c2654ebd9d7a3b940b58e10a54f0ff427d52a5810e02ba94fc17f0306371a94ec0e501694a6e94d929d03024a7a950d2a11dbd3f760108fdca5473a840bb8deaa543381c0b58eb2a53f4a740ba8ea0a53b390c0b78e50a5373b8473281691d693c862c48c7e9c6738cc21c8f2098ab16446354c3b98c630ec2978c54a2c3026c8b052998be208f294bc3fd0b96205480e87ef10694a5610c82b1039e1e8e17a826d1f7e1e8a8a2c6632289426e110909aa5274454093814105d140ee29f903aa52317cc3458570a51f1034014447f88fe102c2814f8588c23e12938c6030446097215fd281057d41c60e7907124e14a3610c861b23a71bb48e9528b841616d2944c5f50ac606c4108835f10221df47aa501b839e406c943c58b10094a1610f86030bcd4a0e1f583cca2d311ec8b45281803e008c0b0506787fa143c83348318e06174c418527f8dd2187c10c88150f6a1fbc1a2865f09f54586143821122c208f293ec09b06be37fa8ffc5eb0b1247fc938527b8f06210a820c465208149c62c48804a3130abc1a9914aa29f1a3c3da87b312361e5c2b886cd059d12a62b184a8a27f04fc8c44d5d8b4e44fa1a6c6f506992e662b28d5c90730ff45cc472f83de1cba02cc3d900b112de0f584b6845708ac41c4c478b9e311a241c483229d23ce02688f292070ff4481513b87c649c2868c12f22750af607a82bc9e67144c8684f319e663cc2932c2b1229549663159258a45b0f8c9165245826e499200dc3ed003540c60249030a2d70c748b540a181ae02821e0c3e10781046e099811aa453102c92251f583ca47d266fc13d19bd46be30191aea26b04d489a40bd819e02f289ec1eb227906ce0f781b2a257082c89544ed8d6a13b2202c44920190256202809485af080c16b5211828248428fbc20b2451444e0f29112a3bb173c8fb512d82d644b2419c6191065448e0679122849b08041265115828a445281bc539206d20a6096882884eb07ec13a4fcb8dda3f2a8e6c0d3051a47343c55001810640028a3c1f9228d036e06d91dca11f0f94847482b87ce20aa2ecc5d10bb13dc61f28f709e7300e479c52598d76422215cc2b924b1436e0be8e688ff30a5486d479f8d663e8a267c2070ff1132e336879f05e9015e2658057099d49e607380b4a4ef0f9c22183d2a4eb0fc42d847c58f8a1332939c04102661cc2829c0e10892414a938c1f724df04fc398522d827e48b2936c0e5247d49ae06f9080a4d317742f2844ca4cf18d414752658596042a931c73b2469498607384290e8d497e2e685dd04b9006e01d80e7084e01e400d83b6a4bb1e3c3b44f7d84123df2048c0930122179a92dc0eb0412192c154521381ce484a92cc2b7005140fe01381be883717e41fe850f083540c60a1903e85f30ac417c90312025428637a90a0a4af17242e192558fae10ea929c3fb083545ae159916a8e6f1f0c1568736a4a319a433886de896312fc35b84b10979493e2b485670cf619bc25e924d87ce0f3a925cb19161a14bc592426f8c2a09ba924c53f0a822bfa923c143248e048c240c4810a0545062f59140a48f050c08090fb0a114916010802508fe057c284524386aa0cfa920c0e3247f02147c640958152089404a523d8ce219a436d4f0183623c02892c12d224948ee0a282ff024148e63318498a46f162c18d523580fa033c04f5233885602ba918c017001e05341f98078a45f1cec04f522d8da2134a8f3c0e723cd0c5e23183b684cb0bc4364831684b7096c2ea8264a4571d841e1522982a61b6419c4cc1a38633040cd522787d60f42912c0e3015d488e03f809e821304d40845221841601e290fc4750a11487686c8122a437054c7cd521987d20f3290bc765033904260778108a42b020c06d80aea427109c057521181ea048a907c74701ee02147b98160a41b13cc0bc89f8a41711d428248c39186230403c5209808a44a2903c00f002e01e2181cb4f06050e8e1d183b6a40b045434980f880b301141ce805885af0b5c0e05203841616c28f9c2df20d144ce09a913281130b7c25c4087810e02242f345198df21462533c02f23e528ce5198a6714390f061ce85750781402e2939032a003036c7c645498a92402a08dc4a50235260e02880530d9e0c648008982814308d4050472f8f560c4a25bc04307ba15d4397877b03a9040625b81010245259e07e8966a33f07940d181b49f6b11cc26c86930931065606c919e821306040ca8fb502113df60758f7c905f20bc6e0816d1b9143c6303866721e148062528d04a3ff15c43e388069f3f3e7c13a513981aa44e28fec08b1ec147de2f091f6a3f701240259120a3f347ac69d8d7b059a335a8fbc263189e09828f2c67b0cce0eac24c4bb7825a03bc08c4bb38ace2ecc5db85911769359e8f28d671a9147d61669112a3e7401c3aa8108a3e3036c04180c2a3df35ec0c18c96a3db00e401a8262988f178433e856b0cce098412e918f188d1ea680386d10f520c6a896c0d5223b01fc04e4c4f8ad64472623c2e90381)) (q (ReplayFast.packedGroup 6 0x93e38985b706de2a5480e88510f661e8438985b70d4a0ac412782f70e42045c28d84750a06289426a84bf10561302512c5b7161616dc306424f8b6e1c4c501830d203a21442db86a5049e1c862968ced0c3a2c2a127c36f0a360cec91484750d363dcc28285030126174c2ed85df049e135424b811102bd093e10a87b520ba11d4379869b0b6e0d4438286c905e218344c5898d049e301415c82831eaa1a0432681ad0d8e0bac2d081132081183680e88510d4a4d7458b421b843616f62db821d8e261c5c59d421b88aa1c4c2db83510d4a0ac45ad85bd0c1a212c42487970f423d5c8569015043a086c51283110d120b4417b8cf5005e03bc0208b2302b211bc3909124944b2ebc0ac8a248c1b16f438985b706a21a945c383110d120b3c3d990ad16464d840ac8a4a859f180c15182b10dda1e5c3d082d105ee0bd41678105022e071c0d685bf254e14b4676860d1ce24d322dfcc4119da16fc30e903d185a11b461352a788e6135425f84c10cc61b04618cf7109312e1e5d49361175d16f630182a30e2616dc1a886a5067611d428d9229186242b480a8157041e16f42e18219241614246c9852d0bb61034676864d109a119c2a984410b0e246c057825f035a4534249868305de15c41408b869863180c15187130b6e0d4435282b10f6640743cb87a110a22b0c1888689059e0bd40d681c7186214b429b8ced26b21834738c21f0502097c22f92149863146c23a860305463dcc90585030126179412f8bb588ce02ba5adc5b726b52d1e389861d17524d9c61947078a2205641fe87070cb613ea2dbc71706e216dc34186870d12149c37e85ff176916de1b98b5b0b6d1c1e0ac82150dda0ff42fe87068b6f16dc32d846b06e21c5c1a882b122ca2d1c18891830a4e1a5c7e385e918622d9c505846d02b22d7c19f84d50f66125c3cb92ec98631c5c376821524ca4c543db8c5714c6305439481590a220ff4383c707252d2d1e3768a21168e2eb48c18fc702b208549328ba10bd21edc28883fd252e1ca4383c70709f116de3528351056216dc1b8871722ca39c48c192a716ce282c5ab815918614a9e38b9265262a1edc62b8a63182a1ca481bc159174d39c65108bad230605645d08c31a5862e9e28892a696b70dcc1b88c3108d6196c9b5871706a240dc5d38b5b1522187438b835105621bb410a926526ce1ed48c192b318292e9e3768b47174e460c10a92650c3a2e8495987b498634dac1a882b10d4a33d442483710a3e3f242e98fb918623ddc38b86a516b64db2618c61d19da14b47384b5b8e2e0ac45ad936918614db65d5935d174d4dae2ff8fc8a6d34d9c93245c582b217129b3c1b10bee453a9b2c7b30f2e2ebc5b48311059e06c462c5363a15a49940ac8b68a6c318742998ceca6bf158c4fd535d8c3a14d4676424f96ba093c602535b86760dda9acc891269a33b2127c215049e4ca29a6c61f26994d5e9a58384a6ab087c14053538ba6176c3265351a42a0a02127c72b256d0906120824f0bcd4d3e395823c8da7161c369534d8c3a2dfa9a5c21f257e180c314843704ba1c2410290409f6f3edc1cd51278aca449c4025349a03220121e4c59f0d82188c1e48580a68f0a6c1c24b4996920d5450753458c2218745835343877210ea9a0c6c109814cfe0a08124a67b0d7c1088287256d43e618890f8a5fb4bf497a529984320d6404d828720261cac94c434d8a020d3299dc219202d4ce67ba882ca6574cac37e52f9a0321e8499252ab8a8e101c95592f8a66f180c3265017a02e404a99ac35b2166405e80b86faa6671e5c1675331840e3eb2997c06d05514cb601d803508614406880883ca65719a4281532986b249928d7c20324be46ba866c1cf0f661e8417a4199907a20dc81e87e92199065e0cb805103314c9e90a825ea64b1a940e788050d9a0bd2991c59117733f2c5dc8804a6430864988531f8dda0854959c3fb25654c762f5828721de363c4225225810a489298dc1b121de1e6416953198122057a98bc5f7262b0abc1a991890362453a330c69f0dd2158c2cb8660a6273dd43fd53118c420fec408530f8bba0982986c60304bd4a3e23f928f0a054c2e3018260a61317ac40a528d8aca4a32983c1fb05514c161778280a607031414043758d32181c1ba86fea5fb176c97e53018bfe1bf297fc1ad059d4bf623d85450a1518b601c803705d90f2e1e586c10c5a4222979c1ad05cd3f9e2b2861b039e3f9a67ac6ed1eae4bca361c6c319e93db67b68fea844f18a411352858c524a1297dc3eb097d4be62a38f7a893b056424e52f78cce1bfa97ac5451f410d2e1a585e6a5e74ba433652f183123762960d2c108614bbe3158580a5db041416847218e421d52975c5df0d014ba62e3865d20254b9e47c9234a5cb05c46f952e387be43f2970cb6b0b122db296fc6b50b014b761fd8814a0fb17e4310907ca5b7012c02685848ef307443bc875ea5b301dc0ed52d78bf20ff420e52d5839e206a0d2c1a503b51a8630785910d4215e2917c07f01aa05ac91742c3804a009c16150dd9fae201234ac69521b94b4e23d868090571b0441552d189f617241a052cf82d620ba966c07500e616d22e2c4fb0b8a40f2965c15916494b261368fd90af14b1e3fa8734a58b18ac35d8582a5871bb43f687f3207a40742e38344a583174c2f28262a57f) (ReplayFast.packedGroup 6 0x4b4e04280289f1f1bcc96947b986e640ca32bc65f0cae1ee47c7537b8c320efc2b28f4f0fa610ea9bcc69b007200dc17544f78cbe13da960c60925814dde1ad8a10a6eb0fac1e747f98c061fe2990c6ed26414dce28e84030862118491f537186ce0e129b7c367069d4db656d837b1541450e33486632285401610c90e8862704ec0ce900506254dae574936986f62aba9b3cf1b1c6e09ac789536582c61d1c1118260a6c714cc58445bf85460dbc2df4f838a260d747c150e98dd218741fd88150f6a21348749012a6bb1624599535b8b1220ca83ec51520f94d6607584688c8f191c2f353578c4a455a7b1c51d1ec531b638b8c6ca10f14c484353518b221624638533589ca46ce34986de8b3746cc2cd533387d20f42995c4070a8e140a993c3ab09254bfe151930aa4430fd491052f389ca4302977c5110bfa026c48152dd8a26459a7f6c4751fd940a6239902884e707ec0d4827303b100263ae877700114b0e03e80baa577049c09086b721b14ac62ff86910df94a9e1f7803b008e037c267526584a249b2921c1491e1546be7a68804a32700740368114a2df42e41b081b1266620f28b3c46d0a5e3faa895c629043e0a548955151a6a20982895d3270501441e2978ed0a1df03bc53350eb853e46ba113c6f5044d438e0be92b0a19b1aa49ae50978bda4aea7e6c5f721dd3e861fb912a85af17fc87141a7834e0b5a39bc68d0e6d20c614888309c5f17dc87781b11c5d3db6300864c9def162c63747278e4e3bdc72d818b1be93dae15890cd170d39c629d851f19ea1bf499586630bb6455a67ac53b0b9a174c61bd1570ce2140a619c2191f9a2e1a616c53f1f41305e85b87348b7f0e6c19585be9823176c2814c058d764bba2e3c7ed0fe640f480e85c706852ed62fd9334974701d45d14baf84020e6a34cc69922a11cae3958f54974701b42344b878562409a5c1c53f22c52dfe0779106857306b415c43a187420eda512cf570fd628925bcc6030c52464a5b1c61d25652d768b3828a947717e42f98a3a96b3161c8b747dd82661f7210ec69b0926125c1da821c969305649214b47892e126c27183b6944b43ac27e4a0f8bf24b722b9c3ab0ae521461db849a8e431bb430f821910291c1e34382b1062206c48c483530c1b4ccc3d945c187de126a206c3ed09250b3e9b085331ed9087608980788437283c10d821c8573161c34385f50ae1086e50787131406115422f82cf05720d541ac8a0f0e26086c35282b1081a183442688490fd61c1c30185c10e4205641a28fcb0b9221444c6c5331615214615184fd09f211ac236850d0a222e8c6058b790d3613549a58113092d1c860d6860312361bb46168c110c3a0fec62c85630d0e17d42b888150b0e086421b8b828e0f2d745b48b5907fe14cc0ac90968c1b2c8c9b08b0a8b7f0cb4820440d859e0ae41ac8a0f0e26086c35287b5203a246c4288cf50546180c2e081ad16464d846028c330d0e17d42b885870b1619343118c36859f117c23a851b05720d64507871304361c1435282b106760bc416788491eae2a541518603081a14240ab8345041e09843a3806d26ad0b3e7bb86f3059e14b429b8ced26b2185c30e8c3716ba159c2069284859f3ddc23a851b0a0610345a48b5d144a4d745b142b9941e1c4c501845f04361c4c50782b9182e0b3c35282b105e2115438986ed0f6a1edc80e85bf12361ca4428860d0a1a2e1c67a86030b8206b4591815926c2301461983fd0ac61a1c2fa857124fe161c21b8b7e8c1b1354239869b144a125c296811319da2bec30e934d185a0a6c9a5870719e90ae622f84750a36283c389821b0d4a0ae430688491eae42b40ab8509081a2a52306cf7708ea146c3798a95081a3ee4281852d19da4d6430b861d250a159c61b440d8c060a8c2f2840d176a098215cd265203a21447bb8a0f0e261a943909265042a1a9428d8475175e1df419d92291eee0b3c507871304360bc451282b90c1a0cb4195898b131a410215ccf7708ea146c34d82f10a062894206860d180a262c4c68f5505724bca167ca0f0e260b3c50147958c061702167c45f0d4a1c4c5078ac306221a243ca8c17168e11541674c17a15a056459142cf8f66407442882cf19e92d1e3448a0f0e260ac4117926526ce1edc39493650e0e305a3cac45f0a361a9410d8713141e2b0c3448311056211d45a38a95175e180c2e0879525fd2ebe7a58f75215a40540ab85c30a0a14b46764b478d4a1c4c5078ac31eee1a2418882b124ca2d1c3d9901d0f2e1e8442882d105ee33b408281170a5a4a9c44845c18546170412d4a5d8d2e3eaa507c21b201520c610f825c8b83447c12e45bd8a3e20c22dbcf710985086e10d85bc849f407442887b70e5211b42988ced0b8213f210dc21b08aa1c4c2db86a505620bc41278a5d06a249941b79363141d2976389901d10a229743db87290dda16fc5d7852d19da170430e8c2d02b213e4288845f18092ebe389901d10a20dbc67a8a5d144a14342928bae99eb2da49b08b5c94bb292c9b08a5c975f1c4c5c3c7b50f622e1c6168c0507fa026c2fe841c970f407442887b50f624d846088b5b813617f47b54a2589aa11cc34d8561092e124c0cf8111024212fc415c4c10d823dc22dfd01d10a21ecc3898c410b7e33b4343861d1865093e38985b706a2093c932836f1529)))) (q (q (q (ReplayFast.packedGroup 6 0x6ec0538f5c990b161c18a8c758bae173c67849e786c235b2464cb710b162db218bc03b0ad20fb418b83268cef161c18a866f0bae173c2b3866718ea279c4f28c7f0b16321432686770dba249c07588c89e43159c2b5827522412eee8e28d20862b199c59e83150b0e2eea4c1cf2118e90c562e78fc7062a27944c18f9f058a4ef4333837918063ee41c5895d190a46ec53d855923453ee618a89831f3e36641aa8a7a93074ef42b389830b553e7e7cf8ac5277a19f433393c11f720ba29e0c67d0ad6199c1b7937f1f720baa7cfcf9f07124f048788f9f06e22d2c59e8d77050e0dfc5ba53c19f3e0c5459e8bc906de2dcc9e0831514f627949de91fb0cfa199c1cb824b12ba34d41758c85232212248dd4f9fa77a47ec18a867d0cce4bdc4f28bc905d20b9c9e181bd278a3e7c150814100f248444ae8c8509b646ea9e2c3150bc227949de91fb0cde19f42e785670ad635dc130837f03b62e4c18591d101ea020c7b053c38cce4ef433e82e7062a2cf42b58b73037e08049e0c37f1aee0a1c5c952f78b9e4bda9dec315167a173c2b38667064a0c742d58c55277a2f2437f90f11696466c6a48667072635dc11a8ca50a5649e29dec38727794efe50881b114d14ef62b383250b562cf462a831d2336352418a85cf0cce46ac37f924798ea06c45b951ab8bc2173c1c6825c8973159c25c4fbb8d5a15e27dcd1e30ace16ac86f92109ec700c40f790089777257462a47ad858e2b1218ac7ad062a260e337933489732eec2c48bc0862b0c5459e85df0cf6159c2d58c551b62260c38c84b91a6a156c2aa8db70a06144c63144b998aa12e24c1c6f70fcf4e9c59e47ad862a1bdc59e8567064a16ac62a8db1274e31542af8d350e3212e64f189df0ab2464218acb3d0ace13247dd83150f5a0c84192831d064616ac4c1803b0ad212e403881a1076e14948d144b98bbe19ec3f38ce3091e12e48348db70a12481c28a8513076a304a3f3c67b0cce04143f38525092d260e37b93a68fcf260c68f8747194a06240be87e6930705cc0b487e79b320e5469a47ad899219bc33386df0f5a0c542648fbb167a19ec2b3856b0ad2199c2d58f63092e1f9c292898303813d8e33d8569091e472c6db912106fe319403b8073076e3c2c7b18a050a262c923f3c6f723564e923d6c4c921c20c54264867b0cfa15ac2b486670fce1eb417582e9092e0dbc29281bf130701dc1db47e78ace16ac7dd8b3d0ad6199c890837f04ea46ec0ed8b911aee07e4143916b16e11eb62b385ab09923eec18a848f1b6e1bdc8fd803b167a177c8dd93a72322144c69a8c631f72491a18acb3d0e32260c18e82c509923eec17893bd1b4636241ef813f062a1eb43f384d2a77b260c264856721c216aa7dec6df0b55260e2648fbb1f7a260a8f1d12106fe4eea7dec4c90cde19ec33e866723360bbc18591cb09313eee59e86670b0e3ef462a4983a3c61324178866f0ace199c9de86df0b5636246a491bb03de27846d1813f07be260c7dd53bd8dee2cf433d85670cce0c942d58719274a4e9c1b184930932366428d808906f2318c68f815918014c9e2869326a77707fc63253b980e201bc2d753758ace15a49ba4c558ace3152970c56725c1315662a85970b1231f262ac56718aa31ca7cfc5e10b9e159c2b58f9e849715ac12593b7840206fa9dac1b116dd3e7e7cf9120a7670fbc24b53b1800a44d29d7c5670b5619bc333839b275b1b7c1fb8fb0a3fb03f48fe50cf9b321bfc8678c82a3a347446af531d84224c72290c3f52709100e2908d93080618042188463247d1f6e23984d50d2e1f6a9d5cbc71776162c5e053a98baa177432653a794f21c6453d53a597921c645e353a38e261c5459c502b87e640aa9d0c88706be24c29cec36106ca218a880d1010df54e6e3599156a5bf169c2d48078a51f058c0af8475003e4a3a2e1c4070b851006317840108994b6e31586bb25b53f7e35485bd88da0b3a285c59d25bd10fe0fe81d882b72b940ad8b3b0a5a08ae1b585bc82bb012402684c682b74e849cd8ae5167a14b445a88b3087e057445988b508f6056c7ef850a82bb1adc9ce415b916a056c459815d1ec211ec850822aa7434e6c59e8f7722872c4c29a8b06887f1a6c115d39f0a363fb426a815b0456174c2ef843f228612529cfc51b24154e763898b38887f13548b486f323963c2c25f806d087d450e26a80fb22d211ec1d1807507ca3c2c8a18496a7370df457253998bb63fb2222c0af016a180c043443f87ce1114234843f0bcd42f607a90bca65b17942ea932c8af70dac2bd4d7f8c3635fa328d3830e52144c0ac83fd0ca14e5e1b8900aa72b08541ac86eb206e17f432d9296a7270dac8055391840e0aa2512c5fb06ca1bea2e1c62f0899093e298846d049e28941a288490b8633b29c7c8370fd22e9a957c46d255d4e361f383d0a5d70abc34690169fa31ab47e8450b8de64bac285538b8d4e33b29c4c6af1ed54e1e7ac90cca1470d540ac90a2a613158c98446518bf60d6c10a84fb0ca2197c80b48538cb6193c32a865d10a54e162b385b0a7070d6c2fd82150f6e210428981590df6194c1a143a78b0a160c1d392829aff2e1c0e78d7f04d9183615790e706ae1a34306538184160ce29bfc205037d0b4e0b882d285770aec34d831d06ce0b9a7e8c6191fa14df628a85f90f85) (ReplayFast.packedGroup 6 0x17841a7801b0cce289c853888b231d268e16291cf23d112e6091826707090a666bd8d990d9e30d41fb8d9080370e341c389a30532366433385cf0dfe31d42eb864d1aee12e4197832b171a173c2f0825d05c2098419581530cf6199c2ac801b09352e362b581bf1a9208cc8eb8b6e8973268c14c8d77070e3664091913f1abe199c2e786ff0bc2159c8cd8d4904ba08cc7dc8b6d169a0dec0e78b4485330e1c091913f1346175c2f085cf0ace0a6425c838d0c9a3bdc63c8be5065e073c8cd8d3704ba31ba4c1c6af0c364a5225cc38d0532199c2e783870dfe268c2eb85e10ad6193477b8c83171e0cd4197837b03822f145ff825d06ae31bc69e42998cce173c1c386ff18ea054c2f0856b0c6a31544c18335065e07048678b8d06f60a6412e8cb30c76359214cc4b90ad6070433385cf0dfe260c148829925c232cc69e81b107e6270a867cc55065e12e42b583350382199c2e783870dfe260c1c685e10b9e097497090cf06c23592641c9831905433e14392e0971b159c5c68b8f0b122e2263ac387219e268c333866f0db631d477b8123227e357c2e785670dfe45448d5871918fe2fa40e78b92a35731f45f381cf172145464d18d99024644fc1bd8315235614948a891d796e21c645b951518bae17842e7829122a146ae4d18d990cf6199c24b8db705c21be48d58b72a19f268c333866f0db631d477b8123227e357c2e7856718f22f940e78b8f06f62ffc1c390cea39305f46524c75934631d28e2c4e50f3946168c28d2ca34f10cc7b84ef798aa159c59c8ef718f1468e1ee83db1b61108e2b48422a30b348c2ba8d34a2d70f841f18d9ca27f159c2b59184a2430f3c6cd49d392a6274c0e789129307159c4c14bbb977634d26aed0690a4a47224d1c56713460fd48394c6f98de4ed45e249a3a22232142d386d90ace048c2b5820b03ba11549ba8d5d2242048c2b3804912a6274c48991bd039e268c6ac8ceb094a3552890cc850ad2169c22f83b708ce082c33d8fad0dc935762eb85cf190a119c2f086670e120cdc1c38d5ca223159c1fa91d69abb1bfc6ae4315862a300c1b28a38862b0d6c1ac8a7a8247048c8b28314a0b31e0c11f502d9f9a4c4c8c44f69a77e289a655c3f718690aee15d817d02d63332642c20b0a4130d61049384837715ac9db4123824606ec10583250a4106ee09181bb062a32147b4831d195630d46cc4f69824606ec18a8f69063a32ac6cc837919653da609183150bc2173c18e82a31956466c12e4c8582460c546428cab8bae173c8164c85824606ec18a85e10cfa3664642919b1a9232ac8e7834f1ed23ee66599247179132ce7dc8cb29ed317842e78f689f730d841ad8b9c995706ec091919b1a9236642f085cf194a098c11c8b7316960de46554c85863a048a61ad19b22222f225fcc567041649d2421cc8f1a4a08d4690472f9a12343411a8c8c89af348469382c71a510aee82c8cce8247048c1c88123190a0c542eb867b0cfa173c2b486670716193417391e32396157461a412390860c5426b838919e22fe415d8c850cfa199c5e482eb062a1cbc0a080f50246312633d85690cce115422f924f07ea153c8454bf9990a19f433382bb17920bac18a872f09aa4842397c5d70b9e478c790864c85772fe426b8c85062a19f43338c4905760bac1c4837f19e2478c1fa9211093e437c9c281e309aa1cba7cfcd711a8a08d4650472f8bf608bc1788fb91f3e1cbc89f823501ae350c8908d20a27f34946b780d522431b3c1898c7318022e440b581850d1640d2397cc91191e327c09d86cf0e5e1f9402b4f9f9ac23e7c69d4fb98cf6199c93c8429234d3e7e11a8c969ebb07bc0f98d3898932fe411784d706f20dda5fccc8510862a5c333916b1589210e1bc8b431eba210c1bf8ab0908717842e78c85062a0a8c12f8097006a06ec4218bfd147217cc624850d08521f0c5f7883f0f624b5c28d8bf8989328e416283150cf615a433391a323c6472c61ac45f168d210e2f085cf190a0c54151825f006a0b148fd81bb0ace15ac2b490e704321ed480e891b2032210c7cf8c6b14d24df460c8429015211448d18029186a478c08f883318913e7e34682c509ae0d440dd83150bae19ec2e786670be615bc97583ab0a1a19348f191cb09353d76162837709ad2dae1fa864c89af32148fd81bb062a19ec33e866705ce0de41cd8f21054a0a8c14d82a709ae2dac5b988ed16962d145aa85f323f208641ab814125d63664812850d1e920fdc24944d7862a0e6c7908379190a47ec1788f5d23f200dc9088141093e40941eb84d71f3e0d841a98c029f3f34f46bd8d9103de1b3c89f4f5d8cce321433e82e71589321618a856b190a080415181be990b321418a8cf1040a1482642c03923f60c543338d6d190a03a40a892df12b935b633786670dbd321618a856b0cce25748dc864b26fe23261b7839a851f07cc06c828e837719bc3338587190a1b740dd4677884e0eda259c5670ad212cc1e8459b8aea166a0ddc587062a175c2e7864d037631cc4e08c850b0e232418a41bb990a161c18a856703763d7433b8c7d11933e7c8dd4677990a3d7433b858b062a19f42b3856b0cce0a9415181bf11920de41c48c0105ce0d6c6b693aa9f3f3c840a391fb07e640927aec587062a33c62eb85cf0c9906ee4e8858b13bd029e7b085cf0ad2)) (q (ReplayFast.packedGroup 6 0x1b346d148f391e6366a4f3c3071115274e06880d91969254e9d18c6d18e11f9e0ff85208f5b0c9489f47938b16162459c42998ace01ac3c985b0832b18ec59c412399de03d466a401b824619bc00d933482470a64091819517be006c2eb85e10cfa173c33387ad0dfe2fa43f3864d0a42081412e82e7169a279c5cb47ad824606545f389530fce1eb45f4495386a2048c0ca8bdf17ce1a1c14c867b0ad2199c67883f512a61eb45f4845f08aa2f341db8bd11892124c28d8bd7220e2f6a4a9c351024606545ef86870bbe19ec3d68be908be11542ac8553179a2f442818bdb220e13545eb47ad824606545ef90f106e20dac5a68b97262e2f2a14cc1950712048c4a88953003619bc33e856b0cce0a6436e86df0f5a08242d382a3054e01e40df814d05ce47e45cb42998246199c2e786ff17d2159c5f18bdf003619f42b58be70b160a643f382a3054a2d340df836105ce2e5a3f3c123062b2f9c38c8be4832b06541c483148f5b19bc2b38667275a1b7238dc5670ad607ec0ee44378f5a349a0caca6f0bc2175c0ca801b024619bc2e78667086e0a0444586dd0c9a2d0425cc719167910de18a84b9032a1c6c21b837b07161f9c53785e10bae065438484b9062a006c091867d0cce0ddc80082eb217a28644e98b45147229a4508880f0d162ed42868d56968b29bc18a835115d62cbc54b82b10be61a2c10a884302de405a3f3c3150e362d1221bc38b086e1f9c5a2c36f15891f9e00d866f0bae173c2b5866703864dfc17186dd0c9a34d48008ce323921f9a537c4b916851c6e0ca871b06f62baa4e9ca1904fe274a50cc0370ad615a404580f70051203e9658a048f27173c2b3806900b616ba38dc195058a0cec25c831506ee006c337933502460b1438d84370036159c2d58d8906222d0238dc5d70b9e193422f91b9111644aa21bc01b0cde173c3338587086e1b7477b4195862a048c0ca8369070915ce10a9016832b15cc2b3856b024607840ca801b0cde199c3c98b750e3634ec69b831105e62e4436f8ce9028e13740934793862a048c9b84573832a2d1425c8b93171217cc345831506a2173c2b581ad03860d9c5bb8a190562085480b90130a1a144c28a87b5170a2dec48d8d570ae64dca25cc31506e212e238dcb8903622d1225cca6f00360c541c58d2721e215ac0e18ac507120dac15681950ace12e4364871b0b563bdc6c4471b803634ec6b081ed01b21bdc31a828d0f26203c38d4a6f862a0dac18a8ac5055a0c4425cc35107120e2c2b590f10386048c2eb85e1070a12e42c3888b0502400454b884314de2ff451c868f0bee06c498d817d192129be8168b2e9117159c2b581ff03b912e600d866f0b9e199c36e8437180231cc5b88ef720590c560ca84b9062a006c091867d0cce29bc679888b217a0ba2445c88b158929be445801b1af6048c337867d0ace15ac33382f31a9e07747c581ff05ce366436e93aa9117006c6bd81230ace15ac162830f1116353c0ee81e104fe3e1c7c5807303fe32e46b291f91b3229bc7858d1094df02048e68589165d222e00d8d7b06220b14091856b05e633cc445812100e605040e091ea91170b1400d8d7b0cde15ac33380f523d646e40e08d9900ee15d46c684b30dc22d0218ac315032a4bdc445837b1347244c5e48b9d06ba289a489c91306c60d54601491394f60d5c51c488b97262dd41b18a18862b065400d867d0cce0b9c44586670b9e244c4d1831506ba0d6437f8b72862b0c545a28365272e2e4a18ac6670b9e0dec5aa86ff0629268e4d18a3906f628624f1cceb1a0a15d467c49a392264ddc33385cf0dfe29ea489c1230ace199c00d867d05ce3e2c17493790bae17842e7856b0ad243c40de891304c2311c1a789a30502020c088802893a7342c67282f31a1d268e5c98b7706ba2862489d0f1003619bc333829105460a845c98b8f0e322e4440086de9117048c2b38f8b0bae17842b58061008e244c0df829105011eb68d68d228973159c59b41958ace15ac091826703c2006c2f0867d0b9e12e43d689d31a9606546a7839b069e222c53782610abe006c6a6867d0bc20d3c4d1866f0cce1b7c6ac86cf13c62f1c8c790a694df006c6a6866f0cce49046498237031e06246ad8cd309121b7c6ac86cf16e1222e33e85e1069e353c6a5801b1a9a173c53782611346222a537d241142208dc6494195803635340f9856b06920d9c1b4838b1a16070c6918d3702763da42b581c31a6e00c4691816902de05ac6698d5b1926122424790011ab2354c8ef83df0329274e3d684b90ace15ac0e78c6b13a60d241b3836907162f0453781c316da06c469c8d211a1209ac0b58caf200232424e9c5670246099c4e9801b0bc219f42e786670dfe0e6c1a78c7f22fa29bc5ff8d6504d632e25ffc01b0cfa159c333836306ca2f045b682e7037a311a3d6c4b904ce006c091866f0bc219f42e785670cce1eb44e981cf07120e4437f834f18fe29bc62a82f317fe46ac36e86df275e259c1518cf306ca2db262acd7b1a4e05fc8f7918f19ad2ffe2b38a6f0cfa17841a7801b0246199c17983111782429c85e918f19e6339c0c18c8a8f5b159c2b5812303c2006c6a68bff07120e445a08d4f00363534337867d0cce1b749d782a303760b9c3d68d3697ff1b2436686cf1abe32ac6ac4b8da31e017491f488b8cfa) (ReplayFast.packedGroup 6 0x36740f2839900ae1f848c340578ace015c26686c90d9e1b2c1eb8b971af90e6606c8b751ad1041e001810719b50c0e337867b05ff012402684c285fb011c86542e98006336c0c381851b16326c5c6836f239d0b365998b15077e2c22164c42924f10a662e7918a84ef12cc24942658cf6199c2494233808e28620f2c49f0942366c0c9c5670ad24e3209cc0030912336a083c13d09123672001c00303ca34ac0bf8d8b0302367c0838d6901b204e46be91d90326326c09b8349103213fc07680fd1b4233dc5c78cc083cb157400185df0cf6367c0c681751b16344c1a485570a06058a0c9c00302fa0624695838b1b15041e0018107193605f40c48b451a55041e1c880031a5647640bf92651b1503c62b58569006a4b4a04ec27924d500660fd827718c9000e09c8019020a19f433382e905fa000c68980f1027235f400c82c5020a19f433382eb026e041c3a88765169a064a00cc0031a2603c409c8d7d026e006408387510eca027469581e5032735a406c819283cb04e40018d1301e235f409b8019020e1d5c3d5829914dd02761c881e51a82000c68980f1027235f409b8019020e1d5439f8d690466326c11a809c8467041433d8667046649e4214849a846707946a080031a2603c409c8d7d026e006408387570f561d543b782990ace08bc0db91131aa6287c1198da30fce09944454233827235f409b923683cb000c68980f1027235f409b8019020e1d5c3d582992372368c366831a813b01fc06b809c8033000c68981391afa0a6409b8105005e19bc33d867d0cea159c2b585690cce0b2c1648d411b1600e45a681c1237200640e182ef04aa35a403b8da3045e354c64d80d70086447439e873124122db46cd91c711d5000e09c8d7d020a000c16282cb1a822d348dc81e4800704e4082867d0cce08cc64d82cd1a820bac0018d8b23ba08e450340038272041433e8667059a0bac11980031a560e5c6a08c9b0bc2173c6b4825f046a281a166c0031a5608cc64d82cd027235f414c8137005e159c2b582ff2372070c1778da3045e354c18180430e5a287c2c68a1c85ff04e433e81050cce0ba400182fd871634aa166c0d7072235a2119c1050cf6199c1194003827235f409b81050006036406a80d11ad2326c65e8b4d006a4994023905323fa47e46d08cf7171e2dfa14cc56703c607dc0f98da31ad2192c1fa85ae800704e46be813700060672119d2610935000e09c8d7d026e041401785670eca1d9c3b487510f4e1e3c1198d41169a35a40f98299058a041c18d80030d921b343988da307ae3ea214cc1391afa04145a68d6903e604dc01785670ad615a48dc81c305de07046d1822f1aa601dc904828b1b3609ac1e78447197908ce3b287512489079633785d70b9e199c6d186dd0c9a29aa09cc1e5169e08cc6b4838f1a5604e406c82cd0b9e199c17e907705310bf60f28b4f046635a41c78d2b027203641668da31ad2175c2e7864d0c76220443e8a6b124e3dfa14cc5d70bc2159c105852107ea0a641928f7f0f5a1c2443d88671aa6073c42f42dd83ea4822166c0e701c2326c65e82ff00fa0272119c23316ee04e609c817d0302326c9308d9e846704e40f287510ad608cc64d8035010a09349328d411b160b341cc8d2b026a041c07680ef1ec2012467b423383ca2d3c3a58233197a01f404e822f03760bf46a042338e9608cc0f282dd1a820e64695813506060bf611c82fc8e9703545bb4233858a466c6a082cd05f904e61198d2b03ca2d3c6898139193605c43a583991ad11d2e06b82ff223908ce6898139193607945a78135225a08cc17f8b931b1504e668980f10eb607943a881391a56476409a8107058a466c6a0874b16f607b40f88d692222368a3a5c5670ad20f5c02a876b0db2368c5b683dd11e6366c3af83cf0e9610cc223911919791dae07380351b3a45ac3c683db1b4605146cd820b1f291d6e0218b85227e354a09cc3991ad204e43ad823381e207943a88173020e0b14166919b1a8104e60a780e7006a07943b58139025a367467b83f31f3640c46a982031a820e546c5823323e92dee68980f103ca1d4469591d9026a041c162919b1a820b346c58b7b17270e4c6b44b7b805e34ac09a80d923b240223adc3951b150bfe2b5822f046a446c6a042fd8726362a16ec047040e07945a7856b0072466c0df824d05ba0b141178c9b1b160624181911d025a344c8fe8cf683cb0794146c2fd227d07966a9828d19ee04b40f2802f00861d6c479872d071a0bfc6b448f399ee159c2b483d70f1a1b646d183dd1b360f4424f88288db3082c36c85208f1b0f5c337867d0cea159c3338d9d07b646f4479428d851a0e346b4428d851a0bfe06c8b7a851b354c0f382ff00861e34017828d17261cb2146c56707ae2db41468da2972f480c6d14b93826a2dee1c78d2a85ff051417f8d5304ce0e346b4826b197a048400e80e101850a368ea828c85ff0bfc5c941e58ad6014c0f281e71a8235a4125824d16f6326a5c9c2f10eb62edc67b4b8f893e159c2b484a3095a36749998d9a9713010c0f5872c970b010c0208d53060233da5bdcd8b03121d940ce8b77873234aa537ca6f06352dd606880d5197a326c13c8083019a030a5b6c3d722d60f742598d9a969b19f4333824b05d2313a5a2c3971b1529be53786c9186a0fdc3678d9c94df))) (q (q (ReplayFast.packedGroup 6 0x7969278711003607462b38953274631046d78db90d961e4c63d41078d962ce202bc00300ae041c0e8800303ca19ec21186670b19079600183970ace10cc7b880b70076079402480f507ae1e6a0f2c0030916159c2198f710cf619bc261856907da0edc2eb85cf0cce155c2698a7108be19dc8e2871100364e8c52a41d18ace10cc7b8866f0cf615a469684391a660fb42118397076e323c208802d019e48d439e87e103ca122c69783db03a2339c26184a524e604cc52881e309a2165436493851a6907463bb8c8f019e00b401f82bb217a34d417883b513ce3494691826b03ce07441e281a31a4e0b8469041e58cf6199c0f2410780ae000c08383010ad234b41f283b708220e5c05e8c8e8603000c2b3856907da0edc180844f08be19dc5238a45238a1e4c6d543018ad20fb41db81518ace046e2278f70820f015c00183010eae19ec33384230b1a0544083838f07223582083c48b02a2046c2b483ed076e104491a873d019e00b41dc803b060e40c40834307807e078c1e283911add054608d856907da0edc20892350e721d1489182670e7a1d4c5a780cf005a00fc05b85670ad609ac0a891d103b607f40fc81e31b1235241e292451b62122c671415188460ee433d866707ba07d4396875d072e00ec2b3856b02a21d2c024879b01ea334c18381e08e971d7c245810787da46f42b483b7089e155c0834151825615a41f683b70e961d7c245844f0aae05423afc5670ad6334c66581db03fa04c466b474b81fa04841eb830719a50f5e1eb866f0cf61da208dc39708460ee401f866f0cf632941ee8391192a034c0fa811b0e960f5c3af8c890ed3122c2ab84bc8ebf19ec333875d820a16323a5c39719161d2c644874d825a43ba3a5c397191615a41f683b70916327c8de84a5089e290208dc0d307da0e5c01d8c8d0e96322c88c87490ea61d7408d474b991a02040fa80d307ba03a401f80b7009240c40a1879b01da03d46448a67026e325c7cd82031926324413581a3017e44f43bd874c823744940798c8902361d2a3abc56907e219dc1db474b8916327a33bc66f0ace199c22f855f091f16ac83986de876b159c1da43c587b649ba180c5670ad20fb42118397076e323c208802d00fa033c04f873d0e721d1405f826706024eec691826b1a4a0ed63258fb086031d4c3de803f1a6a0f7415d8d2f0916333c8928ce70602349c09b81f70e610c061da8301227d0ed669a83dd077246141e2849f22290aee1ee803f0cf6199c264913b092e349c1708d2103e249cc67380f524750546337867b097a0f5c083c4d3148101b633d85690cce4ecc1db40578006015c03683971a0e323c15d8179091e34c2036c05700061d6c036848f020e0e2c0a8817302e232620a8cc8902ee3362083cc8d000601b42478ccd031219da036c3ed0abe159c0838f710cf600fc05b803b0cce125c036806103c61e6c07680f502a2345c6468d1519ca0f6c01680cf026607be252873282a305440bc8c8b193a327c25283db0fb9054601f8da7194236b467f802d019e0f6c099905b023501b633d8667092e177c2b483b701d201b42b381071ee2142401d9031076a01e48de815103de369c6d68cff094a1d2c4c8815912ad07be025817b02f232646458c9d193e324c16f84a5192e47ec179893c82a300fc68b8c8d1a2a346467283db005a033c0c78133094a344416f82e31a1e34240f7873280db00ec33d856900ea01cc02f806d02a21d5c1db41078bbe175c05b81070aae1132083c56907ca041a3adc39700051d5e10e83b58cf6199c1da84970292481c08a474b8bc219f49b746778716344227fd3a318810e5e2b483ed0ced015e02b84ff072d19d66da8da7095a33fa27fc67b0cce13fc2c6c55f092d13fe211800289a7465426984a1094633e2269cda5095a33f21ebc14321f50e5e02b80030272333a174c04901fa03c209cc56907da108c1db8d31084e04e20f2c553092d04e60c58c8e80af000c02b848f091600fc2b3856907da0edc208842702723dc40f28daf1b6a328c6998da9005a01f4067818f02920f6c6cb8f0b01120b8c6c28d47027e07bc398873d01420e5c6b941e5807e19bc2b3866708be155c6978c8f1a6234b401680cf031e0f6c69480891a4e1b7c09f86cf0b56134c69a87e303ee401a09cc56907da041e22783b680af000c247856900ae34c41f683b7089e15a41f683b70a5a122c6d685671ee2493c6d38439094219bc2eb85cf0cce29c422f8711184e308c38a801a80af14b42868003091615a41f683b7089e117c2b0852d249e177c33d850d0a0619bc2eb85cf0cce29c4388801b1882144c02b87151851015e33785d70a5a1c4400d85350e2a30f2001c1070006157c69540038cde175c0f281070e22006c09c8d1300ae367c17485df0cf6140c6d08003197a13540c98d9b089a10e45218531148107962a981068273041c2a98057000632f40838d9f0ace15a46d081e51a5605bc1f98139086610e4890413981a244643a2813883cb157c083400380ae19ec2ef80470006336c50c85091a26041c6cf866f0bae173c33385530e221bf46d0801b09e6079467b9211164613741ccc71316410796083855f1a56011c0018cdb1432344c2a98da100ae367c0b780f3171e470c3ac81398ec6065a083c26500af015c2ae8d2a80af153c0838da10272) (ReplayFast.packedGroup 6 0x1d5609582f100ae029c09e856900060fb41db84110cf6199c24b875b007615ac02380e106261ce406a87550eaf078c6b3821d03810c4e33786670ead0a3609582f100ae029c09e856900060fb41db84110cf6199c24b875b007619bc2b380d906320c4c02380e1060e146414684d10eaa1ce43abc3270dc11d56119802d0e621c8c39e809f00f6001c03f87731a150a36095856700060c4c18385190cf6199c1f6849704660c6402b80d9014e04f42b483b708221d6c14687390e8201144398879110a162c6d54741805a247c398822f046a1cf479c92231a110c4e33d866700060fb424b812b0632015c06c80a7027a15a41db84110eb60c4c228828d0e720c5c2244739994a163622f8a6a851b19bc333828d0dc111462b483ed076e159c022803f10e621e465f8cc90b123dc4228887e862f0f8c18b8cc8889300b4398891f0e7a08bc11a92351e7232ba18cc1f503da07cc6a482e11b110c5e2b4800307da0edc20885670a323dc421980bc8627015c06c82830256029c09e856900060fb41db84110eb6476c8ef82df005a0c4c6af8cb107c64b9a189c0570eb615a400183ed076e029c09582df005a477c14191db01b204f4208831319920f8c8044313805a159c91a826b0e7a1ce439887450a32469c89142df8bc2175c14182810ace32946438c9304d6284c50a858908be285a095c057014e19ec333800307da125c2b483b70eb619bc2eb85e10ace0ed439f81db05be0a040958c93190e3254135885f062e117c7de412b80060fb41da8057027a15a41db84110256498c65a42df83b619ec33384970cde19f42b38047060e0c5c1859211097a0dfc20241db80960b7a095c057027a15a400183ed076e10440959263196104ae2f085d700060fb41da828103ce04ac13589ea82570bc42b4800307da0edc02b866f0cfa04ac18b8cb70616472c16283128257117c8d240a78ad2000c1f683b7082219ec33384970eb6015c2eb85e1193e03542c6873d0e821ce43d387910e8a076c1da8d6f0256330c18c80a700961c2442f826b1ab10c6606a888b1ab209ac961412b80060fb40ed867b0cce125c2b483b708221d6c64f8057008e03841198d17063204ac224820b1e910c669178056814f000c1f683b51ade0b7c6ac81e700ae1d6c64f80d50cf6199c24b803b0cde19f42b582f1062e11241858319239603d40a0937f0b2a029a16fc88b0fce0c5c6b641db8cf6199c00183ed092e15a41db84110eb6327c02b80d50b1a2d3c3aa802d1b62076c28c91171ab20b7c5c4458d813e48d403f8cc30466345a16fcc9f0bc2173c2b38cdf08920b7c17082631b22350c11c8a0883b71d6c64f87550a3236c46d2804500ae0354016856900060fb41db84110cf6199c24b803b0096076c66180e10466006468b8d6f00fe07d404f858d0e7a472c3ab821c83b7035401685670ad648d439e87390e8a1d5c0ed826725851d5e0f181fd089248223aac56900060fb41db84110ace3dc41838433017a330a3a9c7531a3205a4670475382de060466640319a3e159c68b8d0919ca00c40f880410e66127c2528f531a291d2e347931a862f0fc42b39073062e2fe218cc5671a8608d43a58d81051e0c6431a86c90b551d2e2b3926720e50c0602b80d10ace000c1f691bd1ea6146428b91c1072e0f141808ca5193e322c64e8c91094a07c4399430180060e5c1e2805701a215a41f683b7082201f491a873d0e721cc43a2830104ce02ea051cc87193e322c64e8233094a028c64647438ace000c1f691bd1ea614648e0867b0cce125c1cb805705c20f140f7804701c23eb40f182070b1a1cfe06c80d51929163628b90088a33468c6d283e31b55145e09e812f19f907be1e291c11992330c6578c87195232fc1f1813d03e203540f744d1808a010c6aa4449827a0f5e09d8d80878b00c40168c908603078c6328d6683cb36c49008daa836734141ee8cf8832b159c5d983010f26165c5de40a381e61f7202bc057000619ec2b4866703ca32b402383ed08460e5c07083b71a62323c20883c51a6a028c0d9822f032a34bc24b823305c2341c693817900fe11249164195836634d401d866f0bae17842e786670916467469386dd169a1b34692864d032906ce69a866f0bae173c2b58667037e06ec1018d250c9a349c36e81398c760f5a051c3c51a6a0fb407083970cde19f43338d2109a2122c66781390146210c9538d270dba465c17586cd1445028e2458ccf0ad20edc2088c8f0076145c3aa873f0ede029405180d7000e34940d992a71a4d145e66780470bc2173c2b39125248a339c69384b3028e46747cd9185141113461e28d350ad20fb41db8397191e108c698867b0cce125c3ce82331a0e117c0bc8a6a889344bc3ef43c5872e323c016856907da0edc20884231a620384023867b0ace199c1da8d2501ae13442c68d2f092e08cc6838179223a1cf43a187bb0a32145c69484f31a6611247b88d2d008a165469081ed078a349c33bc20b1f59165617191b88b1b0e5c1f683b509a2323c69280d70ad20edc208848b0db2333c6938139026e029439e875302160b148dc919689a315ac117937f10850f5e3668b3883cb157c0f24307888e3dc20f2c0030eae0792180c567177e2eca0f2c79d000619bc2eb867b0ad20fb41db8985089e155c22f8ff503c90aee59c871518a5)) (q (ReplayFast.packedGroup 6 0x4d40ce408980ae000c018848b090e0e5c8d080010e7e00f409a80a10112485c02b80030062122c24391a100021cfc01e813500da10443a8807f0216325c16282cb23723242044c057000600c42458487072e4684000873f007a04d403684110111028602b80030062122c24383972342000439f803d026a01b420886d90113329490b807f969e1d449d8809e807b000c0188567007a13547a9403d800600c42458cdd00ae000400180310916335406c848700da10442b583972342322401e8ce30db2335c09d819d0eca2d3c052822f046a4dfc668403d800600c4245848700da01fc66b8461007901fe1ee8001000600c42458cd503ea0e5c644802d00ae121c8d0804501b2028201ec001000600c42458cd5072e322402b848723420fbc01d85e10b9e159c0a98f9b19a615d401e8ca7008e40ac8ce820319a208d4504403d800600c424583ef02a600ec7cd8cd30aea322402b84872342000466a806d0822175c2f08567016e48d413582810e7a241c3bb8079227a080c0d18cd08003000c018848b07de00ec07583b50002338c03d8cdd007a07dc0f58cd72436334a01ec0570002000c018848b007a335c09d875b1912035401683ef076a338c044804507ba402201ec0570eb6000c018848b0002322406a802d07de121c03683b519c603ac044841100764a9c2678ca7009200f402692351996337439e812f22510006001803107de121c245806d0eb60ed402b867d0cce000406a80d1194a321c9538b4d05d6325c64882cb08be13940ca40018112000402b81350e7501ee0018031090e122c0a8806c8003000c0188487091601b43ad8567023e02fc000811b1939000608f80bf017a015c09a80a7000600c41f78487091601b41da8089082200ec03f9235013e01ec000800514ce0424095804909663d8407e8d148257159c0d983071951047e053800300620fbc243848b00da1d6c1da80890822015c01d8ca500fe48d468f8cc9008e47f40848d04817f011402b8135005e000c0188487091601b43ad80eb011210441f7803b07ba02f43a6872d14ce1d44002810b013e0b146458c4f009232442679245192d02f600180310eb603ac1f7803b03ee07c40f580bd192e486c64940bd800600c41f78487091601b41da80890822015c91a9139045e06ec6b38019195d029e001803107de121c245806d0eb60ed4044841100ae33846508db7014e04d406a8da7008a0f7405e9235013e44e46628005045e006453381bb1acd02f60018031090e122c3ad805719420354670813501121cea053c0030062121c3ad8ca1091601b404484110ace3dc41838433017a331203fc0d5226643fc03f40a384f2030a050c13b201102260018031090e122c02b91a1011249940508ce1030e3362050c0030062121c02b818102fe3652044c0030062121c245875300ad01fe0b592228063000c21180310cf6199c24b805700fe00b406a818502d6060c6d68d191b2a04f41198089198a360c01f80a11b6e0f8c36881f7205d028602b8031030a19ec333800307da125c0b58d190466331403e81831b2a02246c180d50ad20edc20883b503b616546b88d5b1eba3514135823516ba028203fc0310cf6199c00183ed092e15a41db875b00ae00ec2b3856b193e328409e816f030e323464c823301ee02246438c97007e034405183b503b6165403f8c9519260f147ae806100e609ac0148f0b00f60b1405386c9205e0c6c1ed87a5193a1d147b88433017d029e2b3845f0b55028e64b8c9f0cde159c3338ca50dc20f8c36881f7205e117c4e38793136d01fe6b693848063000c1f680310cde159c333848f00060fb42b4845f076d00c62b4800307da0edc230811f00ae029c09e856900060fb41db84110cf6199c24b875b0cde159c2b580310e7e01fc0ee913f03c61b8439c81c1014646f47a9851923821d0411984488147199c08f807f0ace15ac0ee80730cf641fc24b407f8062029c33d866700060fb424b8569076e1d6c337856700fe329464a82df0e720f8c02380b7060e1b840518fad0662472a03fd1db00ae1d6c39f811f014e04f42b4800307da0edc208867b0cce125c01d85670ad600b485e91bd1ea61464268872d123e2d3c117809f246a01ec03f812b1ec2044407b81c30e5d04ae2b58061008e06fc0f74031823e029c3ad85670e3604ac024804d060621ec43a886f13c60794252858f00623272095c11f0e3619ec333800307da125c2b483b70eb600ec337875700621ce499886e08063047c38d8057014e04f42b4800307da0edc208867b0cce125c3ad8567005a035485e91bd1ea61464268872d123e2d3c117809f246a06ec03f81ef046600c208fc00307da15a41db875b00ae00ec2b3856b02560a34180846106261ce406a811f04ea07062c68d76823f000c01d83ed0ad20edc09581c10602015c053813d0eb6159c1898739005a12dc1838451023e0c5c47c44b780ae1d6c2b4800307da0edc053812b00760c041898739005a070409e851909a21d54398873d023d0c06095867b0cce125c02491fb0e860b84180411f82560bc402b80a7027a15a400183ed076e10443ad803b0ace0c4c39c84b7013e3d4c03d91bd023e3d820e0c67b0cce125c2b581e31ace476c17081c11e420124075821c896f00b404f9235000e332465884b7197d1d5e33d856b0ead) (ReplayFast.packedGroup 6 0x372472a816b1c8d037e2f985fb11b1036e2fd8572818f026c6fe40bf879e131a05ec98b0a6626b205cc09b111102de362869b05663e3a056c291257d029e38c89de814700dc01d84d509290236159831d26f102064538535114901fe021803f1d2e3a14713808d014602b46eb807f0102180479c80a71d023a7c05b8e89046a236c2b684251d2502de06f93068103010c742807f011a020479c8e81015a375c74b83e70c9219141d08e891d3e3a4c11a856d11b5020601f8e271d2e0384040407f9d2e0f9c04686030c1200fc7138e9701c201fa056c0a3007e389c74b844701b5029e0ff83eb0afa16ba052c3e50741023601f8e2701c23a5c01f8e271a06010c74280a3011a34042258846811b031c010801f011a023c2bf92d9079d028e01f8e27008609fc742408187ce01fe223846880f701bc03991bf1f1901b67bd909307a50156242848d0d01014e35f896a80a3090c84e404f8d5e449a01ec6690cc6146c29d8c1122ad002e001800b00fe339a005c001075619ec333800b0aba00f2005c00300aa01b468380f30016000c02886f70cf619f4081804f1a4a034c656801d019a02bc22780c4809f00748f38d311a0e00041d585e10cfa15ac1268031015a2eec694834f02f60444519400b8006341c0288035019a00041d5856b014632b406980811a4a09340188d211776013c005804d03260f9c04184cf1e4210dc567404f8ad6159c13a400b8002000c696839d1a6a013c02980331a4646140d1800b0e3e1f243ba83c10172074a036c051000600041d585670ad601b407880a30096013465680d31a4a09340188bbb230a26ca036c00100a2498407b83ab0cce01b202ac051019a015491f90f100020eac33d866724c201ec07b849a80f7000c2b380f10146018c025804d139e32b48c280d3076a349202ac051000600041d585cf0ad6199c02a80a3195a034c692824d00622eec59690f124f210a437e40558cf6177c028801d0cfa040c8f38509000634c40668f8d21e2005c6838001075619bc3338493022248c4053805504aa0b841778d29061610dc0bd8a2c80ab033402880af08223e34001805500a600041d58d21014a094469280d3195a01ec696839d075e1efc5dd86d903fe10dc69181a30ee5029e62c84f30aa634ca052c3f3019a3e3401a80030bc216e46948031099e0a7c0bd8d3509ae46a2051c0350ad615a417e40838cde19ec05140518106035c067800300020eac2ef85cf0ace014426a855f032615642a98ce7195a34946968d311a6600c400c84ad083246142188c0680a319bc33d80510147130c260853d00ad014604180d7019e000c00083ab0cf6199c0c980a5014e01440518ce6814f00042b38d2f198635bc2ab855d006200642698dad222e106460340a580020eac33785d70bbe173c218845f089e14a42ae854f0a3a3494388803100361e740e8405181ae033c001805100aa00040528cad1a4a34b40188019073a12948c287c50785029600083ab0cf6199c051c55d0925028600083ab04c902268f280008107000c647807f8aba00041d5867b0cce00f62af84928007015400080d501a2000c01e8c87006200646528c9300f632741ce857500fe322c0418c8d01e602241e187612385022603d8c9d095a12946518553193d020e000807b193a0e7411990531912328c256922b105101fe06a803d000600c465280d1190e0064649807b193a15d4041804723fa01fa041c0010ace00e404189b080ff00f406a800301a2321c00c8c930062329403d8c9d0aea011c000866f0cf6159c03f8037028209e49088405097a40ac1008b27010715b4648407f81aa00f400180d1190e033403f824b014600f406a8003003a00040188ca5192215b4644867d0cce48ec64b82eb05962aea03fcc8d191205a433e86670146007491d8b4d05ce47e44f6403d8ad6000c2b3827501a200f40418cc300fe32fc0008003006233242b5824d195e15b433785670cce32c42ba80890db6319a044c0310d963322041c0d1007a01fc65f8001000600c4664856b049a32bc2b68035019a159c1f980891952020c65885751366133c7908cb705e62f72044c3f30002034401e807f197e0e740018031199215ac1268caf0ada00d402a80cd0092051c2678079196e07ec658857501121f041d8408983460154029877b0ee21fdc0ea919f06221662041c04b0e36133c790407f8002000c01880d1007a33242b5824d195e15b4066804d03260f9c02b844300fe03340688003007a00040188cc90ad60934657856d03260f9c02b8443010610a424f805100aa014c1d5867b0cce12cc6618499099a050407a81150fca49e41628771045e06da041c04d00020eac33d866704ee01fe01a866f0cf632a426084cf1e4232dc38d8cb105e62b3a03dc44700ad01b633d849a80af159c2b4924c807b020c00180cd014500c61fa83b4805f1de408c400381b2274c39f80830006479c6b8400381b21cfc4e980470062000c01a80831ec203b48da802f1ae500c60c0816f19aa463c686402f832e1d8c3ac91c3093e12b40c98d6a8007011c01a80831ec2048c67782e91a1a05a489987510eca065a000c057007a04d40178001000600c4243848b00da10441cb873f2342022403d80a10eca1d9c03f8c9505ba3272050c057000600c42458487072e4684000873f007a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c7aa83fd0efa4ce408f41dd815a45944844195824a02b438b8195121a07544854195832a04940ee871713b2092e01b803b0dca13941c6925083bb049430886e9006a00e4125897f137a158c2f5828106a209fc473836f03ba1824498896504be20b410c932d0f6a147440a844f135a0ffc4c5427f824a1c5c4ec824b12fe26f4140822f050e09fa140c0350072096c47382870502099449893a11e010a064438037006a003c006896506b2398c703817102be3aca13fc12504fe0cf4498427f858a0ddc092888706920e2c01b85252535092e092824b126217bc30886e9110e09fc47392bf137a0d441b4856312ca086441692970f6a26b440a83fb1eee262a13fc125110e24c401a8039050e026c6fd81b11379092e092871713b200dc01c826512820cbc4b282ab110e0b941b7929911cd0656125827f06ea1a6c38b819506e209948a488e30c5a258c4bd82ab2532220a125c7170c6a02b4032806905520dcc12586070f7226e48f6850d0a52147c2b185eb044625ec44189ab12c60ff40ac927e84ff1c5c140827f0e2e07544714281850e07544dc892d03620a048c1897a850300e401a8dfb0136220a13fc373257d09e60b58e4284971a4487941258e2a04920eec0350072088c1b4918083b749ec99e419986d2096a092c037007604940ed81dd12561a3438993a304fe1a4c372904b055a07c443e846b0a1a26a40cc937c83bb076c19e93a283b7049413c869b0e260cf44dc824b03ea07c434581db133207744d542798e260494056803700760a3413c82dd11de231448583610d263ed40f8828084f31c4c2fc86f70c06016c49682790a2a220a16ec71300ce019401b803b00d201ac16e88c7125a1a4c7da81f112424e740ee892285bb1c4c2fc86e9006e00ec16e88d911c6158c7da904b09ca1b9446a850d21aa216c23586a90e6e232a16ec61f0e261ba40338065006e00ec034806b04220d8414f89b90d263ed40f8899303ba269a14fc3610bf2158c0d882dd1ea20b7c85c883f20ba0a7c40a42df8826106482c85ca85bb0d842fc87fb10061fd44088783107a08fc20b90b8853f105411f428d8d161a34492428191f6077447f42558c46142a092c1250dee1c4c14f825500b60a32092c125053e1c4c19e828c824b0a04092829f92f24e8c292904a824b01a4056801105e2076437b8067006e00d40078013007200ec035829f20aa016c30088f7123a25c44ba8fb50c3e0d840d881cf024a25b41e88df91cfa397c77e84a91dfe0e2c18783bd21a23b5a14fc71305190a06140871327460a3622f897a85031bdc13f805b0c0208cc49c427f8466251213cc03500720a8c3c0882304be0d444b1820f25d509de01b803906a210d44df4265806e00e434d83671ec90956300860311a5066603480ad00220bc40ec86ab0dd220f40cc90b702a214cc2988255049a26244cc83cb139109560568011130e265c1e589c4849b41544d8424b806a00e459c88e3033b0dbc3c04147855a054208fc035007225bc4ac836b24f902b6125819d0d2600ec01b8fb506fe051c82586e503aa07c4292850d08d619fc4a0811f129a267449889ad12fe0ab41fe853109ea1fcc80e824d11ce02b41b48b4912c909360ce89411f6624c208fc19d09ca1a4c01d80370dca19fc4a0925103e2047c12542318d163b4208fc037006a003c006837b070e0e3c0b38231023e411472a8037006a4b3a118c3650461092e0ce8693007600dc7da837f028e1ba4033806500d201ac432886d2096139437281d503e21494286846b0cfe19c4443887110d6250436d871507fa14c4431887d09ea0ab4346859d0fda42dc43b4195806e00e40ca423389ca4352118c351015a26fc46741d58a4e412a0e9c6b50b3a1b6a0e0c8e120aa23720cec035007207040ea81d3045e08c434d819d036626f40d8837b12ca0d4c11983771bfd08ce04d8886833b06743898146846307d40f881d303aa06740e081470e2626b44ce853108da4bbc44341f5806e00ec23984d50931074e0ea8147033a074c6c3871311cd074e0ea819d03a6051a0f8c037007611d428d849a83df11d428d850883ab06740a391650a4e07543dc871711c107560a3819d038217f401d80370a4e1a5c24d846b092a1f6c0959165272e4e4c0ea89a51352248c4ac8687055e19820eac717136a265c495887d0a6206c404d8196833b07040a386e9033a4594095900b1f8e26e459c89ab06a217a430385630c22238c1b5888312c6085494b419d8382051c4ec93a31b0e0a6c47181db033a266405181d50a3626aa0cec9b90d161ba40ee89ab08ea3ddc4c4861d0a6a146c4dc868b0ac617e42088037002600e401d8495168e1a6c49681b1032e067437d8f03107e08c450741dd8a623b420edc365110507560e089d9028e4e8c6c388e3110619441bd89628383051c0e0897b2306276422f93a28383051c0e0918308be074e38b871313a907060a387170e2625e48b2897e836f143424a41b38d361a5c49841a3a3323d420cec039007610642a98f08832f00d401c85531c0504ae23a803700761a5c095419586e210d20a8c5632085051e1c188c08257148c24d41239cae37c40b88ea6823f00dc01a9064823717e48334119806e00ec34d93790cfe126a085c0370076042633186710935040e33f849881e339649728ea881db) (ReplayFast.packedGroup 6 0x2f4056806700ca0044034806b03b241541bb837d1222279447689c31302010c4e840a3912a00ac033806901460da4077833906fa02f40338065006a00e4034806b13be254447688891386117c18881b1018e2602077c02b01460da444a8351023e02f4033806500d201ac178838102ce279447688890422270c0d8845f13024df493d8f54814722ac015811f01460e0407740a38146059c44a802b023e02f44b483770432047c05e89e50be60d4401a80390c060a8c444825f25d6047c05e89e50a1a1454996898082cf02f40568911070223c2051c8950d1e00ac1a8811f017a02b401b8035002200e401d806900d60bc415681d90146244448688f5121617cc18881671c5e231430182a31aa2097c2d8820f2126154c0db901682cf02f405689110b0e162c962890481470bc444a802b06a2047c05e80a313be03be077837681470bc408f80bd015a0044009806b06221a940b389e512d217cc10c8f6b25d6274428686230216028c84484550799059e08f88bb062201a4056801105e20764156868f0be603bc0b381b11c5e161c2c5914f258a2e1c57141678be61a941888069015a004417881d9055a1a3c01b803b119e406c0d98b8725d623743d9850d258a1ffc369849481df18940568011002601a40358603054635442d886bb05ad02e66ba849a805702e444a811f00b6180401a80390f0202f4077802b02ce2794473837d06a625920b3c0bd04ee0d84467837d11d903be01a80390f0202f41c088ed138226040d8927d111100ae08f805b0c0200d401c8781015a004403481d920aa00ac4a688f1119624fc49c894300871b9c108861b053d00ae03480ad0022076482a803500721e0408f802b121a239c4de89cd039e33ea015c2ad00d202b400881d920aa00ec01a80390f0218d405e86e7005623b446281c111b20df40e788551dfa15b4787402b80d202b400881d9017a019c0328035007201ac01589c3049a24041be81cf12b6381477e8235050100ae01c8069015a00440ec81b11dfa010c01a8dff00763c1c01b8e610d1a0ab403380650056003c00680c3024238c482f8e7f019e0c341c7812d1c5e45bc76c83e103d6062c80440b9806a00e43c0811f017a02b4033800f002201a405c89df125a238c4ec838106c2076419c8949137206c4090905e81732254034806701de0e0419c80b9006a00e43c0800f001a07c40b08167035e0c4444c41af806e00d47078e691d7205c442b4167823e059c9d088e682cf0d8483540ef806a00e43c080bd11da06bc1bc80bd006a00e43c088ed023e27941b08037001e003401d8889138206c493e8eaf1302100c0b340b9806a00e43c082dd01de02f4033806500d201ac4e1803500721e0405e88ed023e27941b081b11bfe117c05c8980835f047c05e89e506c2019c032803900d201ac4a8833906223c140d889c281df00d401c878105ba1a0c033806907020df419c889d015a004401a80390f020e04033800f024201a40ec811f01de253446585fb262a24fa077c00d015a019406183110d4a223415786ed006e00d4015803900760d4c8c4905f1c1e3cac7348d791e1a38d474587b3035e08d481e804300fa03bc78b839f0e3a0e443a791351dc50b76331811f017a02b4008801300d624d449888ef118e18941c0837d122a246485987b5124a4064943892905af2e0c4b583cd21110a360be81691bb50a0610c8d7e84ff00dc01a905683ab1a3c86b41b3815a086410a88c4823f075408f4197839e3f4208fd165023e02f4034806700ca01ac4e191830a4e042c4b58468823f02b4033806500d201ac08f890b10ba45942da8197230623da0cbc0ad22ca24242cb80bd122239c447f80350a223f1c29386071c46026c462411fa2ca047c2b18b390bd6185405e89df1ce226ac375888323063f1c805897b0c0e0d441fe916111c5047e05e9165032e460c08f89d70d2e402c9cb859721e60d4449a931d11d9065e8b2887d0b2e1a5c805939721e60d44430931d10b5047e7b3806900d645942da80ad00ca0aa40cb897911a6149c2cb8287023d065e0078e71001a0df40b3806900d645942da8197119e238446b81590b2e14442938ed4832f00dc01d809b1f8e149c24a810b272e1734388852d032e06c444a41958dd64a5a092d0930a7e0f3208fc037006a3834733818b1e4d02f6092811f032a2754056890d006e00d401c803b051a09fc4ce8fb5014606cc4ec851b11ce1a7c44389ad017a1e044118351087a259213fc11f024a0a344c5827f12fe06544ea89bd0bea0a04056890d006a00e429a82d711ce1e044118351200a259216bc11f024a0a344c5827f12fe0a04056890d0c3e1ba410892b303eb213486641b3824a047c13f897f05ae26f4056890d0c3e1ba40fa81b32512221a16bc3fb07fa262c7bb89ac851b049408f819508aa2752140c563137909fe092811f032a117c4ea411f832a047a0eec2190939047e08f91651ece2382095c35903621cac8c4411f8256047c8b289b48257460c8b28978823f17dc2b1812b0d2e0774108861f0dd2019c032806900d6047c43e887105ae3eac1fe886306a20dac40a88690f6a20b208fc5f70ac604ac34b81dd0422187c374811f04fe0ff440a87ef272a0a04495917712310a0616b826512c109fe4d482d71245047e8c1812b0422187c37481b12512)) (q (ReplayFast.packedGroup 6 0x93e354824e84cb1aa4843424d8bee1d2a125c5db074d08f630f86568477151c2e141f1819e4b0a0e6c69b214d072634d90a083831a6c17341b78d360bb203fc04100fd06d634d91b68367052c0a686e2835f0a8c1b49270833b1b9c39b409181223e5a0ccc2952695059e3079070824b1a6c949411f8dd22d8a08cc68921d901660198058821719a424141018bde494a077c36506c2289a06fc47309b2016a063cf8b0b3a2de479c40bd8d360baa05cc14502020bec090812709764362056c5a12099029e0068f7e814700349104011802229dc6308511183d004600885150a1e296a04fd279015e094c043408d88e60a1203ec07100de16ca035c6a30c260efc2c880698aee202421d4067801a19c436d925104164262032c535161d016e349849680770fec309843a80731adc3498cba806f034c06b8dbe8027003402488d0802328f42898c0e801f08549a78b86801b004c00682ab26f21a6c1c3862c801b004c04680ef001a1a2c2f980ad00b600dc00788f10432405c009808d001e016c00880ef06b6059c465400f806e016c077800d0d1617cc007803586b615ca007c00f006e016c077800d0d1617cc00980ad006a00e401d86fb106e1c647ba8b87118a0674484403b80b60044077835d02ce216a007c03700b6004400780ef001a1a2c2f980ad1216086480b835b02ce238a01bc0ef0df2004c046800f01de00dc4a48719128a117c49c851510c900de02d8011061a003c05e80ad006e277c485807d2712272201bc50d01de1c6401b80ef00261a6c056890908be07c447b850f11fd00de02d86a501de003434585630dce004c34d803700762e1c05c87b280b700441868013011a003c006810b017a02b44b488f5126e258c352807d20362b8a008c013011a003c077800d0d1617cc08580bd015a00dc01c82e506a200444b488f5126e258c02d86fb107e4064943807d15c5016e08c80128023004c01c803705ca0dbc1a880ef001a1a2c2f981b30021003e0078013007200dc19782e506de06cc1a88941055603bc006868b0be6004608c9016801f01a40568011002623f40ec80ef001a1a2c2f9810b0d3602f401b803900d625a447a89370d660cbc36e82e510d2161c1a8800f12c2415402d8ae31f3a20144aa88070a2a434a007c10b017a25a4034806b0c6a027a006c10b12b6004c05e80ad00ce019401b8035002200e4034806b024a00344e1808d06de029c0ec893f05ca1e04141830d065e4a2c4da92c50c2a031c4d8400d824a03bc009869b017a019c032806900d600344e188d9011a0d6c49f8b8705621ed43d990190f42003c4dc805b0d660cbc36e809f80fa16ba007c013011a24fc05e806900ce019403589c3264a01f44d8400d91b203bc1ad80df001a03bc009808d001e1c644dc407da2b6028a007c125043203bc009869b136a26e449f86010d0a0ac44b8901703e2143c4d2400d817a2704359801301de0d6c06f812502161a6c01b800f001a00e4197894105ca1b74155815f07120e2c2c390270f6a41747df9019023e01a40568011002623f40ec80ef06b6049410c82c5006e00d449f8805049a26d440d828703920734137823d047606d4067807d0eda1cf404f827f051a09e208fc12501de0d6c00989410556409c3da90190b0e1acc47e811f0aca186c402931f12d624ea08fc41100d202b4008801311fa076408f824d0c15049605689008233143408c40df81be03ba085c2650025029e053801280b7047c02d40a786de4afa009c11f1176029c009837d024a042c38c8962821704940cc80130382029c085889503b61c6405189c88333004c09280ad023e0664486402b8d1a06da009c89503820ab4053837d0056047c009904b0a3614944b781af12fe25544b6886b046b14bc79941db86ae439c14087b50c764d220e0c0a706fa0e040928895023e02b44a688f1126e1a342f682af06ae086480b87190a1a412c4a441b786ae4cea0d7c10b1145066638c890a82cf00d401c8387071a096a015c06500d600ac085841108d1029e05e802b13ae042c4c78167106e1fa408f80bd13ca00dc01d81990a1a146c4d7916713423ed40534199823e02f40d789e482cf02f401589d7023e279444a8167033106be82580a68333047c05e89e50bda1f0c44441678e32143482589de8217042c05e8889015a24440b389690432047c4f2889506ae113c4c08199106e1fa47ba88351eee26ba0ccc11f017a27949be888882cf02f4015810b13ae059c05e80ad12220a0c143819911d9059e05e810b02ce113c4c04167817a00ac08589d7112a059c08f80bd13ca02b4488836911da22240ed937c82cf02f4085811f13ca00ac4eb871913be17b437380ad1222185444a80350076092c0cc88ed06c208446b18f191c0e105420c8811106e42e2085c0ad0216059c8ac890a8217059c0928895023e042c8ac89d8821745642f6868d06fa258c15783570432405c4b5850d0215066601a80390331059e08f88bb0e32049601588b281df047c45d40c78d5e4a52009c6b312d601ac00980a3079e019c00783810a7e13748bc40a3815a0044009806b0702049492c404388da13ea015c11f017a019c032806900d62254051805b0c02180c01582f10702059c4f288ed138626043738211053e186c349916d13a100ae051811f00b6180c30088950056) (ReplayFast.packedGroup 6 0x18ec0028e3b08723cfa002c12d0cc200140c58e5c8ed7138c9ac476984fa211a348c025076d16c694d863b0d2103462d880d0800b37b46dd8dd3000a37a23a0c74102d605a46e347678d2e2d1a3b2ca930e322a520c6c18d030205d4752476395821c6456141d98e3228020d4c1a903b11d8630482490bcd1d7e5618a7f06b62aca307c60f0c2a2aa23aec9ed13e227bc50189eb03b627f23adc7af01e205bc0c28dc08b6303642d84757865e07023aac8b70e3222fa3a4c7490a2a1d242888b228e6f1ce439b8eea8ea72c2c38c8b088ea31d3c6f381851da91d3e0b5816f1c451d361c090108d93280438c8a028ae727d44fc89f7072e27f2128c251253903c62b980f0830f169403c41818302061c0b78e4685e70724364418f8e9a063c0c382f2831f37ac0c78ee08e9b3c6c76f81851c0d1cf623a932a826304c400247398e721cf470a816b1d851d2e0bd818f1bb11ce60b681870e711d2657d851315e1195e3308e7302fa388a2bfc6570afe06140c08dc48e87161492c81ab1f2515fe704817d1cc90bce0c18e0882e705cc75440f581ea4cfa002c2f3000915ce3d78e4b02d63732076c57f01da15cc9788e408e8337740be8e448e7f04ec02c473d830a05bc6ef42db80aa0b6c364473b9ea6042239cc1831bc51cde6f981771d51195e77086571ca11cc623a847f1ee62142397c24304a6179a11acb3f16122c8458a823515cd0f861f08eca8e5700540af471d8e3a1cac70c81871c451cae0c181851e6d1c766fb8eed031e3be237cc6f90e3a05fc0c38e728e3b3cdc0c08e6e8df33bb472e818d1df11b862e990ae8da7173498746d18dc21b443698dc3031e3962370c6e1030605fc0c38dcc8dc34ad40c081851b911b4e0c690e31be51b466f790e31ca90fa631a83e8826b04d476a81691ce504d60c0816f1c9d04b609a812c8d231a4472e8df702e23ab21f4ca6114d9095e1f483d2848b091412b46c9829a4182361c5b51bee3be477d920d1d591a463d78e730cc306040c28dd08caf062c6f54651831637da1d4c3a9058518b654183571529182e7198f288bcb4d449568c688b972b8c5f98bf1072e2fda2e1c3f7200504be097813b1d1d04b60968e3d0262394a2e0cbbb10862a3203bc00104b632546b28d7700ee34e22dac5b51656164459345b58b2e4d72161c569058504d609a85b48b7f012c0fd80788b5b00fc712413783ee16b2096c137026a04b473b40d181a238a40678dea8b6b04ec0978e3e81a303540688dbc8b6712a467641e78d36079c7c985b28b63034c06b8dba8b5b0f8c3d445999be205dc753458f82763d8a2c6ca0101362a4a2bfc0ed030620ba2bec6c1098515ce0b981771b8503b682280ec800b09ac002403b8f9600ea294c32f2669147e38b8a38895f11b425791668a3303949c8450b8ac2053e0a780e9014514262f285dd0a7630da27ac3e3027a1cca279d03f229909de13b921089af03ac32583f508d1133e039932e849f0564127449da4ae4dea24dd00b06e2460c29384e5093a126c08586e300b641a401291b0899b2c7c263c15915c913164078aea8977148c7e485d3243d12de01181148967494424c44a98d561a9c3548bd2893b1a4429384e522a9126e8c1900b06e20dac8b286910dde453408580250936149c2729335092e1ad48c6811489370c9436a83ab229a0004161448f809607fc03c44878912454a241c6150c26183c5be445188ae114c03c444b8ba61734023804d0899112629885331481068e1a981a2888f14cc57f443d8d6a16ba11cc1d50f323d4203bc2390ada2a32038c07100ee0aa221bc6b7205110d6308819586b20652218c6b725f61b6a212c6b3070e1b7a0d1c2af205a46242c387b50f661b8c48d8797061a068a116c021004e08b2211c61d19da43340fc86ab17a5065610a85fd032909f613e84410bcd0c7e1d5846b09250ade2af81a1033e1194183429385660c7c05e4189831237b20fec1d903fa07fc36e424786d640ca0f3c205041602f2060c0c105264d5205dc5c1092d021e103820304b5001e00381c1056e0762017c0e7048e00260439232800f0acc0e0400583ce00243a480bb000a001c017441787fa144427a441384020702202c6ab0d6e1364409847300720c342c382f7022e2e621a2c2b102b20d12138c6b50b4609c219fc65f067d100e1b88a2083f3185c9c541a583f206921f2c0870161075e0eb85a10d850f861f08eef02f63ba21f0c16f02da3cd21eec6b30dbd0f6e1988fac8797039c23443c5810a057a1e1c7cf0df50f0629d939927350ef615690ba876b029c40943b19e964d821d7c6b926690e9e19b833506350e867e09166873f14ec7b9439d8a8e3e021cbc6ad077e186429783ff08da1f5421d400d801a4b7a1a6c00d251d0cf600685be843b003410e4327801a0d3218dc00d1f090c5e006904086270034267430f801a3df2183c00d22f50c0e00691908603003483a42fd801a3fa217dc00d064d0bb6006880085d7003441d42e9801a4092160c00d05810b9e0068fe085cb003426242df801a16b216ec00d1f350b5e0068f94805300340144079801a01e215ec53524950a7e28a851116d10a3633986de84ff073c13f42858d163e4213fcfd11fb6433213cc00d07e6407a13bc473057909be0ac8f82818f031c8a3412b842a04aa015c2af0055))) (q (q (ReplayFast.packedGroup 6 0x3dd419f4581868a4084277c52f0b0113b634d90c709da027c27782fc8b8b20dc3f4883d0dce11b428985c48cf311b40ac852f0b8616020c0c355030119869d285ed0f85195e62f871918c514a635a852889fb1a2415784fc8ca30abc2dc44a18946128474a433f867e4b42257c46d0d4614bc1df8feb095e1fbc80c86cb106513f62dc84fc8c5b0ffc7e791668c1715940ce44778d1a046a1d9c4770765148e34b85232121172e2cb8fcc87c70f8c81745c7877e01a22e1c2af0d1216e637685c68b030564957457f88da40da2b9c68b0f8e1c942b793270df505c63a081708a331a1476844f390a641f2179c6f505e506060c0882c82e3394c6f681711d4506ae0d581fc89930ac4799413181a604c2245c5d703261132241c673209110fe21f8fb689030a8c99b436186c21d7a22ec49507da42a2224c6b90dbe19ac18544279e3a38e41358f14860b1b5c36a868081ff03fc182812886c318b41a9836115d1107e11192fe881303dc1a64137826e3a72200cdef02f23a921f0c38d0dc50ce6053839a810f021c19c43db892a3fcc1d2c3a523610e5e0739279213a10aa198c67109250c8635486ab14550c6e4898b9d06ba2f2202dc47500b50c0e07387468403080403c4137827e04da16dd0bf0ce63d7a0bfc5fb02fd0b36191832100f10af65718be11f962e2a06cc0d9167d0aae73c8eef094a3bca147c69321210a2610a90e8831b0ccc0c6423587b641a2110c46308ba01e2014c2210051083e3798ff0841b039c1f240d995d2086c56a4085851e036404241e783ce396c6fa81711d55079e0f38e4d02d6373a0f3c17d02d237920cdc6230b42160206ac0d901aa382a0c7d0272026085453e418d866201e20c5c3fd04dd06067ac910282ff17cc54640f3868e0e12078c0f323850156078805482f710cc15e40f18cd603c20bac1910eb50196299806482e7081427940698c3201a209ac68d220104be87a92ba825b281438b8a0081e319e433e82da81a3460c3b340cd819a11245218535149d033652b8a5f0a5e293204acc3b012a14cc2988c24812b30ac29a8c3e810b49740cd407d80fa021404a8e5902da392a04ac18102f63902042c07d031a05fc0b9407d80fa39540c08e6c80fb063477581691d8501ee93686d080db03c43ad806d1bb2062c720406d82f205d46e140598bd617c4546402386ba003e1ac8a94800b00142448553001e3dec35f8f81029a424c31a838300da016434c87b9206604542d58389070e008c0e181e108ae0834918406d9ef619bc31790930de2039c1f9844f03cd016600785531f02424c31a85ab001e0014244873d0aa60df42af8f812126058c36185b50ea21b22007c55307060014036805901ca01f47b98635212613948c180970506053426486c909c6021428c82a900f608041c0837d0712070415581350eca08d42f887190b962b541ac800e810b1d5417e407d825a0162036c07d000a122431a85532126139402c806d0ed6460c7b9838906fa058c36187390d9101f61c8805980b200142a9807d1ee6021407b9104810b01f402c841f09ca001431a8553212616ac7b991830912157c07380c5091a095c0a684c90706120c36487530eaa16d4305831b019a0c0c0428639012a0df4068839b07c20e041958203059a1d8c2dc8719041e2c8c41285cb07fe05645ca835523a5034637882db0e161d8203ec0590c6a0fcc1e54059800a122424584e50aa6424c12b84c90c6a48441c1807d082216ac8c18f730abe40341be80d102c61b0c3648753031e04d42da860b070e0a243a7812f1d960164763407d8aa60e0c002848909ca424c0a684c90c6a01f434c87b92066425478585ab07161b0c2b985b5010a1d3c75b407d8aa6001424484e5212618d42af807d21260e5c90586c30d921d242da874f1da90e5e07b837d069b1cac1a6418f8e3a18ec0c7409f865e0e6a042c085050e04d2002c0050a4a027a036c3f71f110016002806d01ca478405a810989ce138c17e409f800a154c1cb8f7b0212001403680e50de2154c1cb8f7b0cde18bc04f4397872e157c272855300da18d484985ab0712460c36485b50df10e5e31a876b00d9079e7cc84088213109c084413583ce2a82042ca89151e2a1c1cb8a8a80db15642a9909307e6021439d806c810b0fcc2a9800501ce424c1c191f1010a18bc200408587e6154c00280e70c6a11a420f813506fa021209ac6350aa60014272855f01ce0fcc23490930b560e0c8f891830ea61b2494d863b026a0332200c401081310240574085810a058c240815e81870e3c4af4005800a14942af80050c6a13942a990930b56460c36485b50185079e5528aa9072e2a8a061c6571df2194472e40058e9a154c0028f7b0ce6030c1c4838d1f4e424c1c1855f06fa1afc33185590da21c043ae40c38aa60e0c0028f7b0ab2115c0f380c3004219c43318b4683cf154c84984e5000a157c1f9862f0c6a3dec338855926560df4339866302123d4c22692690ba61bf42bf85c31f42079c2d8c25f087115fe37e81630b621b2221cc377073504b631a876a800b18d43b58004819b3bec71684391de100162a9909309ca18d4002807d87ee01f423440058ab2157c2a9909304ae0e0c27284c90c6a0df41c083f308d2403403780cd03be001484a81630b6215ca002c6c90e4e1b442bf83870ea6) (ReplayFast.packedGroup 6 0x19bc388801b0bbe19ec00585030daa00c4019cc410e260252018c003000236a439f8d848033175c00e866f0aa61c4400d800b000200cc2e785670ad634c401880030c6a115402b8da7008a0f6403b8db70c9a006413a8d831ab600fc09d86cd0b3501de000800b00ae369c1ec80450c6a34c400186d5006632ac36c85210fce35c46c181e3040a04ec7e28f431f3e03140f540318daa159c2d5800b0e6636da00ec0a10017149c36a800b009a012433785d70cf6153c0ae855909a61c444cd8595133d006607583f30625002e2ae85590a9e007401880eb0112006423282a326620ba40dd813f23760504005401980ee022400e80310a9e15642ae866f0cfa159c2b580d7237609d401f80190106493c24481410826114200cc0310daa064c908801909a61e0c5e18db081af173c33380770dfe022400e80310bae19bc2a787110036156436a814b040e1144927851b03a101de1c4801c801700c436a80010066159c00580831e42064c38d801909a6359c62592e3222d00762ae86d5011200743bb839b0daa1574044801d0ab2173c22a80570a2e175c32687770a9e493c28d90a5242203c200ec5d70cde153c388801b0ab2157436a800100660eac2f085cf0ace199c2d5801d01ae079437f826107360b8403b85c103d24e8c18c81830bca36c465283df027a08dc474900883cb149c2ac85d70cde153c38886d50ace16ac00d81e50a3a113c92781d083cb1b542b385ab0ab215742a7801d0bae19bc3888387237604fc06b801b000200cc0f282e303da4e8c4a9872b0bca276c1d683d683cb1b542eb866f0e22006c8e584890326134c15d401d8bc2173c164801d04ba0b841cd401d8592479c00e86d50ace16ac33791f323762ce41b791cb0912064c2da81e5162902262ac80888e674e8c2f24723a7461caa2cac713003507a636a81e912a515b61c681c087af40bc6d841838daa159c2d5877d0306041c65241f7a7461c5c53b40f18cf619bc26083d70016000401985670ad2165491381ed2382134c39187330eb234bc67e80f11a2d036e1ad80da83d735c46ad826b198907a60008d3d0ada366201fc03f03ee07ac6a6403f9b1207a46af4019807e006426840d78006349406b8c8e8a2f1d9c00041ed8f1e3d740f68d3a87af145c3c6413f827e0f5c697403f808a00fc65f4791840a07023c1c00107be19bc33d84c100161e0c0c984d28efb1df46974783800200cc87e813d0f05028e21480e723c2028a36ac4e50daa19bc2b386670db61b7c493820b029641cc2339207217e045209fc13f027a349a3c7cf5d1ac11e3669787838266339a3becc9f0306364236ac001075619ec372435986b21b52184cb0906122b2a3bdc0e7085211122bac57513291de61ac836515d11dde2eb85cf190a19323bac06300c24e12323cb7101363082320c6410c8d1dce06c8b4286132b6c10d8b0c84f70c2413d83848ee30b9424b476f86be2b0a248c49120c11d1e3a392a08a03140435286ab16811406569869f15ad061636781848127024c28081608edb0d8c1b28a7e8ed7180c31280e725491d960ac8ae6820f18ec0834741a3061d920ffcaaf15621c4c556416f82de3b343a08ef2835307fc0d4476787b20f7c6d247658d2e422a1e2c0f7078916663b28ae682db16640c1816d1bc11d7e1c8875e830b1b3475d8e1f02d63bd20bcc58d15f105be0b78de1030a3a9a0b7c16f02f237c23b2c15916411d8e57e8af915b2086c564476196722b4459e821b15c910c62898ec280cf1adc25f84e1098201342188066802710dc01c808d07d6004a246cfb5014a0232179c48d05e516de1c380ec896300e42ce86b708e63ed426c85b685af12c416b86e28ebf0e2407641698cd611cc6188fae824705a409144b783be078403984b68ebb1a5c980474182d6386a05ad183016903960728740891311cc244474b8d2610b23a0c0512549002607380088e73472c21b41898e824a7c0c446f98df239aa0c4c1891dc51cde0a5938086971bd41a544e18cc619a426044018e6e1ce43a58400826338ac76e8e791dca04c4770417d88e648e47fb416982d2372c0b58e4882d305f40b48de089bf138426f8078830f168c0c341898312394a0d3c1a7069d108687884208df33b9c0be8e128913472c24484c08da73ed47b8808c8843088c30386d30dc2179a1eac475092d014607280510841095e0a49060847f06c42fb823e847b095c1ea41dd847a0772077c6f901de0d8c5a5475b9c6e3a447978f1b02623c4a05ac0b3232602d23a7c74f0eb606140b78dda8eb73ad40b58e088e9f3a8477081791bd51d3675e874d030a05bc6ee474d9d4605e46f64747a54605b40c18dda8e83383c86d8ee28e7b4e3c9be473b88da051e358814687ab408c1ea472b98361c5c60f449d877e1272393c6b526691c7630f82ad216e411a385d25b0dc51be65e4835f16e51b5e38b8bec8dab085495b877d0fd23dd441a45f18be215fc28883fd01363f0a0cac3fd032a0d6427d464f86aa193a2e1c5c30afd19e60ac83fd0a2213ec93f464f8d4619e227dc64f09f517962f28c808cbb1a6c0c686de8cb70dbc17e809e8cab408481b45c58b8a0a122dcc4e705d113ee32d86550cba16e427d46c38b3a1ad483640ad80f20ba4056468186ba145427944ef877e186429783ff09de49543f7433f8fd2)) (q (ReplayFast.packedGroup 6 0x26409f81410e2a00fc04f846708ca17649a380a7070a0e6c371862906ee19143bd821f04be09f4982403f846642fc19786710dc60fd404b803f08ce003408983650dc905062788163098a492c18d8aeb16322bf41ae846d1d8a4bbc0a0413f886e42f42464099846600cc286845308aa115c05383b5266a1a7435a8099007e025c26184c8807f00fc09f81590e2a2b9209fc3fd02e204fc2988add15122c4c27d8434827f1c540be8ad0813313c42298457076a029c22a8033098a2bac58c8afd167a04fc2f88a97012f08cc32d836f010700c40f440338a9e14340198099010606240c18125012e06be3898af8812f17e41fe871307ae20fc3d8841d012e006c2c6417780021194233817703910626041850d15fa17e41fe8183158a4df441f87b1083a025c04d8a97003604920c1c00108e60724092846708ca05de10080ef86560cb418b40838a1a020c04484af08da1c4c1678b08810713c4286924b16322bf41ec846d0bf2240c0d780970036020a04cc6930466021c04c87390919026604c8715013e119c23281d3014e0dec371903906d203bc2988446813f060c58383a116250266278924b16322bf409f8ac508da17e448181770d1a0792043c32f013e1b8a019c45308aa115c26883b527460de4286845508a6115c26883b508e611442a79171062a0c1441f90190f62127c04c8c1d16722f142fc83fd083610741b18311055a0eac04b809b026a2dbc0828369031200cc0a28086813313c42f68719274a30844ee89e118fa0d8c1fe841d0c8e02641bd836917220afc21f81cf100a3c4476d859309e91146000845708a60724100832b065a1142100c36706260e6c8a2811304011346286837908aa049422b845508a6029c3719335013e1a7435a84c31632132638a8b12898711b4264871515ee2b4455f84c31661132657e8ac515ae2cdc261c5f90c150c163308c1d26fa2f1204fc30506ce027c089830e877b0c441de44b995960ab455b41d183a22ce2259c715163d12be3898b148917184430b8c7688ef1c6452444238e2a27fa20fc82714ae29ec51f8a5f145e289c358846d1ff60ab43f6815114d10aee15d8a048327064c58f441996462cd458b8b0b095e2cfa035cb23166a2cec58b8b0b167e0ffc035440b88161c643a98ae716422c542778b3285b30b64550440b963e2ce45898b07095e2cc20cac15903290fce57c8ae7164215fc58a43df8eda1dbc54a41af835e2d0a18dcafd16862c9418d8ac5098a11da1eccafd16862c9458c851916810f5e3898af926fa2b0216fc021004e102c16f43ad80021adc40980b9014a130a1b2d0bf065e0b6c339836f063305cc05e431386ce0732182c36705b5062e2fc8b2103162b9a171cad915e21324564417186ca05c2170c21904222a0a16ccaad15522a942578aa28463150429d852d24922c0c1188b00857727dc29889f88533294c2de8a48851b281413ac7131401099621181f9148d094e14286fb0d1a28720b8c35d1505048e09186cf02e104fe58c8b43164a11b409f421b962e14c459141f789f220841fe8c0a83db05ec7da405780ae2d0a0f5c5b303f2187c55441af86ca2a5a0d3c1af05460da411181a7073507a6089815481df03bc57e81e90d1a1a2c5cf41e989521b9c57a8ab5153e2b24577846d0e3903be077868d0d162aea077c0ef0eda17e476886fb106e2c447a581f881df03bc0f2ced11631074662f8bd904362fd208dc35d0235072e082813483770a1c3a34125824a020a0c9c7191641060e57b937d157d05f62648ae482f700040a582d9060905ae58b815904c905760e5857882830dbc54b413f964a2bf439e8ac48117022c8644125a74603fe59d8717167d03c673a8dd702d639ea06bc367013d03465628b4106222b5a062cbcf17520c4461c40b181622ce453a871314e502c60fb93a681431a7c3548a52812b2804501871913fd022634f86a91629020e5a084b9168501ee335828c80ef094c94e405796162c5c5578ad504fe2cd2022c715140900fe57b871515f5004e0098812806713540be403181fe049200ec49f02f5006e1b4841e803301ec03e400b8a4e0342001c6930965000600e855f00161b5433785d70ace000c00e855305321c4400d803f0002117c3994001800600742a9803f0062175c3378711003601342ef8047089a19ec0ae800b0a060a6436a800100321064022803319450116001801d0daa1dd42eb805d009a177c0238553089a018c2348015090202c201fc5d7009a177c023844d0cf619bc0ae86d50eea01246828cc91b5634fc6dc40318cf619bc0ae86d50eea013402580490016159c6db8d5b1b4e19d42ba40198daa159c4be89770b1625ca001c00b0532000c00c85d7003a0fcc2e780310b721932018c031089e175c33785530e22006c36a856709aa1ccc2eb866f0e22006c2ef867b0016140c36a84ff1b7100c62eb866f0aa61c4400d85df07e6000426a8031083200fc1e59215091500fe36a85670e663292018c6d50e45000e2eb801d0cde154c388801b0bbe19ec00585030daa159c2d58455000634cc26a803280071b543f385670b56007422a805709a2148410281e30bae117c36c80190cde154c388801b0bbe19ec0058503000215a433384d5168e00c420c80330006002c0008da91a8e361465183d90b1e463c68e40318bae) (ReplayFast.packedGroup 6 0x1bf42e9870106a2460c2738a79147e4e4c1b88a2704f648a423a81ef1e16002a13dca3914ae0aec52f846d07fa13f44078a388143028452b86a314f109de1ae8159086100a6112802884cb153404a409d813a0e6a12fc5590129094e3458bb4817b2c4c2988b1e80cb492c03280bc8477139404a41a5834a0c2a032d24b00ca14c457f420b96022c3c4198b1c83ef1154233846501460ce20e4cfe70c76021a0cac565182d064e35290f882fb431c59b41738e160e6a047c08f01a905b612f927882d7115456d40958a4e0252078c1950c6e0d6204ac013006603c404a854f1f461afc22f84551706424c1c18141940627f44f889f713ea27cc4f789eb0dce159430c82190bf20fec7a68196812b03c401980130a9e0e041c19093012a430450189fd13de27fc4f889eb03b627b2078c37d002500ce28d80328147135c1f0403381e200cc2a78013212614340518141170610620a0c54f0706424c1be813f96462cec5578ae9166a2cfc179932307022b52078c0330a9e004c84986f10a1a0e0c051813f08ce2e0c312837d0702117c0be816302d61a140a0816d02e603c41ff8aef15ba2a8c1ae815909f641f20b6cb0115e22b7c552835d09e503c60b5868502e60ffc96e852f0fde0b8c16c8ed101e21f5c3108f6f02d905ce5768adb154217e4887416b95a62b9c5848b21162a0d740ac82b10a5e42aa09fc525027d05069089175024504fe2a790930a1a2e8c1c0837d08161af4097c47d1fee0f9c7f140a38066153c009909321821e7c827837d0b9a17740b180a308c2116c21480a70dc616bc7d882050b61028e2a7879f0d661bc45d1906f12be09dc05185b68067153c009845308ae00cc08ed2ab0a92424c1c1837d210201a41e8823a8067153c009854900a64564849838306fa00cc591845505e62cfc08e8c4d17022fcc628932317a90476179844f08da04743db8729174e2bea08ec2f308aa0af459d8ad5155e4c8c57440338026456422a8193089e1154019811d0e322bda08ec01322b2113c57c403380260df41c184550a1a17e401986850e322aac8878ae480670ff42fc80130a9e0df44578383089e15248ac845521262ce459983f3155a2b9c2b287ef0432183c40a40138066004c28d8b22819b1ab42e34069a57a0b7a00ec2a31191004e00e80690066004a063c47b08aa1194362917309820f3c08e812e8027153c28d8b250e26119c0098b20803b146c00e8033013102f60328b0081330e645924097818e4d5200ec51b00d2117c22a80330d26074c04c801d0d26074c2328467012e12a404c8455014e02f437183f90b0e2c3c5808b1d0a6a171a05ec46508ce025c2ec80a70dc64cd432586450c7e40e400081d7068e0e141bb827b26a9007652f8c43185e2ec46098c5b003a0fec9be8619077e403a04cc46508ce025c2ec845f013219740c680f50ce619c437180bd1f4e1b9431f817307460722058d3a30cad01a603480330a3612ca034c0330a362c92009c0391026082c00940338066280c2928068810f159410c91ae80d301a4019854f010e2814058846708ca0ed413a40b1827e02c2043ca0508461c4c500845508ca119c27882bb0d2608cc0e980a7268e1b8c92882650736161c4248351147615cc4fd40698066153c2868069010e00fc146408788aa13c40668a05010e02843898298810f115423284670d2608cc04381d3014e0994371884920721c941a88a3b04a501a6034803f016101a627882bb084602c41198087083d00ce292814100d213c4019854f0a1a058c0b582f303ee04fc092846708ca03641668b3f161614cc164413f846604fa0fbc16b03ee0bce0ac8ae883ef13c462081f70e52213c58b8b0b0d524d820b5c45308aa115c0b583b5024905ae22b845508a605ac09242c99d9e1b3c75f416b814e4cd435a848b02d62ba2000c001226d09f600086408013000400442778002124212fc0010ed5095e000834a80a3000402840e580020392122c00105e509060008256844f0004830421780021cba109c001072d0836000820c841f0004107420180024c6202ac00100a90796000921c83af00043b441c9800209120c5c00104ed00be000802e831300041f240b9800202e20c1c001048102de00080b682fb000422241778002089a0b4c001250905760009204828b0004215413d8002211a07cc00101f103fe00084b48123000404840d58002179a034c0010dea00cc2a7850d028205140be80ff167e2c2c34f85330c3a0b3c235847108da11bc0bb8b1715860de456a831100d21b043118ff709121dec0f3907b0df101a65618b0b15f6119c278854f166a01a41b4822300360a8c3019365073635740b4834e80d30c441fe88b9117a14341648a950bfa0d7c04d841d1bea387441c8e131c2e1f3409e86cb042e084c1c98fd700d21c7c06a815d07761cb20bec03f162e3f7c585414588a6115422b812509e21a4c11980a7076a1b7c37186b50b0e2c5c57d8ad504362cd423684170fde40641bd8805155d05065a180338a4a00ca097c1d7062d02660c686e303d2003204bc2fb075d00fe00084730dea1a4c4098437028a04ba019c033007e025c04c871309e22c2457c85330315027e3898ae6813300fc01984f10a1a13145758afd16820d742fc86850df60cfc41b4097807e1154092403f800200cc2a7850d0466)))) (q (q (q (ReplayFast.packedGroup 6 0x455c04a845f0312058c200814080a30a8c29f86f1032e3edc1398027003e03548ab845f081d001e02c838914ba1c3400e838d0576027429f8077054601a4158838306fa0d840c787b30f421c3c1c6838907021bc40038117217a3d1c02889ed03262802003c2a3000e2ab453e8a990e0e2a9a003c60105620d840c787b30f421ed47df828304320a0403581c704da1884003823115d901ae0cb806b01cb0ac43768b1116662a3c55e86b106221a248c483531d1635e479687b3095640f2035c19724ed0166386870f013a01dc034801d071a0e241c1838106fa046429f80590a5a0ac480580e480b314b41588283000a46cc02c807121ca455c1fa845b07ce3014307806b0b6a425c31e881f1fae082c799814080b30a0c17e900b22ae03ac92d85bf258a183c02c85b50c7a20747ab818f023a04fc501411d86ba0d6c4f441198a7e0e241c184cf0e1a0e34194870f013a01dc03482b1003a0e041be8391023200140418005099e43948ab8095174604745858b1716462cfc561864f14050476304811d02c601f40ec411d8de2043c10081d90802090c0044119a1ca14b4072cb3b22ae2c7c79989fe813b11540348077003a0e341c48383072202741c8801d045902761418aab043225ac35d8b310c36073c7ea809d0f0a2c7c4ff8f570689031626e853f0ac1001e61c86a5038e001c06282f4813b18bc2a3809c814714fc26a81fa80d301a41258077003a0e041c880a305462e0c22a827d0a5a2b345658a8107fe17ec13789ee817f135400240a38702092c0518ad10e322b4a051c01d071a0e241c1838107221bc408c8ad1045a085c0fd86e302e61c3c10480a308b618242d780e5085e451c139814504c501a629d9093003a0e341c4838106fa0e4408e827d0d7a4bf423d839103f6136c4b38069017d09f60fd800515a209ee23285b8823b18bc04ed2ab080e027422680eb07ce0472125c3810712402c56a422d8a921504116407787020df403b8ac6845b00140fd421789ba001203bc077071a257a0b5c2ed02e5046635982ba80ef0df40b58ae3212601dc15182bd0dce1bdc1c6838907060e041c88ae7153a0b845c1915b0a762b7456d8adf0c4211b40cb81c7000e09ec55983610f0e0c446bc8118832f1aec31286f1258a1614125859f079a08b413e416b87220df41c18389071a01dc151816b0e1a2a7417081cf0c3609ec3c3896b17063f5c56d819715b905ae03b82a3071a0e241c1837d0722458c54e82e115ba073c30d827b0f0e3f5c0cb816a80ef0af41be807683f702542b0418388864932072c62b21261bc422193590a7e097c7d2908f042e060c960407795ce1c64572400783f6001a028c389072201f43af80e500a201da15ec37d0712402c574416786fa2ba200ec37d113e0e341c4838307020e4415e8167003a126c4a7835d10cd00760b3801d129e297402e80611ece0aa200ec94b06ae0d6c48b88cd003a1c644a34167a5b60a0c16382d906ae0d6c1ae89eb04320b7c4e5892f11ca007459c816713750b7e16c828305c60a8c16f42e38432237c4c181cf0c3609ec3c386cd21b90b7e38c88b485b3017403082e305b20b7c48742e380ba01844e782df8d2e3eac87b82a885b308640e7861b04f61e1c7eb88b7250e22b2163c49b117e0d744f5835d0d66086416386af039e186c13d87871fae15e42c39048858f4b6c43d42bd87060a0c16382bd11250b1e1c0889a857b4b6c14088b085770ca427482e881f303e424341e58f12079214cc5510a9a00ca143c6850a2a289213dd051073507be00290c083871bb461941b18d764d5a065c35d0b7608549c183430e5213da047d09f011e032a095c00b230606c4219812b0d76459437785270d321a5c5d1822707b506c6095915b13e904ae4fe812b070227ba095c12b070627aa095c1b102560ac48b2849b03862ce450690f306ea1a0c51183e914ca201485d91ff100e0b1c7fe41c38562070c2c890bb062227b41ba89e8838745947b38a0a836304ac8b2849b070627ac0e189ff039e06c20e1c21516720a1c0b38a6483631a847ec92d482570df44f840f18a764e7c01e851b017b10241ea40b38b0e171a003d147000d0286197801c811302f459e400b89aa139429391830d2e1c041a886fd0bd2181c005939306e2139c2e980a122ca07bc044927901662c9426a84e50a4e460c34b870106a21bf42f4860700164e4c1b884e70ba602848b281ef011249e40598717164102ce059812b01e22d4c38b8b5482571b5c5f740f182c6144404d8de30eca1c5c26240b3816604ac28880f0825704ac38b8af882572e94610827b183102ce5428511016605645b28b4b16e211b435185c281671c5c0b28b608113058c095808916ae2dbc5af8b510a220592044c4c701122e6c5f58bfb0a22026c0d88eb11bc6070c00f80b281132ce459e8b1315ee2ca455f808908da15fc343865084f708540d882af229e428a095cbf5181a2d9c5d6812b18ad07be002838116722b440f78bf516ce2eb43838c5683df131c5728a910dd608543fe87b50f661edc82e872903de302460a873b174107be10a857f0136311411f8baa8017459426a800b000a27fa005c4e51402002c29386970dfa181c380916527261c5c2018a0b14c64c5c51a40a18d2e149c23a81ef24523c2c5a3400b89aa139405085270d2e) (ReplayFast.packedGroup 6 0x1c5c3768a11144e29a410a8563258e172a0feca37141a2b0453286ed042a4c243da918883a715640e941d98492292c0fe81d9049204ac5254249849211da026cfed009a4e7a124c2490e2a2934849863106fa0e0410b8a4713d628c451490c103b6286a124c52d0e2a293410b853b0a7e43045218a4114361a34768835706fa28c20fec49b1491076638b8a4c83af1bcc99a84e50a360cdc0ae805a81970cbc27293350a52149416d86e3228a023408993b9040a032a0e9c55d012905ee14a821f2619042e24b810b092904a622c800c824f48448088129024e12540128075076d05161198384825b09240a240c18c660302091c53d097902b607081d6808b1194056806f02c1003e022800f1405011624d804522ca27fa022c0270259003e02289ff001e27e40138a050e26117c50089f300d6143c4fb86a908da115416789f4801f01144ff800f004e281413a820b1ef1042635a80b384024cd2007c04513fe14b40138a05001e0424349806b08be139411989f713e6074c190845508ce11944fe89f50a96048c1fd805b016606ca084c0270519011602280278212150401341418aa208ea013c9f5021204ac5018027140214ec4fc83ff0e3227fc5c189f708da1a8c1c089ef0d0a1b9c1c1837d13d627c4310845f056208644f985f926be4572013c9f502121bc43598693028227fc0138473102600e405c817b0961009e4fa802713fa18640a089ff021214b40958a0313ee1ab41df906f0b0e15dc40387eb0a76117c4fc8ffb13e5009e4fa814113fe1a4c359916d04aa41542ce81d300724864013838303f90506084812b140617b410b86130a764354979838313f227bc4f689eb07fe0df44fd89f10ac60d5c0e1410982120504359879f0d2627fc00291b30db608741c7823a828309940ec89ff1f461afc084909302560e0c1be845f028109960ec845513fd076609586c88213458c4ff85490d7a424c0958a030de23fdc0c586d303b1003e007810884c7003c13d4059801e01620fdc00f03f501c60078070845b003c116425f801e0a62028c00f00a107de00781f684af003c12f4029801e00a2077c00f01dd031e00780c68027003c009423b801e08ea04ac00f012900ce0078032829f003c0a7424b801e1dc20c3c00f030d090e00784de815b003c0564235801e13b2118c00f04690636007818c8443003c110422b801e0b3210ec00f0a15082e00782b68403003c1d341ed801e09e20ddc00f0ced0036007800c832f003c19e4193801e08720c7c00f064d0586007831682bf003c1874123801e0c1a065c00f1e91029e00783008103003c17e4079801e0bea031c00f05d9018600782ea80bf003c174405d801e0b02026c00f05cd011e00782e4802f003c03c4015814e003e023800f00ba005c00a806302be129c026857b045614e4234404d802e011c00a815f06fa003c0c788b4808f003c02680470aae15740c9838b0e05011e026800f10b2157c2ae88b5117e0e3c10583910716011c0c7875506c6430444b404d809a216402f805d002e00540408115112e018444f83870196126c1b988b71f1a048c2ac806c8197003c45a88bf041617b401588930706063a040d397001e22d40c792f30ea901a60ac80ca80c32164076807d08524782026c37d001e017403088b506f60de4449804d055244340c7404d801e22d442c805d002a01341b683671f1a06ec447404d801e22d40c7805f00c2126c1b58fee809701b41a486d080930d3c1c7807a801f07b427281ed00d2058402f805d00c2018c00788c2808f012c02380490eb5003e100804d11361c4c45b825508be01ac45888a108aa08042fc8565114e1bdc42c88a5010209fc449819706f6223c44f800f0511082e42c85150a2622846c988a883db0584100805f00ba018403181ed1185058610592db040221640268017002a14ec29f854102c20df445888a7114a227c45483bf0a2605642a78ec884170df442c84550f3e080445288b7113e0e0c342889308be1a0445042098b0e2ee2100d165117d07b638988b6832f087c14a86290e11064e02e806308961814234418f80be0174030806311861c5445f4185a262125405284bc82d72cbc5958713165904fe58f8b210b2e2c6a08ec6bb0e8504661ad9388822f14ec28385050bb619c48ab41098aa20992072c4bf09c211cc415908c81ab06143a640a384ae080204ec367056a1d5a02ac695052642fc2ec8054811b198c198408387ea123a03bc027236d01c60d0819f00f101ae26e86b700d6331c33482ff0dc6119423380a680d71adc26e845f0bb21a4c99a847300d602941d6808c80d711cc34986b703d90076357801c80d30c94024804b0891016615b839b05360a94153816a80a314fc0fd401d8c36073c964400780d201dc00e838d07120e0c1c0837d07220274003805100b201c4051806a80e309ec0fd406ba1260a0c2678071024e0f4c4af900b03f603941b0800505022aaa02cc007003a0e4408481fa80a300741c880a300a2001c849806900ee00741c4838307220a0c80581fb000a139c2718aab16622cec17e828106b62a42028c007003a0e048b18050801f05c400740078a7e0e040038059003a0146152838d07120e4413d8083062d001e1c4805914ba1c3400e838d054e0a8c387809d07060e041be83910de2001c29f805104f6)) (q (ReplayFast.packedGroup 6 0x42f403f4091831601fe0c2812680eb003c01b849b230645949c98115034a052c966816301a9017600585270ac2052408a401180223e2c18e82ee8023167c00882ee809b018c2b04047801e011c026918315e501369c9804d23062b62026c04d23064e5c55a80371ece0e045648707150901368c18afc806f460c24d8527006e01d457c4037a016126c8b28b39272e4e4c34b90f3025628f40ec8a791eee184452d83fd03f900c620a823e805b13940fd4029800a07ea00bc4dd03f5004e37a844101c205dc064400d856a00340778fa6801b003415a8013065609b40e0855703720132009c01302920582009c00d0d363eac1be80c70dea03bc0fd801302c20e6c02e810d0c8619240484011865a0cac00b400d815e0df4067837900620dec34d8fab001a031c15a845508ca117c07781fb03a6403403281cd03820e44024807100fe442c0f1820527523cc41a7801100523c947108f411e8a04cc01b802d07c5033e22a854a815f033c15a80af069e0de47e980c701a609b42ab855d08aa0392069c0cf02c102be15a82230452034c05781bf0ad9034e15a85dd0baa033c5b580d701d20e3c069801681af0ad4067826d02c1034e2ee85d50382081432640cf865a044c189400d801a0ccc0e6814901ad0036197800d01d2035a006c0c7001a1b8a063c2b5018e3e9c0a981b704060582063c14d02c20ad42af826c815f081c20940a3814602bc03a918315f102be29380a395822cfc38284f1024a115409e80a30cb214041bc8f3315cd028e59f83630a261c14092845516120ec441b82851655022e28d84d50a6e11fc13e8185018e42f203bc0ab0dc5017e03b914c8093017c111855f01160124912838f04e649443a5408b80be038c05180af0042157c111808b069e19cc1b686f50cd609048d881028147157c111808b069e19cc1b686f50cd6090433f842d00bd022e02f922506fa4e4c22f812480bf022c272805e8117017c04586e3071e07ea049c3a50929022e12d86e104464c2c02f820507ea16bc35a81fb029e074c36f9251036a140c15f408382b6022202fc37d0532088c985812480330e2404583910546020c00c814d09c6017a045c2a50116020c0b082a30c92117c93c8643019e0e4400c806d07261fc40aa80fd0126028a067c2a50722022c04181610c86117c15192790c92043c1c484010fe20242045c08307221582041c39104c60252020c21b168500a6014838b1d2100a61a880291baa0e4474380f7071e022c7468041010500a61c892432482489413985550051020e1c88e87046e034a020c0411d1a00b471280cf04d63a0c92182c50292157c0748083026e3a62069c3911d0e07cc71280d305161e2c3a281f08117037404540ab88ce119400a4041808216b2054c0a909ca14342ec845f08ce11940c686930216052c0ae82310d220232054c4e50a1a4ac42ec845f00d64cd449986b9226202342d385a901ea0e8c05481610c8a05240f480ab02d205dc21c40aba66a1ae4272850d226224cc2d481610292169c22f808d0746176400080a912be03cc1cd40a98c9624ca023c52700e900a634d83b30c121a6c84d8047044a00a4088824a808f182484d825d04c206f405480ab008e064a09fc713158104f65a09363164104e62c292830b05041e3fa87971f9a1b340ea40758f72104493c8107206601d40ba800b0d2e0f548524075820e06440e290330d2e12ec37e85ff001604540a5874d00ea01cc99a407588224b343a881390d9a04fc0bc836b027901ce03980750365045634b86990dde089c08a83ed0119071634c86970dfa17fc785917f0822041c0c890330ac22e8c29c836b02c506ce21e81b2820f104434c81070a22126c3ae903306a20dac0d28a8b15722b7c58d813f013608547e68d8f047d069600586990976148c91481a4820f041c1c59032820f091c08386990822058c95e81a50d2e42542a99090834b0edc34b807507de3c2c1ea4107820e026c75484bb04f5041e20881e50936067c885855f1c360e4470481a51c46459408341a58d3207141fa814f1c02045470881a51b99045634c8115004a11e43a041a58abe06920f2d2791be5069670d86cf05962b0209ec4f10eca14440b18de304a23ad2064c0c90c4e04f202ac32f03da0154105839a80ab099c1b380550d36257414d4055a18a0d9c11082670b3a0e14197869b0bb21ae4159805503ca069202ac6b900a90a6e110838481af07b406b422184161a4c11084e5084a07da110c6b30c4a07b47b685a90b4e08842318015065106ae33581aa823b18ac08e416d8de205b2034c51300d10a6637a8420848b121412242958c4a1202149c5f30ae5090e12182d682771bac31640858276021211ac36f046900be017821283db0a9c152838d00c6192c371415f82be07b43714187830e1b8a146c2750e321662144c7791529040e335810285031ac417c42658a7e099213cc6ef0cca1bd437886f31a36131413a871504f21764266427d89aa039213dca8302b22a2a13cc4c50b321c5c3898279098e4c04179427996464c0458f427585e62c8a135c26704d645f4712427381c6483a136c32b175e0702132c6bd1fed0616239818484ab039c00b40b98d2602e4409424989aa07ea0ebc4e50d6a431c0eb41d9893607641fd861302560dac1b9837103fa147c1fd86130bde) (ReplayFast.packedGroup 6 0x8cc0eb828f024e2cdc11e83ab077e03cc080852d007501ae38a8b1880ab043c37380a1161a1c4c38a8b09160e07b422f80a900d6082c02a823315da2bfc11d8ab709722b2c2fc86b10d1a060c58084e50d861a4c093807707aa02f40fb8587020a0aac0b58351160604d41268084830713c4298846d1ff2152c3f68db3207902861c080a103062c1c6168aff1596043c3738383000e0df41108aa108be2b6c5848aed0562086434285f9030a424c582861b030e2c049cf8fed02ae08249a9418788da0ff40ca4185821e14b429d80c71601060e56580a1185a2bfc087802707060df4827939b03de2a8456d852d16022adc1ab868d03b63b44582810915d90286312870f160e009c10b818280ab043c389871500aa2c24583936d0152082c11980a115962c0c1298a8680ab043c3898715161201545834183818607ea06fc0df0d261354846847307e206ec10e8461075905ee29f84d500de07ea0bcd387202905de26e80508023180c1518455043e18a45bc88310ff2119c008930282eb2c7c2878af682e31b8c1fa8fb082d73c7c74384a51e450146037805082d318a4301821f001205ea07cc0f90931059e03580cf0ac103ce0798e9909423a6a079c0f31e8212b479d40f389423cf2058c027016203ca0adc5d10bc609720aad25f04b643ac99b83f504a904f60b8813c82a7054c010800e82a7074c1c78ffe81932b5c085871315a5002e00580c88083002c020414f801622420a5c00b03fd052600583de8287002c13a413d80160a2209bc00b02d5015e00580568047002c0114033801600ca099c00b043504be00583608257002c3a4412580160a7a090c00b26d5046e005934c822b002c457411380162e52088c00b162d043e0058b0a821b002c557410b80162b52081c00b168503f60058ae881f7002c59a40f580162cea079c00b18b903be005837681db002c56140e580162bea06bc00b152903560058b2c814b002c4d1409981da003a037c265028614fc849854909aa1af41c0812e803f2a4c3898a96802f10cc00f806f170640ec04c80270702005a04cc00b163e2cec2668ae501de2aaa037c00b003e058c2198021014a005c0378ed30492156c0b58067013217cc1ff80d716822bac164835d072a3b12033c00b0ee5005e01084dd0d6e005c0cf81a1071e11f403382430dc60fac09085a520f1029686f801f02c6008403781d31da501be00584c504ea1c4c2cc401f86fa007c1bd8379004201bc26e8017033e06841c7818680df002c3608021024a0f2422f816b00de01c42d0819b257202948a3855d102d007e1bd837d08660de40058021003e01bc06a90c506ce003409240d58016442401080d5007e07fa06ac00b07220e2c213804907bd01be0108248803f07840ef801f057e4a04037838b06ce0da425b8f8d03cd028e00592a8804b1fc413c402181ca01ac012853f0a7a008458487131619008600580250a6e14fc072806b0132144c06a81ff04be14b41ff855701461c4c079837901b22b5c56280d106c60ab426a845f15fa00842fc81ca81e7144c2628aeb01df0d7410c85bb0681028e5a080a301b21664573835d03b903661b3800c81ab14fc06c80d481d312cc59240d9804a14fc29e85370a5a01ac22f837f06f60c243b183fb0bf2026406b8b41098a2bac342811a81af1c4c1378ae6804b002c29b8b230016039429f853d04be14dc2ab8b0b01b22d0c34f84d501ae117c3a480250041039629f80d581aa038e005812481c3002c59140dd835e2bf206cc00b01aa2cfa06bc00b0a7e2d0c06a86c501b21b0459a8ad5167e14f45858537024a002c591845f0e924da434f9361059e2134425865f25f1008624a845d00423f74909806c804b002c26a801907fe187412f85370a5a00941cd90a526c209e4426818b0fae4d0c861402588ce119426a822b01de41a40a581bb05ba42f401292b90306430a06ac00b04be137435b869301be423486a8813217a430c10080a4816b2b347bb8aca80070ccc2758113016a1b8c18c8002816b0b5403d409395222b9455f82af229501d688f800880bb009c59c400b8d2e14ac0e9800b00ba024c24b405d8016074c37e8607272e02d402e855700e9034e8d986e316b20232064cb23131a2d0a05ec46507a5011e1c78812804f011c06480bd093e00140138b2106fa03c2013c0470192009c1c08ad2804f011c06980c9017a17b40138b0907fe14bc1be8ae704de003a063cf33001d009e27880c7008e034c0648aad017a127c002915b045a2ccc1be838b039e2b9c0b18027056208640ac835d1e660a042518ec0818f0e0c06440bd81920e0c0238aad0192011c05e8b090a922c5205ec0c9008e0e0456980d3019203541c080d7017a457c30a85ed0dce011c5738b21018e2cca06bc047162903561be80c881a7011c01bc037167d02de05b8090819318d402380370249011e38b8719008e2d0c064853f01a5032638b80470e32032419d8381017e2b548498383166a2abc991802701e20a32069c7190e2e011c58b80c907022b5429d854116462c2c1c18aaf0432160400740c98e321c5c0238166805302f429d8028818f0ffc10c81c8817b02f426a851b0a6e11fc2a1847b2682493425f40bd8c6a146c8b4854301f62e8c7e940918a6e45a437984d51eee146c048827c815f14ec05e939e80ff))) (q (q (ReplayFast.packedGroup 6 0x19c0768455020600dc34f813706fe052c011800f0302053c8b4800a804703942fa805507f6158c002810300d6053c045800a801303b40118603000a005401b85870dea0de4111837b003603240a583bd01f6188c004402380460104086402381ae00140818015006e1a7c133861f042200c407680d901fa003c011807b220621344248f5725d20014081845f01ca047c22a805480f700140818455029e02dc005401d8206187c00e40798a2a003a038c09f15d5010600a800506f60dfc0334031802a00dc06b801d000a04dc1bc931701f9007606b810d002a0014085806700820364076801d002a084401b8311055a001401b81030dd2117c09b80e50ac617dc11c81070efe00c439a40198032003a020c005002a038a00ec149001d00562728015003a48f4371838f0d260254206401d803a06b400790d5021600542d380f501aa17ac2c38005020601c407d908302220104070813303f2213448d90190ae22014329824f0241007600790d5021600542d380d5000a040c03880fb0d4e159437490830222007407682ad0d1e0104070813308da42140fc404181ea001401dcf770075007686a8015210604441f8800502060cbc85f809d011a451407e850d06a2059428d80e0802b005486a810a802b0014081807101f6185c35382f1002a1b8c03d85871026044400e81f9109a212480c8f5710663eec2bb880500aa071c05183b90c66010407681210562003c127932901c2035c10f820f06de1e44217404180e203ec00a88130222001408186a7003a07e442586e9055a0104070846d02a20352020c01510260444002810300e203ec371801d03f2161c426901910663ddc02a401d800a040c0208f77029d00561788005020601c407d830d065e0cd419b801501da0ab403c85872176043403f801d10961e84202401d866a0014081807101f61a9c00e80ab01e901fe2c38005020601c407d86170d4e044403f85b3003a053c09480f480ff00140818617109a212480c8f5710663eec02a81c701820dec06b918901f901e619780ed055a0cd41868005020601c407d86170d4e1ba406a868f0072044403b80f5003a1624426884b20321e843e8857709560bda038c6b520c6431c07686b5000a040c2c3859d0b4a168c07a80d50bd61a3c038837902161aac00e884d12363f342b880d7035a46cc1b48337002a0204073825a80e3435486380ed01fa0abc06a868f0b3a03d42f585a30b4a161c35a800502061ba408586ab0346035c00e884d1096246c3cb81510ae215bc23581ad07561a4c8d9830d066e0204038815b09320d4497640718d2603e4249401d8c2233b4296807103f50016378805d01ea0e0c01386b300fe044400281ef01da007407d838106fa042c07e80d50dda01e43d9814708d611b4349811d0586038436d839d250501e602e80f5004e0e0c03f81ef01da0e041be80fd0216043403c8b86803b017407a80270706007403f81ef01da001431d86b3021a0e0408582ad21760c348d9407f870201fc07d854900ba03d40138383003a18ec086810b100a202c40687d9100e01fc07d85650a92015402e80f5003a18e41c1810d0c2a14b42a280e10dd60ffc1348f4e80ff152402a805d01ea009c1c1801d0c72043430a86f10c56424c1be92f50a5a03f408a80e101aa08641ff85631e9e1f4c21d821708e602e41dc857c803b017407a80270d26007203cc355001d007602e80f5004e1acc1c1810d003a1b6c36e895d000a0c34085807901f6260c1be80fc80f31acc37892c5180a424c0d580fe803b161c02e80f5004e1acc1c1810d0c2a1bc41be896b042e05dc1c080fd21820f74088810b02260864186838f003a1ac43d181fb01f6071c3878585075204e202ec22100f2117c7bb80e506fa017203cc37d17060444070846d001e03f40a183810706042c086845f1f961954072405d80aa03541c180fd021a086437686210bea0fec2b180370d0e009c07a838102161a9415881c322ba0174070846d1706044202ec5f5004e03d4032805d025d019601380f5001e17d42b1803707f6104403280fd00f20e041c1810b021a188499081c30ff60d44011879505720a5203cc0fd006e10cc0818067016e1a7c0a7806b06fe0432035c721109a440a032c02701b203d202ec3fb06fa0e041c1829501fa042c08685870dda188404381b101f500ce019856080af204c26a84730d6e048c1e3853d086e113c0e9845700f201fa01dc02700aa00ec0888103029e015c07283fb0bde1ba402e906d0d6a03ec24e81f480bb139402a80e507f6040c0a781110b0e033407d86b504e24cd405381fb03ae152a02bc02700ba00ec31a84e50222040c02a90e1218e015c08580cb04ce0d441b7812101ae08540bc405d8a4a00ec08181110d521ba402a80ed004e1a4c27290d50212042c07d82ad0aca0354347935b100e1f1c336831f228100ee38a803b0a4a17b402a86351632017437a80e30d2613940848b37165e1a2c9ad88070f8e450406983ab065e0cdc24a808d044d017658c803b00aa2bac007835d0c6a038c34984e502122cdc27780e908ea2cbc9ad85890526201a01dc0550e2a2bf41fd863500d617b4309800f0a2a00ec0328b2522ce1c643f7872900ba1f5c42084e508761f0c1df817d158900ee38a8afd001e145431a806b00aa146c071869309ca) (ReplayFast.packedGroup 6 0x594589400b86fa2cf41bc8ad10d56000c29984f101ea003c28980170b7a2c4a003caab07062cf2001cb1f0006001c1be80e2800f003400182f10ec203d4009853b1fda0fe428d811702ae003400886bb073e001c1c1801900160d445728af716622aac15885f92519002e07a86e100162a445728b3115560c3408c4019807a146c2af80ae8027146c08b803d073e3ddc23a83c501760f2a001cb1f0006004c0068b1306fa2cf47bb805503ae2cc413f837b1555000e00183c1163d000e58f8013001a03d45898b3d15ca11d428d8f7709ca016c35882b100064d1402a810519da213442590190f2e006c186832f00322afa00dd33512661ad42c3883316610066346835705a1004e00d837d0032004c058401b82f6004c00682f103a200660098a5909b2204c1c780210065004e00682f10121004629d939922ad00365688381167a03d411993a280170e6c0058389071a00340758013052e057c0318011217d004e075800d0026002c1c4838d0722496c154848304d9004e150829d00160e341c8800d046a018c0b8401180e60b6a006c00701c5002e003801901c60e4400a823b00160dec1bc838d0506003414e82a1009a018c29686e30b0e004438a8ad115561aac30f8ced109a406440287271661004659e8ad7156217b430a863d103e3f5c4028727166d00361c480070032038c1c8800b06f60e3427281728017002c003828301c6005400680110e2a2a445728abf012608543da905d108a2ca2008ca97158a2bac10a91890f6a41744228b2e801b001c14e829105420e14071806321a9002e00380a5025e0a8c07180150e2a42c457240098002038a001c0891eb6450c59e400188be006400180090002002c0118137001e004400d800d06f20524009401b86a2007a008c3690021004e00180090002002c0118137003e0dec00780130023006c1818011034d004e001814b0026007200fc45500060da400783670026040c0768041023600c2009c68b0026007a011c07101f900260018001067600245bc8145000600040048b7908aa008c02a813701ba052c2b1868b20fa003a011c015006e040c06a810d0d3e008a004c009004a035400780030676005408180d7005603b4020810d0bee04f433c80e108aa019402a402b802a4c5c01b402580060094119801f026e0d6c345800f0006004a012c17f0012000c00080250016007a012c0030002002c09b807900060324158868b0069002e27280768013000c0728a8515e60374345823301522ed4564400380020174312838104420df414a8c2d000e117c32683830bd2119422a81d300aa33d40178ad915ba2a745708adf05c218842b1850f02750006004800b0002000c012845f070600ac56c8ae715062a7417085f907022b1c1c18a9d0dce2b842b1800f050e20fc41b901926224a1c02a915b15c500ae012800108be0e04001800b001200ac1fb802f8706003c017804515e62be4564868b262e0ac455a80db0d361434095853b022e0d3407b8730808b1454024868501b601141588a9a80932cac556868b008b14542fd903501b61a040ac82b1016900be09e8a8515262a0453e85f90a2a1a1415882e1202d00ae01283830002117c001800b001200ac5428a9314fa17e4342800f01e2049413d903480570094000862508be1bc4001800b0012191410681d3001e03c40b1802b07160e1c2b0874d02de14b43678069164100ae095835b1c2a09dc04d8af0804b000409b800f00121a2c001800100e2002c00f835b002717ec22f845501ba015428a83c316b5000e1be80010016002400c845f01ba0dec0a5801306f2000a009c6450026119c232819f0aba003c2478515071600343b69366800700041be82570c7e117c00586f50c8a119c0c4800303f6003c0258245029a135402286c680070024000837d01b2019c346825708aa0154322837b0296188422f80dd0bf218fc00586f508ce0624296802500f2000a012c0d90c7e117c00586f50c8a119c0c4837d000200641cd81530e6e033c0c78098800714041a88349070e1bec00788370e9a3d2c67680d08003002c11085d908be082c11d85a70b5202ac02c8003068e0184000816707460a3a001c0ab001601642d4816108be000c077400b8032180c00582210466176410580ab07360da41c2862902d202b404b400b8c06006400586f506d2006c938863f005d00462ab80488017117c0058011004a067c007845500aa0024015816d02c20e2c1028780805701c40a5806701ba04dc310868d0bf214541fd85631fc900960cf838b03310046005845500aa00240088351001e00ac22f81d306fe0e0c3b180c900e2019c2fc851507f64df4158868d004a20fc41e883702d21ec43cb8f75035a107416990ac8057002402f80710012002c0a5845500aa003c015845f01b900ae2fc85150d0200ac3428ac080bf004400786030032115411786350de218941c0845f185a05b404781d3070e049c035930d228e08140b084e701e2017a035c00f0352142402fd0a502561d3c3a6808502610046005800900320e6c008806b0702117c12b91f70e6e125402f879480d70c34038814b070a0c8c0aa81ad0c1a019e09f8ac48017065c1b7819f08be1e540de81608013002406c8005002a04dc0818455006e1a7c03380fd06fe052c22f80228013002407e8005002a)) (q (ReplayFast.packedGroup 4 0x2fc0014007800600040138217070200140fd870f0052074c00381ef22b21acc1be86f1001e058c004815d01660032004c07d00da04b412c8074800b030c001c001000a000c00580910075000e00180010e2a001456b85ed00122b140088b190d6211b40078513033a158c59740118006000438a801115d6009c37a803f102600e40a080de8023003c00180010e2a00245628357000a2b5c15680270bda144c3e18159106e1fa47ba90b50ffa14b42e4802d0086011c58c40098006000438a800515ae009c8628b19001e1ac40048aeb05622cbc1ae85130d161712004c001004e0cbc499858700061c542948b37000a2b5c1bd809d156206b440288070f8e4a445974005800208cc0134003800a005400440018002000a005c6350015003631a8ba2801703a4070400780de0312001c00b000603d43738055001a1c140bd837d00a6456c8ac8b1315ca2b445988b3908da0ac4342800709961b34027400d80160154227800d15ca0de407180f515ee17e400184f102ea00345728b3d0016015402b8b1301063fec3948841109e003c3e18abf0a520dec0f5400d967a002c02a800301c608cc56882b100ae2c4c127800e8017000c07a800b15ca003459e817b16260e042978ad10562031a006c00b15ca000c27880f50a66003c289835d002e) (ReplayFast.packedGroup 1 0x802700060024002838103f61c3c000802900a207bc00381d306fa1bc4007821301de058c20040098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29261 : (runProg 6 (evenMask 217) (s29261,get4 s29261 0) p29261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h95 h96 h104 h106 h112 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29261 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3780,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1900 117),Z5585,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2782 117),Z6802,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4036 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1178,(R (R Z4906 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u121 Z2128 121),Z5869,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),Z7212,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4230 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z5004 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2336,Z6222,Z2336,Z2336⟩,⟨(R Z3207 u128 128),Z7502,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z665,Z4510,Z665,Z665⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5283,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2660,Z6514,Z2660,Z2660⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z4795 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,Z5706,Z1959,Z1959⟩,⟨(R u53 Z2822 53),Z6878,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z251,(R (R Z4076 u15 15) u79 79),Z251,Z251⟩,⟨(R u96 Z1222 96),(R (R Z4926 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,Z6014,Z2194,Z2194⟩,⟨(R u57 Z3001 57),Z7295,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4278,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1425 96),(R (R Z5033 u15 15) u79 79),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u106 Z2379 106),Z6294,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3323,Z7671,Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4618,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u65 Z1689 65),Z5359,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2699,Z6618,Z2699,Z2699⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R Z4850 u78 78),Z1103,Z1103⟩,⟨(R u104 Z2007 104),Z5794,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2892,Z7053,Z2892,Z2892⟩⟩,⟨⟨Z317,(R (R Z4118 u15 15) u79 79),Z317,Z317⟩,⟨(R u121 Z1280 121),(R (R Z4949 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z6076,Z2238,Z2238⟩,⟨(R u121 Z3039 121),Z7357,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4348 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1471 u31 31),(R (R Z5055 u15 15) u79 79),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u112 Z2435 112),Z6370,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3378,Z7843,Z3378,Z3378⟩⟩,⟨⟨(R Z914 u114 114),(R Z4690 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1788,Z5411,Z1788,Z1788⟩,⟨(R u53 Z2728 53),Z6732,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3986 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R (R Z4889 u78 78) u114 114),Z1126,Z1126⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5835,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z2929 57),Z7085,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4174,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1328,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1328,Z1328⟩,⟨Z2278,Z6154,Z2278,Z2278⟩,⟨Z3102,Z7430,Z3102,Z3102⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4406,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1518,Z5162,Z1518,Z1518⟩,⟨(R (R u112 Z2503 112) u128 128),Z6450,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3430⟩,⟨⟨Z969,Z4727,Z969,Z969⟩,⟨(R u4 Z1834 4),Z5501,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z6774,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R Z4763 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),Z5676,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2789 117),Z6825,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4046 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1189,(R (R Z4912 u15 15) u79 79),Z1189,Z1189⟩,⟨(R u106 Z2175 106),Z5958,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2950 57),Z7235,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4238,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u95 Z1385 95),(R (R Z5009 u15 15) u79 79),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2346,Z6238,Z2346,Z2346⟩,⟨(R Z3237 u31 31),Z7543,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z669,Z4542,Z669,Z669⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5302 u114 114),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2667,Z6526,Z2667,Z2667⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z4802 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z1965 104),Z5728,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2836 117),Z6934,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z264,(R (R Z4092 u15 15) u79 79),Z264,Z264⟩,⟨Z1231,(R (R Z4932 u15 15) u79 79),Z1231,Z1231⟩,⟨Z2202,Z6034,Z2202,Z2202⟩,⟨(R u57 Z3011 57),Z7303,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4294,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1430,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1430,Z1430⟩,⟨(R u112 Z2388 112),Z6310,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3337,Z7685,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z4634,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5371,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2710,Z6642,Z2710,Z2710⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1110,(R Z4856 u78 78),Z1110,Z1110⟩,⟨(R u104 Z2012 104),(R Z5806 u114 114),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u104 Z2901 104),Z7063,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z332 u79 79),Z4128,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1300,(R (R Z4954 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2242,Z6094,Z2242,Z2242⟩,⟨Z3052,Z7379,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z583 68),Z4358,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u95 Z1476 95),Z5086,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2444,Z6394,Z2444,Z2444⟩,Z3385⟩,⟨⟨Z922,Z4698,Z922,Z922⟩,⟨Z1799,Z5417,Z1799,Z1799⟩,⟨(R u53 Z2735 53),Z6738,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3994 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1132,(R (R Z4893 u78 78) u114 114),Z1132,Z1132⟩,⟨(R u104 Z2079 104),(R Z5855 u114 114),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z2933 121),Z7118,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4183,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1337,(R (R Z4977 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u106 Z2282 106),Z6178,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7446,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z653,Z4418,Z653,Z653⟩,⟨(R u96 Z1528 96),Z5170,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6462,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3472⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z5508,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6780,Z2753,Z2753⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R Z4767 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,Z5685,Z1924,Z1924⟩,⟨(R u53 Z2808 53),Z6835,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4054 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1210 96),(R (R Z4917 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2181 106),Z5974,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2973 121),Z7253,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4250,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1398,(R (R Z5024 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2357,Z6254,Z2357,Z2357⟩,⟨(R Z3258 u128 128),Z7592,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z758,Z4592,Z758,Z758⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5311,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2671,Z6550,Z2671,Z2671⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R Z4815 u78 78),Z1079,Z1079⟩,⟨Z1975,(R Z5739 u114 114),Z1975,Z1975⟩,⟨(R u117 Z2847 117),Z6949,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z277,(R (R Z4104 u15 15) u79 79),Z277,Z277⟩,⟨(R u57 Z1248 57),(R (R Z4936 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z6050,Z2219,Z2219⟩,⟨(R u57 Z3015 57),Z7316,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4306,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1435,(R (R Z5047 u15 15) u79 79),Z1435,Z1435⟩,⟨Z2413,Z6334,Z2413,Z2413⟩,⟨Z3353,Z7724,Z3353,Z3353⟩⟩,⟨⟨Z882,(R Z4674 u114 114),Z882,Z882⟩,⟨(R Z1736 u42 42),Z5396,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2716 u114 114),Z6682,(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3886,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,(R Z4871 u78 78),Z1116,Z1116⟩,⟨(R u104 Z2059 104),Z5812,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2917 57),Z7070,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4136,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1311,(R (R Z4962 u15 15) u79 79),Z1311,Z1311⟩,⟨(R Z2266 u42 42),Z6114,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3072,Z7390,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z590 68),Z4366,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z5111,Z1500,Z1500⟩,⟨(R u112 Z2484 112),Z6412,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3413⟩,⟨⟨Z938,Z4706,Z938,Z938⟩,⟨Z1815,Z5463,Z1815,Z1815⟩,⟨(R u117 Z2739 117),Z6746,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4018 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1155 u31 31),(R Z4898 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 Z2102 57),(R Z5860 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),Z7167,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4194,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z4994 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2295,Z6188,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7472,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z657,(R Z4490 u114 114),Z657,Z657⟩,⟨(R u96 Z1539 96),Z5191,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2582,Z6478,Z2582,Z2582⟩,Z3495⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z5540,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z6788,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3809,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R Z4783 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,(R Z5697 u114 114),Z1942,Z1942⟩,⟨(R u53 Z2818 53),Z6846,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z243,(R (R Z4062 u15 15) u79 79),Z243,Z243⟩,⟨(R u96 Z1216 96),(R (R Z4921 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2186 106),Z5990,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2979 121),Z7283,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4258,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1419 u32 32),(R (R Z5028 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2374 u42 42) u48 48),Z6278,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u64 Z3275 64),Z7644,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),Z4610,(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1649 96),(R Z5334 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2690,Z6562,Z2690,Z2690⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z4825 u78 78),Z1093,Z1093⟩,⟨Z1995,Z5750,Z1995,Z1995⟩,⟨(R u64 Z2874 64),Z6998,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z291,(R (R Z4113 u15 15) u79 79),Z291,Z291⟩,⟨(R u121 Z1271 121),(R (R Z4944 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z6062,Z2232,Z2232⟩,⟨(R u121 Z3029 121),Z7343,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4322,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1444,(R (R Z5051 u15 15) u79 79),Z1444,Z1444⟩,⟨(R u112 Z2429 112),Z6354,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3372,Z7812,Z3372,Z3372⟩⟩,⟨⟨Z892,(R Z4682 u114 114),Z892,Z892⟩,⟨Z1765,(R Z5406 u114 114),Z1765,Z1765⟩,⟨(R u53 Z2723 53),Z6702,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,(R Z4879 u78 78),Z1122,Z1122⟩,⟨(R u104 Z2066 104),(R Z5826 u114 114),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u57 Z2922 57),Z7078,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4166 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,(R (R Z4967 u15 15) u79 79),Z1317,Z1317⟩,⟨(R u106 Z2271 106),Z6130,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3098,Z7401,Z3098,Z3098⟩⟩,⟨⟨Z609,Z4390,Z609,Z609⟩,⟨Z1508,Z5136,Z1508,Z1508⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6430,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3422⟩,⟨⟨Z964,Z4722,Z964,Z964⟩,⟨(R u4 Z1822 4),Z5484,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),Z6764,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4031 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u95 Z1163 95),(R Z4902 u78 78),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5865,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),Z7198,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4212,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1367 u31 31),(R (R Z4999 u15 15) u79 79),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2319,Z6206,Z2319,Z2319⟩,⟨(R u64 Z3174 64),Z7484,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z661,Z4498,Z661,Z661⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5256,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2635,Z6493,Z2635,Z2635⟩,Z3503⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z5565,Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z6793,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z5586,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2783 117),Z6803,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4038 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R (R Z4907 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u106 Z2164 106),Z5871,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2946,Z7223,Z2946,Z2946⟩⟩,⟨⟨Z436,(R Z4232 u114 114),Z436,Z436⟩,⟨Z1377,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1377,Z1377⟩,⟨Z2342,Z6224,Z2342,Z2342⟩,⟨(R Z3208 u128 128),Z7508,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z666,Z4520,Z666,Z666⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5290,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2661,Z6518,Z2661,Z2661⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R Z4796 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1961 104),Z5721,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2833 117),Z6879,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z253,(R (R Z4078 u15 15) u79 79),Z253,Z253⟩,⟨(R u96 Z1223 96),(R (R Z4928 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2196,Z6018,Z2196,Z2196⟩,⟨(R u57 Z3002 57),Z7296,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4282,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1426 96),(R (R Z5034 u15 15) u79 79),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2380 106),Z6298,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3327,Z7678,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z814 1),Z4620,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5361,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2700,Z6622,Z2700,Z2700⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,(R Z4851 u78 78),Z1105,Z1105⟩,⟨(R u104 Z2008 104),Z5795,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u104 Z2895 104),Z7056,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4120 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1282,(R (R Z4950 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2239,Z6082,Z2239,Z2239⟩,⟨(R u121 Z3040 121),Z7358,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4350,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1472,(R (R Z5056 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2438,Z6382,Z2438,Z2438⟩,⟨Z3380,Z7846,Z3380,Z3380⟩⟩,⟨⟨(R Z915 u114 114),(R Z4692 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1789,Z5412,Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z6733,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3988 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R (R Z4890 u78 78) u114 114),Z1127,Z1127⟩,⟨(R u104 Z2072 104),Z5836,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2930 121),Z7108,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4178,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R (R Z4974 u15 15) u79 79),Z1331,Z1331⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6162,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3103 u128 128),Z7434,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4410,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1519,Z5163,Z1519,Z1519⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6453,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3469⟩,⟨⟨Z970,Z4728,Z970,Z970⟩,⟨(R u4 Z1838 4),Z5502,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z6775,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z4764 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),Z5678,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2805 u114 114),Z6826,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4048 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R (R Z4913 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2177 106),Z5962,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2951 57),Z7238,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4242,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1391,(R (R Z5010 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2347,Z6242,Z2347,Z2347⟩,⟨(R u95 Z3255 95),Z7561,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z670,Z4546,Z670,Z670⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5305,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2668,Z6538,Z2668,Z2668⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3841,Z35,Z35⟩,⟨(R u117 Z1069 117),(R Z4804 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z1966 104),Z5729,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2843 117),Z6942,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z270,(R (R (R Z4098 u15 15) u79 79) u114 114),Z270,Z270⟩,⟨Z1235,(R (R Z4933 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2204,Z6036,Z2204,Z2204⟩,⟨(R u57 Z3012 57),Z7304,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z546,Z4298,Z546,Z546⟩,⟨(R u96 Z1431 96),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2391 106),Z6318,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3341,Z7689,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),Z4638,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5386,Z1712,Z1712⟩,⟨(R Z2713 u114 114),Z6646,(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,(R Z4857 u78 78),Z1113,Z1113⟩,⟨Z2022,Z5808,Z2022,Z2022⟩,⟨(R u104 Z2904 104),Z7064,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z333 u79 79),Z4130,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1302,(R (R Z4955 u15 15) u79 79),Z1302,Z1302⟩,⟨(R (R Z2263 u42 42) u48 48),Z6102,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u64 Z3069 64),Z7381,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4360,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1481,Z5087,Z1481,Z1481⟩,⟨(R Z2453 u79 79),Z6402,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3386⟩,⟨⟨Z926,Z4700,Z926,Z926⟩,⟨Z1808,Z5430,Z1808,Z1808⟩,⟨(R u53 Z2736 53),Z6743,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4002 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,(R Z4894 u78 78),Z1135,Z1135⟩,⟨Z2083,(R Z5856 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2934 121),Z7125,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4184,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1338,(R (R Z4978 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u106 Z2284 106),Z6182,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7449,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z654,Z4470,Z654,Z654⟩,⟨(R u96 Z1530 96),(R Z5182 u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6466,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3489⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z5528,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z6781,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1030 53),(R (R Z4778 u78 78) u114 114),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1929,Z5686,Z1929,Z1929⟩,⟨(R u53 Z2809 53),Z6836,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4056 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1211,(R (R Z4918 u15 15) u79 79),Z1211,Z1211⟩,⟨(R u106 Z2183 106),Z5978,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7269,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4252,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1415 u32 32),(R (R Z5025 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2358,Z6262,Z2358,Z2358⟩,⟨(R u64 Z3265 64),Z7593,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4598 u114 114),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1643 96),Z5312,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2673,Z6552,Z2673,Z2673⟩,Z3551⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R Z4820 u78 78) u114 114),Z1087,Z1087⟩,⟨Z1977,(R Z5741 u114 114),Z1977,Z1977⟩,⟨(R u117 Z2848 117),Z6980,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4106 u15 15) u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1265 121),(R (R Z4938 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z6052,Z2224,Z2224⟩,⟨(R u121 Z3026 121),Z7333,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4308,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1436,(R (R Z5048 u15 15) u79 79),Z1436,Z1436⟩,⟨Z2415,Z6338,Z2415,Z2415⟩,⟨Z3355,Z7730,Z3355,Z3355⟩⟩,⟨⟨Z885,(R Z4676 u114 114),Z885,Z885⟩,⟨(R u106 Z1743 106),(R Z5403 u114 114),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2717,Z6689,Z2717,Z2717⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3892,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,(R Z4873 u78 78),Z1118,Z1118⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5814,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u57 Z2918 57),Z7071,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4142,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1313,(R (R Z4963 u15 15) u79 79),Z1313,Z1313⟩,⟨(R (R Z2268 u42 42) u48 48),Z6118,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3076,Z7392,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z592 68),Z4368,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,Z5112,Z1505,Z1505⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6418,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3415⟩,⟨⟨Z940,Z4708,Z940,Z940⟩,⟨Z1816,Z5476,Z1816,Z1816⟩,⟨(R u117 Z2740 117),Z6749,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4027 u78 78) u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1156,(R Z4899 u78 78),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5861 u114 114),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),Z7168,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4196,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1349,Z1349⟩,⟨Z2299,Z6194,Z2299,Z2299⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7479,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z658,(R Z4492 u114 114),Z658,Z658⟩,⟨(R u96 Z1541 96),Z5192,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2585,Z6482,Z2585,Z2585⟩,Z3498⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5557,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2758 53),Z6789,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1041 53),(R Z4788 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1945 u40 40),Z5703,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2819 53),Z6874,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z248,(R (R Z4064 u15 15) u79 79),Z248,Z248⟩,⟨(R u96 Z1217 96),(R (R Z4922 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2187 106),Z5998,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7287,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4260,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1420 u32 32),(R (R (R Z5030 u15 15) u79 79) u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6280,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z7648,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4612,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5336,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2691,Z6602,Z2691,Z2691⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R (R Z4843 u78 78) u114 114),Z1098,Z1098⟩,⟨(R Z1998 u40 40),Z5751,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u64 Z2877 64),Z7032,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4114 u15 15) u79 79),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1274 121),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2234,Z6064,Z2234,Z2234⟩,⟨(R u121 Z3036 121),Z7348,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4326,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,(R (R Z5052 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u112 Z2430 112),Z6358,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3373,Z7823,Z3373,Z3373⟩⟩,⟨⟨Z895,(R Z4684 u114 114),Z895,Z895⟩,⟨Z1771,(R Z5407 u114 114),Z1771,Z1771⟩,⟨(R u53 Z2724 53),Z6716,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3978 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1123,(R Z4880 u78 78),Z1123,Z1123⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5831,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z2926 57),Z7079,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4167 u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1320,(R (R Z4968 u15 15) u79 79),Z1320,Z1320⟩,⟨(R u112 Z2273 112),Z6138,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3099 u128 128),Z7413,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z644,(R Z4398 u114 114),Z644,Z644⟩,⟨Z1509,Z5144,Z1509,Z1509⟩,⟨(R u112 Z2493 112),Z6434,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3424⟩,⟨⟨Z966,Z4723,Z966,Z966⟩,⟨(R u4 Z1827 4),Z5487,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z6767,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3719⟩⟩,⟨⟨⟨Z175,(R Z4032 u78 78),Z175,Z175⟩,⟨(R u95 Z1166 95),(R Z4903 u78 78),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨(R u121 Z2121 121),Z5866,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),Z7199,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4218,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R (R Z5000 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2320,Z6208,Z2320,Z2320⟩,⟨Z3183,Z7486,Z3183,Z3183⟩⟩,⟨⟨Z662,Z4502,Z662,Z662⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5257,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2639,Z6494,Z2639,Z2639⟩,Z3505⟩,⟨⟨(R u68 Z1002 68),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R Z5573 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z6794,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),Z5661,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z6808,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4039 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1185,(R (R Z4909 u15 15) u79 79),Z1185,Z1185⟩,⟨(R u106 Z2166 106),Z5872,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2947 57),Z7224,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4234,Z440,Z440⟩,⟨(R u95 Z1379 95),(R (R Z5007 u15 15) u79 79),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2344,Z6226,Z2344,Z2344⟩,⟨Z3211,Z7512,Z3211,Z3211⟩⟩,⟨⟨Z667,(R Z4530 u114 114),Z667,Z667⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5291,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2665,Z6522,Z2665,Z2665⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),(R Z4797 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z1962 104),Z5722,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2834 117),Z6913,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z254,(R (R Z4080 u15 15) u79 79),Z254,Z254⟩,⟨(R u96 Z1226 96),(R (R Z4929 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2198,Z6022,Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z7297,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z543,(R Z4290 u114 114),Z543,Z543⟩,⟨(R u96 Z1427 96),(R (R Z5035 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6302,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3331,Z7682,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R Z4626 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5362,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2701,Z6634,Z2701,Z2701⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1107,(R (R Z4853 u78 78) u114 114),Z1107,Z1107⟩,⟨(R u104 Z2009 104),(R Z5803 u114 114),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2897 104),Z7057,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z329 u79 79),Z4122,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1288,(R (R Z4951 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2240,Z6086,Z2240,Z2240⟩,⟨(R u121 Z3041 121),Z7359,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4354,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1473 u31 31),Z5072,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2439,Z6386,Z2439,Z2439⟩,⟨Z3382,Z7849,Z3382,Z3382⟩⟩,⟨⟨(R Z916 u114 114),Z4694,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1790,Z5414,Z1790,Z1790⟩,⟨(R u53 Z2731 53),Z6736,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3990 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,(R (R Z4891 u78 78) u114 114),Z1128,Z1128⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5837,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u121 Z2931 121),Z7114,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4180,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,(R (R Z4975 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6170,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3104 u128 128),Z7440,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4414,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1520,Z5164,Z1520,Z1520⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6454,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3470⟩,⟨⟨(R u4 Z973 4),Z4730,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5505,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z6776,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3791,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z4765 u78 78),Z1018,Z1018⟩,⟨(R u117 Z1917 117),Z5683,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,Z6827,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4050 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z4915 u15 15) u79 79) u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2178 106),Z5966,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2953 57),Z7244,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z469,Z4246,Z469,Z469⟩,⟨Z1394,(R (R Z5011 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2348,Z6246,Z2348,Z2348⟩,⟨(R u95 Z3256 95),Z7578,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z671,Z4548,Z671,Z671⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5306,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2669,Z6542,Z2669,Z2669⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,(R Z4811 u78 78),Z1070,Z1070⟩,⟨Z1968,Z5730,Z1968,Z1968⟩,⟨(R u117 Z2844 117),Z6944,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1239 57),(R (R Z4934 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6042,Z2207,Z2207⟩,⟨(R u57 Z3013 57),Z7305,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4302,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1432 96),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2401,Z6322,Z2401,Z2401⟩,⟨Z3351,Z7690,Z3351,Z3351⟩⟩,⟨⟨Z864,Z4642,Z864,Z864⟩,⟨Z1724,Z5393,Z1724,Z1724⟩,⟨(R Z2714 u114 114),Z6674,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3884,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R Z4858 u78 78),Z1114,Z1114⟩,⟨Z2029,Z5809,Z2029,Z2029⟩,⟨(R Z2907 u128 128),Z7065,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z334,Z4132,Z334,Z334⟩,⟨Z1305,(R (R Z4958 u15 15) u79 79),Z1305,Z1305⟩,⟨(R (R Z2264 u42 42) u48 48),Z6106,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u64 Z3070 64),Z7388,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4362,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u95 Z1487 95),Z5101,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u112 Z2481 112),Z6406,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3388⟩,⟨⟨Z928,Z4702,Z928,Z928⟩,⟨Z1813,Z5453,Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z6744,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4014 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1151 u31 31),(R Z4895 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2095 57),(R Z5858 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),Z7133,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z387,Z4186,Z387,Z387⟩,⟨Z1339,(R (R Z4991 u15 15) u79 79),Z1339,Z1339⟩,⟨(R u112 Z2285 112),Z6184,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7451,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z655,Z4478,Z655,Z655⟩,⟨Z1531,Z5186,Z1531,Z1531⟩,⟨Z2576,Z6468,Z2576,Z2576⟩,Z3491⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5529,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2755 53),Z6782,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3805,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R Z4779 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,(R Z5694 u114 114),Z1931,Z1931⟩,⟨(R u53 Z2810 53),Z6844,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,(R (R Z4058 u15 15) u79 79),Z225,Z225⟩,⟨Z1212,(R (R Z4919 u15 15) u79 79),Z1212,Z1212⟩,⟨(R u106 Z2184 106),Z5982,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2976 121),Z7274,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4254,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1417 u32 32),(R (R Z5026 u15 15) u79 79),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2368,Z6266,Z2368,Z2368⟩,⟨(R u64 Z3266 64),Z7594,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4604,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u96 Z1644 96),Z5325,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2675,Z6554,Z2675,Z2675⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R Z4822 u78 78),Z1088,Z1088⟩,⟨Z1988,(R Z5742 u114 114),Z1988,Z1988⟩,⟨Z2859,Z6982,Z2859,Z2859⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4108 u15 15) u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1268 121),(R (R Z4940 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,Z6054,Z2226,Z2226⟩,⟨(R u121 Z3027 121),Z7339,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4310,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1438 96),(R (R Z5049 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2418,Z6342,Z2418,Z2418⟩,⟨Z3357,Z7750,Z3357,Z3357⟩⟩,⟨⟨Z888,(R Z4678 u114 114),Z888,Z888⟩,⟨(R u106 Z1749 106),(R Z5404 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2718 u114 114),Z6690,(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3915,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1119,(R Z4874 u78 78),Z1119,Z1119⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5815,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u57 Z2920 57),Z7072,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4154,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1315,(R (R Z4964 u15 15) u79 79),Z1315,Z1315⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6122,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3087,Z7393,Z3087,Z3087⟩⟩,⟨⟨Z595,Z4374,Z595,Z595⟩,⟨Z1506,Z5114,Z1506,Z1506⟩,⟨(R u112 Z2487 112),Z6422,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3417⟩,⟨⟨Z941,Z4714,Z941,Z941⟩,⟨Z1817,Z5479,Z1817,Z1817⟩,⟨(R u117 Z2741 117),Z6760,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4028 u78 78) u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u95 Z1160 95),(R Z4900 u78 78),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5862 u114 114),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2939 121),Z7185,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4198,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u31 31),(R (R Z4997 u15 15) u79 79),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2316,Z6196,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7481,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z659,Z4494,Z659,Z659⟩,⟨Z1544,Z5207,Z1544,Z1544⟩,⟨Z2623,Z6484,Z2623,Z2623⟩,Z3500⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5562,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2759 53),Z6790,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),(R (R Z4793 u78 78) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1948 u40 40),Z5704,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2820 53),Z6875,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z249,(R (R Z4066 u15 15) u79 79),Z249,Z249⟩,⟨(R u96 Z1219 96),(R (R Z4923 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2188 106),Z6002,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2999,Z7288,Z2999,Z2999⟩⟩,⟨⟨Z529,Z4266,Z529,Z529⟩,⟨(R u96 Z1421 96),(R (R Z5031 u15 15) u79 79),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u112 Z2376 112),Z6282,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,Z7649,Z3317,Z3317⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4614,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u1 Z1663 1),Z5339,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2697,Z6610,Z2697,Z2697⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨Z1100,(R Z4846 u78 78),Z1100,Z1100⟩,⟨(R Z2001 u40 40),Z5792,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2882 u40 40),Z7038,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4115 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1277 121),(R (R Z4947 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,Z6070,Z2236,Z2236⟩,⟨(R u121 Z3037 121),Z7349,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4336,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1469 u31 31),(R (R Z5053 u15 15) u79 79),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u112 Z2432 112),Z6362,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3375,Z7827,Z3375,Z3375⟩⟩,⟨⟨Z901,(R Z4686 u114 114),Z901,Z901⟩,⟨Z1773,Z5408,Z1773,Z1773⟩,⟨(R u53 Z2725 53),Z6719,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3982 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,(R Z4881 u78 78),Z1124,Z1124⟩,⟨(R u104 Z2068 104),Z5833,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2927 57),Z7080,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4170,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,(R (R Z4970 u15 15) u79 79),Z1325,Z1325⟩,⟨(R u112 Z2274 112),Z6142,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3100 u128 128),Z7419,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z645,(R Z4400 u114 114),Z645,Z645⟩,⟨Z1510,Z5146,Z1510,Z1510⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6440,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3425⟩,⟨⟨Z967,Z4725,Z967,Z967⟩,⟨(R u4 Z1828 4),(R Z5494 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z6768,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4034 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u95 Z1169 95),(R (R Z4904 u15 15) u79 79),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u121 Z2125 121),Z5867,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z7202,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4220,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1372 95),(R (R Z5001 u15 15) u79 79),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2321,Z6214,Z2321,Z2321⟩,⟨(R Z3205 u128 128),Z7491,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z663,Z4504,Z663,Z663⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5263,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2649,Z6502,Z2649,Z2649⟩,Z3527⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R Z5576 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z6795,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R Z4752 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1911 117),Z5675,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2788 117),Z6819,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4042 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1186,(R (R Z4910 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u106 Z2173 106),Z5954,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2948 57),Z7234,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z461,Z4236,Z461,Z461⟩,⟨(R u95 Z1384 95),(R (R Z5008 u15 15) u79 79),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2345,Z6234,Z2345,Z2345⟩,⟨(R u64 Z3219 64),Z7523,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z668,Z4538,Z668,Z668⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5301 u114 114),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2666,Z6524,Z2666,Z2666⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R Z4798 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z1963 104),Z5723,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2835 117),Z6914,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z257,(R (R Z4088 u15 15) u79 79),Z257,Z257⟩,⟨(R u96 Z1228 96),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2200,Z6030,Z2200,Z2200⟩,⟨(R u57 Z3010 57),Z7302,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4292 u114 114),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1429,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1429,Z1429⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6306,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3335,Z7683,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z845 65),(R Z4628 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5369,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2709,Z6638,Z2709,Z2709⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,(R Z4854 u78 78),Z1108,Z1108⟩,⟨(R u104 Z2010 104),(R Z5804 u114 114),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2898,Z7058,Z2898,Z2898⟩⟩,⟨⟨Z330,Z4126,Z330,Z330⟩,⟨Z1299,(R (R Z4952 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2241,Z6092,Z2241,Z2241⟩,⟨Z3050,Z7375,Z3050,Z3050⟩⟩,⟨⟨(R u68 Z581 68),Z4356,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u95 Z1475 95),Z5084,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2441,Z6390,Z2441,Z2441⟩,Z3384⟩,⟨⟨Z917,Z4697,Z917,Z917⟩,⟨Z1796,Z5416,Z1796,Z1796⟩,⟨(R u53 Z2732 53),Z6737,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3992 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R (R Z4892 u78 78) u114 114),Z1129,Z1129⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z5854 u114 114),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u121 Z2932 121),Z7116,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4182,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1336,(R (R Z4976 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6174,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7441,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4416,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1527 96),Z5168,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6456,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3471⟩,⟨⟨(R u4 Z976 4),Z4732,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5507,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2752 117),Z6777,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z4766 u78 78),Z1023,Z1023⟩,⟨Z1919,Z5684,Z1919,Z1919⟩,⟨(R u53 Z2807 53),Z6829,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4052 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R (R Z4916 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2180 106),Z5970,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2955 57),Z7246,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4248,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1396,(R (R Z5021 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2356,Z6250,Z2356,Z2356⟩,⟨(R u95 Z3257 95),Z7589,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z672,Z4550,Z672,Z672⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5309,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2670,Z6544,Z2670,Z2670⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R Z4812 u78 78),Z1076,Z1076⟩,⟨Z1970,Z5731,Z1970,Z1970⟩,⟨(R u117 Z2846 117),Z6946,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4102 u15 15) u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z4935 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨(R u57 Z3014 57),Z7310,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4304,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1433 96),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2412,Z6330,Z2412,Z2412⟩,⟨Z3352,Z7693,Z3352,Z3352⟩⟩,⟨⟨Z869,Z4646,Z869,Z869⟩,⟨(R Z1734 u42 42),Z5395,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2715 u114 114),Z6678,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3885,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1115,(R Z4868 u78 78),Z1115,Z1115⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5811,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u57 Z2916 57),Z7066,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4134,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1310,Z1310⟩,⟨(R (R Z2265 u42 42) u48 48),Z6110,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u64 Z3071 64),Z7389,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4364,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,(R Z5109 u114 114),Z1498,Z1498⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6410,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3412⟩,⟨⟨Z935,Z4704,Z935,Z935⟩,⟨Z1814,Z5462,Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z6745,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4016 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1153 u31 31),(R Z4897 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u57 Z2100 57),(R Z5859 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),Z7135,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4190,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,(R (R Z4993 u15 15) u79 79),Z1340,Z1340⟩,⟨(R u112 Z2287 112),Z6186,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7470,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z656,Z4482,Z656,Z656⟩,⟨(R u96 Z1537 96),Z5189,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2581,Z6474,Z2581,Z2581⟩,Z3493⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5531,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z6783,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1033 53),(R Z4780 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1933,(R Z5696 u114 114),Z1933,Z1933⟩,⟨(R u53 Z2817 53),Z6845,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R (R Z4060 u15 15) u79 79),Z228,Z228⟩,⟨(R u96 Z1213 96),(R (R Z4920 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2185 106),Z5986,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7275,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z493,Z4256,Z493,Z493⟩,⟨Z1418,(R (R Z5027 u15 15) u79 79),Z1418,Z1418⟩,⟨(R (R Z2370 u42 42) u48 48),Z6274,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u64 Z3269 64),Z7633,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),Z4606,(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1646 96),Z5326,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2677,Z6558,Z2677,Z2677⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R Z4823 u78 78),Z1090,Z1090⟩,⟨Z1990,Z5745,Z1990,Z1990⟩,⟨(R u64 Z2868 64),Z6997,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z281,(R (R Z4112 u15 15) u79 79),Z281,Z281⟩,⟨(R u121 Z1270 121),(R (R Z4941 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,Z6058,Z2228,Z2228⟩,⟨(R u121 Z3028 121),Z7341,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4314,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1439 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u112 Z2428 112),Z6350,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3359,Z7764,Z3359,Z3359⟩⟩,⟨⟨Z890,(R Z4681 u114 114),Z890,Z890⟩,⟨(R Z1761 u114 114),(R Z5405 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2722 53),Z6694,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z3974 u15 15) u78 78) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1120,(R Z4875 u78 78),Z1120,Z1120⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5824 u114 114),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u57 Z2921 57),Z7077,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4158,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,(R (R Z4965 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u106 Z2270 106),Z6126,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3093,Z7398,Z3093,Z3093⟩⟩,⟨⟨Z599,Z4388,Z599,Z599⟩,⟨Z1507,Z5134,Z1507,Z1507⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6424,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3418⟩,⟨⟨Z952,Z4718,Z952,Z952⟩,⟨Z1818,Z5480,Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z6761,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4030 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,(R Z4901 u78 78),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5864,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),Z7191,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4206,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u31 31),(R (R Z4998 u15 15) u79 79),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2318,Z6202,Z2318,Z2318⟩,⟨Z3158,Z7483,Z3158,Z3158⟩⟩,⟨⟨Z660,Z4496,Z660,Z660⟩,⟨(R Z1551 u78 78),Z5234,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2634,Z6486,Z2634,Z2634⟩,Z3501⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5564,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z6791,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R Z4794 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z1954 104),Z5705,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2821 53),Z6876,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z250,(R (R Z4068 u15 15) u79 79),Z250,Z250⟩,⟨Z1221,(R (R Z4925 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z7290,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z535,Z4270,Z535,Z535⟩,⟨Z1424,(R (R Z5032 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u112 Z2377 112),Z6286,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,Z7669,Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),Z4616,(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨(R u1 Z1668 1),(R Z5357 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2698,Z6614,Z2698,Z2698⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R Z4848 u78 78),Z1101,Z1101⟩,⟨(R u104 Z2004 104),Z5793,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),Z7042,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z304,(R (R Z4116 u15 15) u79 79),Z304,Z304⟩,⟨(R u121 Z1279 121),(R (R Z4948 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,Z6074,Z2237,Z2237⟩,⟨(R u121 Z3038 121),Z7350,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4346 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1470 u31 31),(R (R Z5054 u15 15) u79 79),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u112 Z2433 112),Z6364,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3376,Z7828,Z3376,Z3376⟩⟩,⟨⟨(R Z913 u114 114),(R Z4688 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1782,Z5409,Z1782,Z1782⟩,⟨(R u53 Z2726 53),Z6727,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3984 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R Z4882 u78 78),Z1125,Z1125⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5834,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z2928 57),Z7082,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4172,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R (R Z4971 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2276,Z6150,Z2276,Z2276⟩,⟨(R Z3101 u128 128),Z7424,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4402,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1517,Z5161,Z1517,Z1517⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6442,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3427⟩,⟨⟨Z968,Z4726,Z968,Z968⟩,⟨(R u4 Z1833 4),(R Z5498 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z6769,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4035 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u95 Z1172 95),(R (R Z4905 u15 15) u79 79),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u121 Z2126 121),Z5868,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),Z7205,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4222,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1373 95),(R (R Z5003 u15 15) u79 79),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2325,Z6218,Z2325,Z2325⟩,⟨(R Z3206 u128 128),Z7494,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z664,Z4506,Z664,Z664⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5266,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2658,Z6508,Z2658,Z2658⟩,Z3530⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z5583,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z6796,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29261 ok29261)
