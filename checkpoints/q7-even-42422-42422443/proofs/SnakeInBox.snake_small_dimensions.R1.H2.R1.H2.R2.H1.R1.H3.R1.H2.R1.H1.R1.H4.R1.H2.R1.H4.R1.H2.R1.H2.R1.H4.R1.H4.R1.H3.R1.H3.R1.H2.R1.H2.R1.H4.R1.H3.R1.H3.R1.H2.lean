import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s32815 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1153018271965249562) (lf 90117)) (node (lf 122606218043535) (lf 125353251864666) (lf 122606218043535) (lf 122606218043535)) (node (lf 175926021652528) (lf 102261024571450) (lf 175926021652528) (lf 175926021652528)) (node (lf 1958091) (lf 1022413883576811558) (lf 1958091) (lf 1958091))) (node (node (lf 1253521) (lf 3473789) (lf 1153029267752779812) (lf 1253521)) (node (lf 12416524455) (lf 8486285987109820284958) (lf 12416524455) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 136347764326476) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056439) (lf 5903624713299868942348) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 1080959577006932014) (lf 7969876249829001691198) (lf 1543675923)) (node (lf 1450033) (lf 9150395804158429397038) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1080990361923141722) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360888) (lf 1153009475066789902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50029859659795) (lf 117656804573260) (lf 50029859659795) (lf 50029859659795)) (node (lf 855785096216887446) (lf 963869282075787316) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 128108608413863) (lf 1022399588717477908) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178773) (lf 7969822183543728963604) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3277145) (lf 8560036935707285307424) (lf 1138823)) (node (lf 10805829785) (lf 8322285573) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 8855473085556978401338) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1022435874480783408) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 131950455947269) (lf 1153030367398641702) (lf 10403045515)) (node (lf 1532075) (lf 9371783745845017919518) (lf 1532075) (lf 1532075)) (node (lf 1728595) (lf 139646433181774) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 6493974566855176880140) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 98964972716084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 95663954706478) (lf 3959857203) (lf 3959857203)) (node (lf 16711885001) (lf 126452159529056) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 1153025967741452302) (lf 2089087) (lf 2089087))) (node (node (lf 12684894363) (lf 139646433067013) (lf 12684894363) (lf 12684894363)) (node (lf 16711622825) (lf 1116991671688183860) (lf 16711622825) (lf 16711622825)) (node (lf 66527500755017) (lf 1130491477466808342) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490079) (lf 5903651740395191353366) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155205) (lf 3359079) (lf 891816091050360864) (lf 1155205)) (node (lf 15369281699) (lf 1144039658604183652) (lf 15369281699) (lf 15369281699)) (node (lf 963880284776317062) (lf 139646433083468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17114718383) (lf 127558584074344) (lf 17114718383) (lf 17114718383))) (node (node (lf 43433863667727) (lf 963857190602063902) (lf 999903582692556848) (lf 43433863667727)) (node (lf 846773498378748044) (lf 86869740732446) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1777861) (lf 139646433460302) (lf 1777861) (lf 1777861)) (node (lf 16712130775) (lf 7231952416195958210572) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777027746147745798) (lf 102263507484730) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11363716797751741530148) (lf 1144009971320176686) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1859683) (lf 9372026979807314968678) (lf 1859683) (lf 1859683)) (node (lf 141304291852528) (lf 5903651739295679725588) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1548437) (lf 131948912164869) (lf 1548437) (lf 1548437)) (node (lf 9224218816401005428890) (lf 1035926878664048692) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 132506789404841) (lf 1022424877887946778) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440943) (lf 8560009908611962896406) (lf 3440943) (lf 3440943)))) (node (node (node (lf 204817) (lf 3424627) (lf 1044957170078908448) (lf 204817)) (node (lf 15503515811) (lf 1144046255204073479) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 125351037239372) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 1044959921408114758) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 837765197128482862) (lf 1153030368606601272) (lf 3288473615)) (node (lf 97318524510375) (lf 1035914782559698974) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311441748119) (lf 1035945570361720918) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956299993) (lf 5682272792713718054926) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5972893717) (lf 1080966172666970119) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 837768492777685044) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705812644005) (lf 1022435872064864268) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227913) (lf 7010501419716539875348) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615255) (lf 1026938371710943318) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216607263) (lf 102262903504954) (lf 69823216607263) (lf 69823216607263)) (node (lf 893003) (lf 1022435873407041568) (lf 893003) (lf 893003)) (node (lf 3522875) (lf 855787293360242710) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3178833) (lf 1153030366593335322) (lf 548871)) (node (lf 8191075032088930599054) (lf 131950455947354) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175925618933792) (lf 1116994970223067194) (lf 175925618933792) (lf 175925618933792)) (node (lf 2056363) (lf 1022424878693253158) (lf 2056363) (lf 2056363))) (node (node (lf 1646745) (lf 3383707) (lf 846773498109362214) (lf 1646745)) (node (lf 15637749925) (lf 810734799580200990) (lf 15637749925) (lf 15637749925)) (node (lf 7584096335) (lf 117654187327566) (lf 7584096335) (lf 7584096335)) (node (lf 2056419) (lf 7305577262904345001996) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1116988374160179246) (lf 140752388079678) (lf 1812127763)) (node (lf 7583703081) (lf 837765194645454894) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769417) (lf 131949717749850) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056315) (lf 1153011674090078222) (lf 2056315) (lf 2056315))) (node (node (lf 10404224882845061103626) (lf 9060483148) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1107989974287171734) (lf 1116991671688085556) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076870068535266394278) (lf 1022408384810631188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 882808890990297108) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3440987) (lf 7231916398394055458848) (lf 1204363)) (node (lf 2617548835) (lf 139646433230853) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512800755716) (lf 9150666026733141884986) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7584210991) (lf 124807187726392) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 783713205506916382) (lf 7231952435987167510576) (lf 13624369291)) (node (lf 11745452171) (lf 86867861667870) (lf 11745452171) (lf 11745452171)) (node (lf 6107586579) (lf 8322285646) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 8560009903114404757516) (lf 2007269) (lf 2007269))) (node (node (lf 10182836929063844724740) (lf 98965106982964) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482931) (lf 963865983809404974) (lf 1482931) (lf 1482931)) (node (lf 1558312547387064346) (lf 1144046255204073568) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1720444884832075838) (lf 1153040261392826382) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1269909) (lf 117656670355534) (lf 1269909) (lf 1269909)) (node (lf 1116994424494424216) (lf 1035926877187604532) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 62129454227497) (lf 1022424877619511318) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244321) (lf 7010456384819777716246) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3211625) (lf 140750106132512) (lf 1105927)) (node (lf 15369412773) (lf 1080990363466727526) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575395639430) (lf 1035945568885194828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141303419363561) (lf 1022435875420307518) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81605370723245044590043142) (lf 86870479028254) (lf 1153029268558086192) (lf 81605370723245044590043142)) (node (lf 1062952877562298508) (lf 8412679154799943008286) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14564237461) (lf 1080981565830021206) (lf 14564237461) (lf 14564237461)) (node (lf 2089207) (lf 140750105968652) (lf 2089207) (lf 2089207))) (node (node (lf 14429659287) (lf 102263641718842) (lf 14429659287) (lf 14429659287)) (node (lf 101716973740197) (lf 1144009971320225838) (lf 101716973740197) (lf 101716973740197)) (node (lf 1892579) (lf 9372063014101892137072) (lf 1892579) (lf 1892579)) (node (lf 141304291852528) (lf 8559982885914686996500) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 18144022454295) (lf 136347495546885) (lf 18144022454295) (lf 18144022454295)) (node (lf 1548475) (lf 9372026952319524274228) (lf 1548475) (lf 1548475)) (node (lf 136904835899593) (lf 1044959918455324698) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309873) (lf 8560027923010472411158) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3375481) (lf 1153012775078117412) (lf 598041)) (node (lf 2751782949) (lf 1144050653720461432) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 139646433230924) (lf 15638012101) (lf 15638012101)) (node (lf 974947) (lf 1044959922616074328) (lf 974947) (lf 974947))) (node (node (lf 139277) (lf 95666437734446) (lf 891817192441036862) (lf 139277)) (node (lf 131403519221927) (lf 1144001175227203614) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441649815) (lf 1117010363654537302) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 999881590177972238) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10268893333) (lf 1116994970222804999) (lf 10268893333) (lf 10268893333)) (node (lf 12819308695) (lf 8855274923874838855732) (lf 12819308695) (lf 12819308695)) (node (lf 8707908163813707907236) (lf 140754333827084) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178765) (lf 6789149498030877360148) (lf 3178765) (lf 3178765))) (node (node (lf 105014166282391) (lf 1035945571099918422) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911243935) (lf 102261024473146) (lf 105015911243935) (lf 105015911243935)) (node (lf 909355) (lf 140754333990944) (lf 909355) (lf 909355)) (node (lf 3440961) (lf 1153030366324899862) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 846766900636844064) (lf 286739)) (node (lf 1318945) (lf 139646433181703) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 1035930175722487866) (lf 5570617411) (lf 5570617411)) (node (lf 8389533805) (lf 1044959919260631078) (lf 8389533805) (lf 8389533805))) (node (node (lf 1006739467) (lf 3506559) (lf 8560118003799113007142) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 8412526032412612132894) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7584096333) (lf 1117010363385823310) (lf 7584096333) (lf 7584096333)) (node (lf 1859763) (lf 6051207673089068548108) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 1144009971924451374) (lf 140752388128836) (lf 10403094675)) (node (lf 11879702673) (lf 95662746730542) (lf 11879702673) (lf 11879702673)) (node (lf 12691900403601495359512) (lf 139646433460314) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007675) (lf 1153018271159943182) (lf 1007675) (lf 1007675))) (node (node (lf 12550660251) (lf 131950321729612) (lf 12550660251) (lf 12550660251)) (node (lf 3825639449) (lf 963869282746941492) (lf 3825639449) (lf 3825639449)) (node (lf 1908841) (lf 1022424877485293588) (lf 1908841) (lf 1908841)) (node (lf 3227927) (lf 7231979442191768993812) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1153018272367902752) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1035953267547095140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 117653516173388) (lf 1630279) (lf 1630279)) (node (lf 8523735119) (lf 124809469427768) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797105876965343236) (lf 810734803405406238) (lf 855787295105073200) (lf 9887797105876965343236)) (node (lf 12685025451) (lf 1144001175227039774) (lf 12685025451) (lf 12685025451)) (node (lf 14430134467) (lf 125352647884878) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 1153011673955860492) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147925139) (lf 1035926879402246196) (lf 12147925139) (lf 12147925139)) (node (lf 1532083) (lf 963865986091106350) (lf 1532083) (lf 1532083)) (node (lf 140202699579551) (lf 9150621013826612281444) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887647) (lf 5903633724897170210836) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805747853) (lf 6040436743) (lf 10805747853) (lf 10805747853)) (node (lf 11585104751532957909018) (lf 1144013269855109172) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66528037642281) (lf 1044959918186889238) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 6125039690877872898070) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3391851) (lf 1153025968949411872) (lf 581639)) (node (lf 10846892702916925472774) (lf 1144040758115811430) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286983) (lf 1144031961552699468) (lf 5973286983) (lf 5973286983)) (node (lf 132507057856689) (lf 1022425980218163268) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6420178585566483398790) (lf 1080950781048127518) (lf 1153049059767681072) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 86867861782558) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443285653) (lf 1026938369496318038) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 1153030365653811212) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 102261024309253) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 9150666020136072118318) (lf 101716973625493) (lf 101716973625493)) (node (lf 57731139018789) (lf 1022398488668962828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260675) (lf 846764700808249364) (lf 3260675) (lf 3260675))) (node (node (lf 34636831121431) (lf 8926494798) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228341791) (lf 102259816497210) (lf 4228341791) (lf 4228341791)) (node (lf 9150666052579048063176) (lf 1022408385615937568) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178809) (lf 6789194535126662774806) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1187975) (lf 3473785) (lf 1153018272636338212) (lf 1187975)) (node (lf 3288670245) (lf 6641611579735509680158) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 125352647884876) (lf 6107537483) (lf 6107537483)) (node (lf 811059) (lf 17181728990) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 963865983540641799) (lf 140750240579646) (lf 9731956877)) (node (lf 105015105872015) (lf 9372026940224896368670) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609976533143) (lf 131948912312410) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641238745) (lf 999883789201260558) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805780629) (lf 1144016568860000314) (lf 10805780629) (lf 10805780629)) (node (lf 16577405079) (lf 963869282075770932) (lf 16577405079) (lf 16577405079)) (node (lf 57731273252903) (lf 1022408384407977998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293453) (lf 7010555462912068419604) (lf 3293453) (lf 3293453))) (node (node (lf 122608365609119) (lf 117656670666838) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 102262903521338) (lf 17114325151) (lf 17114325151)) (node (lf 109412288176133264657432618) (lf 124807187562532) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3195205) (lf 846764701210902554) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1153011675298037792) (lf 1138821)) (node (lf 6509830175) (lf 131950321729632) (lf 6509830175) (lf 6509830175)) (node (lf 13624729795) (lf 1144016568389992506) (lf 13624729795) (lf 13624729795)) (node (lf 8389501005) (lf 124807187660848) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 9060335621) (lf 7305766428382346068006) (lf 9597722763)) (node (lf 3959775267) (lf 837756397344473118) (lf 3959775267) (lf 3959775267)) (node (lf 7584096273) (lf 126450683035726) (lf 7584096273) (lf 7584096273)) (node (lf 8121131109) (lf 7969669056758351577100) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 98961147199495) (lf 1153049061244076102) (lf 12013723795)) (node (lf 16174686377) (lf 95665833738286) (lf 16174686377) (lf 16174686377)) (node (lf 16711885015) (lf 125352647884896) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065756268) (lf 8560117990604973473806) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102815008776331) (lf 8322121733) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 98962489688116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731273498665) (lf 1044959918052671508) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195163) (lf 1153030366190682132) (lf 3195163) (lf 3195163)))) (node (node (node (lf 106501) (lf 3514795) (lf 999900283083882528) (lf 106501)) (node (lf 10773132748219717271556) (lf 1117018059967332359) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217785703672605851654) (lf 126450682937420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114734831) (lf 138001461510206) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187981) (lf 86870478913566) (lf 122058408591408) (lf 1187981)) (node (lf 15906250917) (lf 1026907583170592798) (lf 15906250917) (lf 15906250917)) (node (lf 14564352149) (lf 1117024657037197390) (lf 14564352149) (lf 14564352149)) (node (lf 8523800663) (lf 7231916387398939181068) (lf 8523800663) (lf 8523800663))) (node (node (lf 1482901) (lf 98965107212340) (lf 1482901) (lf 1482901)) (node (lf 1482805) (lf 1035923578652672046) (lf 1482805) (lf 1482805)) (node (lf 17047478430) (lf 9372026978707803340900) (lf 17047478430) (lf 17047478430)) (node (lf 9445881521099733975230) (lf 846759203250028564) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319053) (lf 125353251864654) (lf 1319053) (lf 1319053)) (node (lf 105016045559963) (lf 1026919679409291316) (lf 105016045559963) (lf 105016045559963)) (node (lf 132506789404901) (lf 1022407285701640218) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211559) (lf 7010483406417541988374) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3457393) (lf 999907979665391648) (lf 1630343)) (node (lf 127005338443943) (lf 131950321827952) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028805) (lf 131948912263244) (lf 7047028805) (lf 7047028805)) (node (lf 1085498367919587504) (lf 140752723673156) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 783713206178758790) (lf 1144001175697211422) (lf 999903583229427768) (lf 783713206178758790)) (node (lf 91276186993368266130636814) (lf 1116979577060278302) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12618104419557713788998) (lf 117656066457686) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466033208) (lf 5682263785514463297550) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410071) (lf 1026922978548154426) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 1144009971320455214) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 107598678076773038304280612) (lf 1022408384273760268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 1153009475469443092) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870927) (lf 139647037456462) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341855) (lf 1026922976333365306) (lf 8523341855) (lf 8523341855)) (node (lf 9150666052579047833768) (lf 138001327063072) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391803) (lf 1153018271696814102) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187973) (lf 3375485) (lf 140750106165284) (lf 1187973)) (node (lf 7046832169) (lf 7895990176750040891422) (lf 7046832169) (lf 7046832169)) (node (lf 5167947789) (lf 1144040757645852748) (lf 5167947789) (lf 5167947789)) (node (lf 2056437) (lf 5903597691702104670220) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 95666572099630) (lf 122060287737944) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 810743595673223214) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 1080989262411497562) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 6789122473134578204686) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563942553) (lf 5235113991) (lf 14563942553) (lf 14563942553)) (node (lf 12819161239) (lf 1080962874132234292) (lf 12819161239) (lf 12819161239)) (node (lf 131407277777095) (lf 1022435872199081998) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244303) (lf 1153018271562596372) (lf 3244303) (lf 3244303))) (node (node (lf 105014032031887) (lf 6443188229) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228325409) (lf 8486466146488078221370) (lf 4228325409) (lf 4228325409)) (node (lf 1941707) (lf 1022435873675477028) (lf 1941707) (lf 1941707)) (node (lf 3162439) (lf 6493992588950267789338) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 855787293628678170) (lf 90119)) (node (lf 122608365592727) (lf 125353386082394) (lf 122608365592727) (lf 122608365592727)) (node (lf 175926021652512) (lf 1026922976333479994) (lf 175926021652512) (lf 175926021652512)) (node (lf 1958059) (lf 1022418281623388198) (lf 1958059) (lf 1958059))) (node (node (lf 1384593) (lf 3506557) (lf 1153030367264423972) (lf 1384593)) (node (lf 15637749927) (lf 9150368773764572102686) (lf 15637749927) (lf 15637749927)) (node (lf 6510207053) (lf 1144050653250650188) (lf 6510207053) (lf 6510207053)) (node (lf 2023651) (lf 6051198665889813790732) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1080959577141149742) (lf 1153029269497610302) (lf 1812111379)) (node (lf 3288719401) (lf 810743598760230958) (lf 3288719401) (lf 3288719401)) (node (lf 53332287348809) (lf 126452159529050) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812229816) (lf 6789140487533087719438) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738740763) (lf 8926216268) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974287270054) (lf 98962086936628) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 131407143297191) (lf 1022401787740766228) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 8560117993903508357140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3342681) (lf 1153012774809681952) (lf 1204359)) (node (lf 10805829777) (lf 8926494816) (lf 10805829777) (lf 10805829777)) (node (lf 11953832472922519257092) (lf 9150620990736868098106) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584211047) (lf 1044959919931719728) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 8926494727) (lf 140752387883046) (lf 11476787339)) (node (lf 1400971) (lf 86866653708318) (lf 1400971) (lf 1400971)) (node (lf 6107619411) (lf 126450683084878) (lf 6107619411) (lf 6107619411)) (node (lf 16712114405) (lf 6789122472035066576908) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 98965106933812) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 1116988373153202222) (lf 3557187619) (lf 3557187619)) (node (lf 16711884953) (lf 1144040757645852768) (lf 16711884953) (lf 16711884953)) (node (lf 1720444884832141422) (lf 1153029266276384782) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1319067) (lf 139646903238732) (lf 1319067) (lf 1319067)) (node (lf 16711622809) (lf 98964368736308) (lf 16711622809) (lf 16711622809)) (node (lf 66527500754985) (lf 1022407285433204758) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522847) (lf 6051225692985136201750) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1220741) (lf 3408231) (lf 972880884343177248) (lf 1220741)) (node (lf 125906229436579) (lf 1144039658134208519) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 117653784674380) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974385) (lf 17181728956) (lf 1974385) (lf 1974385))) (node (node (lf 81604190059559036492267526) (lf 86867458637829) (lf 1153025970023153712) (lf 81604190059559036492267526)) (node (lf 1062952877965000868) (lf 1144001175227056158) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 2007257) (lf 117654187360342) (lf 2007257) (lf 2007257)) (node (lf 2040055) (lf 8560117989505461846028) (lf 2040055) (lf 2040055))) (node (node (lf 10256777031044749778950) (lf 102259682131975) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11363716797751741530132) (lf 1080959575597514798) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 827491) (lf 9372063008604333998182) (lf 827491) (lf 827491)) (node (lf 141304291852528) (lf 6493947549655459119124) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1548429) (lf 131950321729614) (lf 1548429) (lf 1548429)) (node (lf 9224227823600260169882) (lf 9371981916323250487348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904835915977) (lf 1022425977399590938) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 1153009475603660822) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335889) (lf 3506547) (lf 140752387833888) (lf 335889)) (node (lf 15503581351) (lf 1144046255808168048) (lf 15503581351) (lf 15503581351)) (node (lf 14564270279) (lf 131948912312396) (lf 14564270279) (lf 14564270279)) (node (lf 958563) (lf 140752723689542) (lf 958563) (lf 958563))) (node (node (lf 139279) (lf 837765197262700590) (lf 8560262128882793775160) (lf 139279)) (node (lf 97318524510351) (lf 1080950779504492574) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110881991) (lf 9150666042126304673878) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956299961) (lf 5903633721598635327502) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3825475609) (lf 1080966174210916410) (lf 3825475609) (lf 3825475609)) (node (lf 12819308723) (lf 837768493180338228) (lf 12819308723) (lf 12819308723)) (node (lf 128108474179749) (lf 124809469067276) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260681) (lf 7231862348601457147924) (lf 3260681) (lf 3260681))) (node (node (lf 105014166282395) (lf 1026938369496236039) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 1144016568389828666) (lf 12819325103) (lf 12819325103)) (node (lf 892971) (lf 124809469231136) (lf 892971) (lf 892971)) (node (lf 3350935) (lf 140750106050582) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 140752387784730) (lf 155659)) (node (lf 8191210140627843104910) (lf 136348502523994) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1597507) (lf 102262903619642) (lf 1597507) (lf 1597507)) (node (lf 1663147) (lf 1022425978204897318) (lf 1663147) (lf 1663147))) (node (node (lf 1646761) (lf 3408255) (lf 8560081975002093977638) (lf 1646761)) (node (lf 12416589993) (lf 7896017198347805163550) (lf 12416589993) (lf 12416589993)) (node (lf 6510206993) (lf 1026938369496236110) (lf 6510206993) (lf 6510206993)) (node (lf 2056403) (lf 8559955859918876213260) (lf 2056403) (lf 2056403))) (node (node (lf 3422740499) (lf 95666438111278) (lf 1153049060707205182) (lf 3422740499)) (node (lf 7583703057) (lf 9150422825756193669166) (lf 7583703057) (lf 7583703057)) (node (lf 66526963769369) (lf 1144046255204073562) (lf 66526963769369) (lf 66526963769369)) (node (lf 1024123) (lf 846767998940528654) (lf 1024123) (lf 1024123))) (node (node (lf 10404368998033136959498) (lf 125353251864652) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107989973884518550) (lf 98964368638004) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8781695141208057757862) (lf 1022418280415428628) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326229) (lf 122058408362004) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3473755) (lf 7969786161343779700768) (lf 1335435)) (node (lf 11208532131) (lf 139646903238752) (lf 11208532131) (lf 11208532131)) (node (lf 13490495683) (lf 9372026955618059157562) (lf 13490495683) (lf 13490495683)) (node (lf 8523735143) (lf 1022424879901212728) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 783713199668314119) (lf 999900284157624368) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 1080950779504328734) (lf 12550758563) (lf 12550758563)) (node (lf 1761491) (lf 139646433230926) (lf 1761491) (lf 1761491)) (node (lf 16443547829) (lf 1153009474932572172) (lf 16443547829) (lf 16443547829))) (node (node (lf 1243022085866012676) (lf 1026919680013271092) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12550840499) (lf 963865984212058158) (lf 12550840499) (lf 12550840499)) (node (lf 1558312547386998810) (lf 136347764326496) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 14093884496544902529086) (lf 140752387686414) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684845197) (lf 117656804573262) (lf 12684845197) (lf 12684845197)) (node (lf 1531963) (lf 1080962874132398132) (lf 1531963) (lf 1531963)) (node (lf 66527500738633) (lf 1022425977131155478) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277089) (lf 7231817313704694988822) (lf 3277089) (lf 3277089)))) (node (node (node (lf 122887) (lf 3228009) (lf 7231979448788838760480) (lf 122887)) (node (lf 8412526037914533249156) (lf 1117019160485757030) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 1080981565829988428) (lf 1646665) (lf 1646665)) (node (lf 132507192074417) (lf 1044959920871243838) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87420906365067) (lf 86870479077406) (lf 1153030368069730352) (lf 87420906365067)) (node (lf 1062952877964951692) (lf 8486466131094915432478) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 16443449493) (lf 1117010363385856086) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 7231979437793722482700) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671546515) (lf 963872580610506759) (lf 10671546515) (lf 10671546515)) (node (lf 101716973740181) (lf 1026916380874407982) (lf 101716973740181) (lf 101716973740181)) (node (lf 1859779) (lf 1144046255204171888) (lf 1859779) (lf 1859779)) (node (lf 17249009904) (lf 1153006176934510612) (lf 17249009904) (lf 17249009904))) (node (node (lf 18144022454287) (lf 136347495546887) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548469) (lf 1116991671956865076) (lf 1548469) (lf 1548469)) (node (lf 136904835899561) (lf 140752723329050) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375413) (lf 6789149499130388987926) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598057) (lf 3408249) (lf 6789194542823244169252) (lf 598057)) (node (lf 3288670247) (lf 1144050653250650119) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 1035953265466703948) (lf 15638143177) (lf 15638143177)) (node (lf 974931) (lf 140752723837016) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 95662746484743) (lf 972881985733853246) (lf 3288604689)) (node (lf 105015240155279) (lf 9371972897029367824414) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415255) (lf 1144031961553010774) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283625) (lf 1153003977508569102) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805780631) (lf 1116994971229945914) (lf 10805780631) (lf 10805780631)) (node (lf 16577454265) (lf 9150422829054728552500) (lf 16577454265) (lf 16577454265)) (node (lf 9003056068993060733092) (lf 1022405085873045518) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195149) (lf 1153012774004375572) (lf 3195149) (lf 3195149))) (node (node (lf 122606352326807) (lf 1080981567239487574) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551866527) (lf 1035930175722340410) (lf 140200551866527) (lf 140200551866527)) (node (lf 811083) (lf 1022408385884373028) (lf 811083) (lf 811083)) (node (lf 3473729) (lf 1153040261929697302) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 7010501426313609642016) (lf 548883)) (node (lf 2214846489) (lf 139647037456474) (lf 2214846489) (lf 2214846489)) (node (lf 13356277955) (lf 1080966172667281466) (lf 13356277955) (lf 13356277955)) (node (lf 7584194637) (lf 140752723427366) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812045835) (lf 3539327) (lf 1153022670817132582) (lf 1812045835)) (node (lf 1400875) (lf 9150395795362336374814) (lf 1400875) (lf 1400875)) (node (lf 6510190609) (lf 117656066375758) (lf 6510190609) (lf 6510190609)) (node (lf 1728691) (lf 6493929530858903093260) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 837768495663366196) (lf 1153049061109858372) (lf 12013707411)) (node (lf 16174686383) (lf 963865983540887598) (lf 16174686383) (lf 16174686383)) (node (lf 103972048137830297584074776) (lf 1035953265466703968) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089211) (lf 7010591488410552565774) (lf 2089211) (lf 2089211))) (node (node (lf 12550627475) (lf 131950455947340) (lf 12550627475) (lf 12550627475)) (node (lf 8120639541) (lf 8412679166894570913844) (lf 8120639541) (lf 8120639541)) (node (lf 62129454243941) (lf 1022425976996937748) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277079) (lf 1153025968144105492) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3375457) (lf 846777895753285664) (lf 1597603)) (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 6040436812) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523735087) (lf 1044959920468590648) (lf 8523735087) (lf 8523735087))) (node (node (lf 1207006482650996740) (lf 837756401035460638) (lf 882808892869345328) (lf 1207006482650996740)) (node (lf 11879669901) (lf 963857187447881758) (lf 11879669901) (lf 11879669901)) (node (lf 14430134419) (lf 1080990361923141710) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 7305658327697637818380) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220755) (lf 1116991672560844852) (lf 1220755) (lf 1220755)) (node (lf 1466531) (lf 9371909855430677545006) (lf 1466531) (lf 1466531)) (node (lf 17047478486) (lf 1035953266943115364) (lf 17047478486) (lf 17047478486)) (node (lf 141304358756543) (lf 6051207677487115059220) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12684894357) (lf 9060433998) (lf 12684894357) (lf 12684894357)) (node (lf 11585104751532957843482) (lf 8486529193584326639668) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 108807751456828358694338600) (lf 140752723296278) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 6493974572352735019030) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3457387) (lf 8560172043696106668064) (lf 1171591)) (node (lf 10847144904496058220550) (lf 1144040758250029158) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028807) (lf 6443188300) (lf 7047028807) (lf 7047028807)) (node (lf 141303419314353) (lf 1022435875822960708) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 711647915559436422) (lf 1116979578067157022) (lf 855787295641944120) (lf 711647915559436422)) (node (lf 34637904994319) (lf 1026907583170691102) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098997070428668052) (lf 1035945568885276758) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 66527500640313) (lf 140752387670028) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 102263507648570) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 9372026949020989390894) (lf 134702591025317) (lf 134702591025317)) (node (lf 59930162274341) (lf 1022401787203895308) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293443) (lf 7231844334202947633172) (lf 3293443) (lf 3293443))) (node (node (lf 34636831121423) (lf 8322138119) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341883) (lf 963872580610654266) (lf 8523341883) (lf 8523341883)) (node (lf 9150666052579048063144) (lf 1022413883174158368) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277113) (lf 846773497035620374) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253511) (lf 3506553) (lf 8560118002699601379364) (lf 1253511)) (node (lf 3825541157) (lf 6862972508620426952734) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 1144039658134208588) (lf 6107553867) (lf 6107553867)) (node (lf 679987) (lf 17181925598) (lf 679987) (lf 679987))) (node (node (lf 10805715087) (lf 963865986829303854) (lf 1044942878306795588) (lf 10805715087)) (node (lf 131403384938639) (lf 9372062969021915398174) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 136347495694426) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 1153006176531857422) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416393365) (lf 1144016568994218042) (lf 12416393365) (lf 12416393365)) (node (lf 12819259559) (lf 98962086920244) (lf 12819259559) (lf 12819259559)) (node (lf 108203214782563847118798918) (lf 1022413881966198798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326221) (lf 7231916391796985692180) (lf 3326221) (lf 3326221))) (node (node (lf 87421577519247) (lf 117656804884566) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551768223) (lf 1144016568389845050) (lf 140200551768223) (lf 140200551768223)) (node (lf 1958125) (lf 1022421580024102948) (lf 1958125) (lf 1958125)) (node (lf 3227973) (lf 7010483408616565243930) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 6789149504627947126816) (lf 1204357)) (node (lf 6509830169) (lf 131950455947360) (lf 6509830169) (lf 6509830169)) (node (lf 14161600707) (lf 8486529196882861523002) (lf 14161600707) (lf 14161600707)) (node (lf 16175177957) (lf 138001327194160) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403029131) (lf 117656670355463) (lf 1153025969352065062) (lf 10403029131)) (node (lf 3959775243) (lf 7896044219945569435678) (lf 3959775243) (lf 3959775243)) (node (lf 12396716463577138528272) (lf 131948912263246) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8121131061) (lf 8559964867118130970636) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 98965106835508) (lf 140752388292696) (lf 14161207443)) (node (lf 16174686353) (lf 1144009971320061998) (lf 16174686353) (lf 16174686353)) (node (lf 14564384921) (lf 1144039658134208608) (lf 14564384921) (lf 14564384921)) (node (lf 208915598884980) (lf 1153022669206519822) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 837756402512576650) (lf 8926494796) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622761) (lf 1026919677798596660) (lf 12416622761) (lf 12416622761)) (node (lf 66528037642343) (lf 140752723279892) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244315) (lf 1153040261795479572) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3375461) (lf 8560118000500578123808) (lf 172037)) (node (lf 10773348921001831055364) (lf 1117018060974129252) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821732469624815622) (lf 131948912164940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194287) (lf 124807724630084) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 86866653331461) (lf 1044938479454978096) (lf 1171471)) (node (lf 12685025421) (lf 1035914782559551518) (lf 12685025421) (lf 12685025421)) (node (lf 1728709) (lf 131949717749838) (lf 1728709) (lf 1728709)) (node (lf 7986798679) (lf 7969786150348663422988) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1144013270325116980) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 1080959575597465646) (lf 31339638579237) (lf 31339638579237)) (node (lf 139652943757470) (lf 9372063007504822370404) (lf 139652943757470) (lf 139652943757470)) (node (lf 9445881521099197104318) (lf 7231799298206673846292) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1548449) (lf 125353386082382) (lf 1548449) (lf 1548449)) (node (lf 9224227824150620029098) (lf 9371972909123995729972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904835916005) (lf 1022408385213284378) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227943) (lf 7231844335302459260950) (lf 3227943) (lf 3227943)))) (node (node (node (lf 204807) (lf 3482023) (lf 1153030366995988512) (lf 204807)) (node (lf 15503532199) (lf 131950456045680) (lf 15503532199) (lf 15503532199)) (node (lf 729161) (lf 136347495645260) (lf 729161) (lf 729161)) (node (lf 1153054011731837104) (lf 140754334285892) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187857) (lf 1144001175831429150) (lf 1153025970560024632) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 86869740830750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104419557713788950) (lf 1144031961552781398) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543862660726840) (lf 5903624714399380570126) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5972893719) (lf 1035930177802911802) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 837768491838160948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 107598678076771388835266596) (lf 1022418279878557708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 6493992585651732906004) (lf 3383707) (lf 3383707))) (node (node (lf 34636696838159) (lf 117656670388310) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576082975) (lf 1035930175722324026) (lf 34638576082975) (lf 34638576082975)) (node (lf 9150666052578913616040) (lf 1022424878290599968) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440955) (lf 7231952421693516349462) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253509) (lf 3391869) (lf 7231979450987862016036) (lf 1253509)) (node (lf 7046897705) (lf 783713202621235230) (lf 7046897705) (lf 7046897705)) (node (lf 12249124496039062568972) (lf 1117024657037197388) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 6051171644292049518604) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 1026916381478387758) (lf 140751985410136) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 7896017207143898185774) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 1117018059967332442) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956054201) (lf 846764700405596174) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14564139161) (lf 9060335692) (lf 14564139161) (lf 14564139161)) (node (lf 16577454247) (lf 1116991671688069172) (lf 16577454247) (lf 16577454247)) (node (lf 131407277777063) (lf 124809469083662) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260687) (lf 846777894947979284) (lf 3260687) (lf 3260687))) (node (node (lf 122606218076303) (lf 8926265434) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228259873) (lf 8855401027962940342330) (lf 4228259873) (lf 4228259873)) (node (lf 1941675) (lf 1044959919126413348) (lf 1941675) (lf 1941675)) (node (lf 3211591) (lf 846773497304055834) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 140750106083354) (lf 155655)) (node (lf 122608365592719) (lf 126452897726554) (lf 122608365592719) (lf 122608365592719)) (node (lf 175926021586976) (lf 1035930175722438714) (lf 175926021586976) (lf 175926021586976)) (node (lf 1859787) (lf 124807187578918) (lf 1859787) (lf 1859787))) (node (node (lf 1646737) (lf 3539325) (lf 1153049058962374692) (lf 1646737)) (node (lf 11879653541) (lf 9371729702649489375262) (lf 11879653541) (lf 11879653541)) (node (lf 7583948877) (lf 139646433460300) (lf 7583948877) (lf 7583948877)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 1116988374025961518) (lf 1153030369009254462) (lf 3422724115)) (node (lf 3288719377) (lf 837765193303277614) (lf 3288719377) (lf 3288719377)) (node (lf 66526963769431) (lf 1144040757645852762) (lf 66526963769431) (lf 66526963769431)) (node (lf 9187586568371679461560) (lf 7231862345302922264590) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 50031738707987) (lf 9060433996) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989974287270038) (lf 98962489589812) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135805189808295) (lf 1022405086275698708) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227925) (lf 1153022669609173012) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3359067) (lf 6789194540624220913696) (lf 1335431)) (node (lf 88521290481808) (lf 8322285575) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681079912863791333380) (lf 1035930177198932026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523751535) (lf 140752723509296) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 139647037456389) (lf 1153049059096592422) (lf 13624270987)) (node (lf 11745452195) (lf 963857187447865374) (lf 11745452195) (lf 11745452195)) (node (lf 5839151171) (lf 131948912312398) (lf 5839151171) (lf 5839151171)) (node (lf 2040053) (lf 846764700271378444) (lf 2040053) (lf 2040053))) (node (node (lf 10182836929063844724740) (lf 98964972765236) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187603) (lf 95665833754670) (lf 3557187603) (lf 3557187603)) (node (lf 1117012018962432152) (lf 1117024657037197408) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902529086) (lf 1153030365788028942) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403094669) (lf 139646433067015) (lf 10403094669) (lf 10403094669)) (node (lf 136901614280873) (lf 1144013269855060020) (lf 136901614280873) (lf 136901614280873)) (node (lf 66528037642341) (lf 1022408384944848918) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178785) (lf 6493947550754970746902) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1351813) (lf 3424615) (lf 122058408460320) (lf 1351813)) (node (lf 12148088997) (lf 1144039658738401380) (lf 12148088997) (lf 12148088997)) (node (lf 8486466154191170060422) (lf 117654187327564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161841) (lf 17181925564) (lf 7584161841) (lf 7584161841))) (node (node (lf 81605370651179753903570950) (lf 86870344810526) (lf 7305793455477668479024) (lf 81605370651179753903570950)) (node (lf 1062946280492531852) (lf 963857187716382750) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1777813) (lf 1026938369496268886) (lf 1777813) (lf 1777813)) (node (lf 17114783975) (lf 1153022669072302092) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 102263641702458) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363716797751741415444) (lf 1116988373153349678) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 843875) (lf 1144040757646032998) (lf 843875) (lf 843875)) (node (lf 17249059064) (lf 846761402273316884) (lf 17249059064) (lf 17249059064))) (node (node (lf 846764701211852940) (lf 131948912164871) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685107381) (lf 9150666023434607001652) (lf 12685107381) (lf 12685107381)) (node (lf 136904835915945) (lf 1022435873004388378) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244337) (lf 6789140491931134230550) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3539315) (lf 1153049058693939232) (lf 598033)) (node (lf 8486285992611741450374) (lf 136348368339064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 136347495694412) (lf 15638012103) (lf 15638012103)) (node (lf 958547) (lf 140754334302278) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 95666437718062) (lf 140752388030520) (lf 2214731789)) (node (lf 105015240155303) (lf 1116979577060327454) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110881943) (lf 1080981566635507798) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775456473) (lf 6124994650483552600078) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972959257) (lf 1116994970222804997) (lf 5972959257) (lf 5972959257)) (node (lf 12416606359) (lf 8412553066105004310580) (lf 12416606359) (lf 12416606359)) (node (lf 9003074085041039229124) (lf 1044959917515800588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293449) (lf 8560027921910960783380) (lf 3293449) (lf 3293449))) (node (node (lf 122606352326811) (lf 1026938371845161046) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325087) (lf 963872580610670650) (lf 12819325087) (lf 12819325087)) (node (lf 909411) (lf 1044959918857977888) (lf 909411) (lf 909411)) (node (lf 3375425) (lf 1153025968278323222) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 1153049058291286042) (lf 286731)) (node (lf 8191210140627843072142) (lf 139646433181701) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4765294659) (lf 1144016568389943354) (lf 4765294659) (lf 4765294659)) (node (lf 9224444023323630321834) (lf 1022435873809694758) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7379454317793767374980) (lf 3441023) (lf 1153018272770555942) (lf 7379454317793767374980)) (node (lf 15637815465) (lf 810734800385507358) (lf 15637815465) (lf 15637815465)) (node (lf 7583948817) (lf 1035945568885194830) (lf 7583948817) (lf 7583948817)) (node (lf 2056371) (lf 1153002877862707212) (lf 2056371) (lf 2056371))) (node (node (lf 5570256915) (lf 95666572329006) (lf 999907982081310788) (lf 5570256915)) (node (lf 11216124826914795094032) (lf 837765196524503086) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691792317210438467608) (lf 136347764326490) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1040507) (lf 1153012773601722382) (lf 1040507) (lf 1040507))) (node (node (lf 10671579283) (lf 126452763508812) (lf 10671579283) (lf 10671579283)) (node (lf 1515577) (lf 1144013269854961716) (lf 1515577) (lf 1515577)) (node (lf 9076843046387410583718) (lf 124807187431444) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162391) (lf 1044938477575929876) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3490139) (lf 999895885037305888) (lf 1597579)) (node (lf 11476967587) (lf 139646433230855) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 1116994970491748410) (lf 15369543875) (lf 15369543875)) (node (lf 7449927759) (lf 1022425979412856888) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 783713205641134110) (lf 8560118009296671146032) (lf 1155085)) (node (lf 12550758539) (lf 1116979577060163614) (lf 12550758539) (lf 12550758539)) (node (lf 1728707) (lf 1035953265466703950) (lf 1728707) (lf 1728707)) (node (lf 2007221) (lf 6789140486433576091660) (lf 2007221) (lf 2007221))) (node (node (lf 1243022086067363844) (lf 1026919677798285319) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12148170915) (lf 8412679163596036030510) (lf 12148170915) (lf 12148170915)) (node (lf 12765696388194831515674) (lf 1144050653250650208) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358953183) (lf 1153049057485979662) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1269901) (lf 6040436741) (lf 1269901) (lf 1269901)) (node (lf 34638576050203) (lf 1116991671688233012) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500738601) (lf 1022435872735952918) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178789) (lf 999883789738131478) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3309929) (lf 999903581618815008) (lf 188423)) (node (lf 1368103) (lf 126452763689062) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1117010363385823308) (lf 4899528773) (lf 4899528773)) (node (lf 141303419363505) (lf 140752723623998) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 96217938927759) (lf 1026907585385365534) (lf 1153040263674527792) (lf 96217938927759)) (node (lf 1433647) (lf 8855401012569777553438) (lf 1433647) (lf 1433647)) (node (lf 1613973) (lf 117656066408534) (lf 1613973) (lf 1613973)) (node (lf 2023655) (lf 1153025967607234572) (lf 2023655) (lf 2023655))) (node (node (lf 14429642899) (lf 963872583899070522) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 9371972905825460846638) (lf 103916265447589) (lf 103916265447589)) (node (lf 1859747) (lf 1144050653250683000) (lf 1859747) (lf 1859747)) (node (lf 3162371) (lf 6493974571253223391252) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121435) (lf 136348502523982) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564735) (lf 9372062981116543303732) (lf 1564735) (lf 1564735)) (node (lf 136905372803273) (lf 140754333941786) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 7231871356900223533078) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 846773497975144484) (lf 79791760605869320014184452)) (node (lf 3825541159) (lf 139646903238780) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 1080989262411497548) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 140754334449752) (lf 974899) (lf 974899))) (node (node (lf 270353) (lf 95666571952174) (lf 122058542907454) (lf 270353)) (node (lf 131403519221903) (lf 9371981904228622581790) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976631447) (lf 125351037239386) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956283609) (lf 5903651735997144842254) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12416393367) (lf 102263507877946) (lf 12416393367) (lf 12416393367)) (node (lf 12416508055) (lf 837768495059386420) (lf 12416508055) (lf 12416508055)) (node (lf 9003074083391570215076) (lf 720654013959503886) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244301) (lf 6789194534027151147028) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282383) (lf 1080981567373705302) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819226783) (lf 1080966172667134010) (lf 12819226783) (lf 12819226783)) (node (lf 811051) (lf 1022413883442593828) (lf 811051) (lf 811051)) (node (lf 3522881) (lf 1153049058022850582) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 7231862355198526914592) (lf 548899)) (node (lf 2214846481) (lf 125353251864672) (lf 2214846481) (lf 2214846481)) (node (lf 13624713411) (lf 1116994970223116346) (lf 13624713411) (lf 13624713411)) (node (lf 8389501029) (lf 140754334040102) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 98965106622469) (lf 855787294433984550) (lf 1812062219)) (node (lf 3154468899) (lf 9371756724247253647390) (lf 3154468899) (lf 3154468899)) (node (lf 7583932433) (lf 1144031961552699470) (lf 7583932433) (lf 7583932433)) (node (lf 9224480056518695862450) (lf 6789077436038792790028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 98961147199493) (lf 999917877820325958) (lf 14161191059)) (node (lf 132503030849705) (lf 95663552036910) (lf 132503030849705) (lf 132503030849705)) (node (lf 12691900407449987383320) (lf 1080989262411497568) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056379) (lf 7231952417295469838350) (lf 2056379) (lf 2056379))) (node (node (lf 12550627467) (lf 136348368306252) (lf 12550627467) (lf 12550627467)) (node (lf 8120639529) (lf 8855401024664405458996) (lf 8120639529) (lf 8120639529)) (node (lf 66527500755045) (lf 1022435872601735188) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326231) (lf 7969876226739257507860) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7010591498306157215776) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 1080989263820882020) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687948871) (lf 6443089996) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 140752723574840) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940491) (lf 837756401169678366) (lf 891816092124102704) (lf 9731940491)) (node (lf 12685025445) (lf 86867459031070) (lf 12685025445) (lf 12685025445)) (node (lf 1777875) (lf 126452159529038) (lf 1777875) (lf 1777875)) (node (lf 8121147479) (lf 6789194529629104635916) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147957909) (lf 1116991671687872519) (lf 12147957909) (lf 12147957909)) (node (lf 1466515) (lf 95663954804782) (lf 1466515) (lf 1466515)) (node (lf 14967029918) (lf 9371981942711529554020) (lf 14967029918) (lf 14967029918)) (node (lf 9445881521099734106334) (lf 6493929535256949604372) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319061) (lf 8926265422) (lf 1319061) (lf 1319061)) (node (lf 11585104749883086422042) (lf 8855464075059188760628) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 108807751488355205487591464) (lf 140754333909014) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309861) (lf 6789122477532624715798) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3285391) (lf 1153029267484344352) (lf 1237127)) (node (lf 10847144907794660253702) (lf 1117024657909678192) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 598085) (lf 125351037190220) (lf 598085) (lf 598085)) (node (lf 1153054011731837160) (lf 124809469526084) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 783705509597364358) (lf 86870345089054) (lf 140750106329144) (lf 783705509597364358)) (node (lf 25841409253391) (lf 1035914782559649822) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1080981565830070358) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 1153049057351761932) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677910037) (lf 102261024309255) (lf 1677910037) (lf 1677910037)) (node (lf 134702322458773) (lf 1116988373421981742) (lf 134702322458773) (lf 134702322458773)) (node (lf 64328208785445) (lf 1022405085738827788) (lf 64328208785445) (lf 64328208785445)) (node (lf 3416479) (lf 999887088138846228) (lf 3416479) (lf 3416479))) (node (node (lf 17044242358287) (lf 9060712526) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 102260621803578) (lf 4228243487) (lf 4228243487)) (node (lf 8855486620552901755048) (lf 1022418281220735008) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309881) (lf 7231916392896497319958) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384583) (lf 3187075) (lf 855787294299766820) (lf 1384583)) (node (lf 7046766629) (lf 783713201681711134) (lf 7046766629) (lf 7046766629)) (node (lf 13624688778) (lf 1080990361923141708) (lf 13624688778) (lf 13624688778)) (node (lf 111830139851395718072385586) (lf 140753059471464) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456911) (lf 95666572050478) (lf 140750643232836) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 1144001175227432990) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571270) (lf 8322285658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 6051252710184853962766) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563877013) (lf 5235113989) (lf 14563877013) (lf 14563877013)) (node (lf 12819259543) (lf 98962489573428) (lf 12819259543) (lf 12819259543)) (node (lf 108203214782563847118798886) (lf 1022424877082640398) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162383) (lf 7969786154746709934100) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031895) (lf 1144031962022789206) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019321196232862) (lf 963872580879171642) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1941731) (lf 1022424878559035428) (lf 1941731) (lf 1941731)) (node (lf 3260741) (lf 999887088541499418) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 846768000148488224) (lf 1335429)) (node (lf 6509830161) (lf 136348368306272) (lf 6509830161) (lf 6509830161)) (node (lf 14161633475) (lf 1026922977944174650) (lf 14161633475) (lf 14161633475)) (node (lf 1974509) (lf 1022421580829409328) (lf 1974509) (lf 1974509))) (node (node (lf 11476770955) (lf 8926265351) (lf 7305793449980110340134) (lf 11476770955)) (node (lf 1433771) (lf 837756398149779486) (lf 1433771) (lf 1433771)) (node (lf 12396716473472877395984) (lf 136347495645262) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 8389566565) (lf 1153003977374351372) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 963869285229969460) (lf 140753059430504) (lf 12013756563)) (node (lf 1080961229026295952) (lf 963865983540903982) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136903762043081) (lf 1080990361923141728) (lf 136903762043081) (lf 136903762043081)) (node (lf 208915598884972) (lf 855787292823371790) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10805797013) (lf 8322121735) (lf 10805797013) (lf 10805797013)) (node (lf 12416622745) (lf 1035926877187555380) (lf 12416622745) (lf 12416622745)) (node (lf 62129454243913) (lf 140754333892628) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277083) (lf 140752387735572) (lf 3277083) (lf 3277083)))) (node (node (node (lf 303109) (lf 3424613) (lf 1153022670414479392) (lf 303109)) (node (lf 88255274414891845003001860) (lf 125353252061284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497987) (lf 136347495546956) (lf 118210990497987) (lf 118210990497987)) (node (lf 17114718439) (lf 124809066807384) (lf 17114718439) (lf 17114718439))) (node (node (lf 25840603766799) (lf 86866653331463) (lf 140750106263600) (lf 25840603766799)) (node (lf 15906250893) (lf 1080950779504345118) (lf 15906250893) (lf 15906250893)) (node (lf 1728661) (lf 136347764326478) (lf 1728661) (lf 1728661)) (node (lf 17114800375) (lf 8560081960708442816524) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256524826167014998022) (lf 1144013270459334708) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 29140480991253) (lf 1116988373153300526) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288929) (lf 1144039658134405220) (lf 6510288929) (lf 6510288929)) (node (lf 9408965512754617893054) (lf 7969669061156398088212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684796045) (lf 126452763508814) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029082) (lf 8855473082258443518004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136905372803303) (lf 1022418280818081818) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260711) (lf 7969714098252183502870) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335879) (lf 3359091) (lf 999917875270189088) (lf 335879)) (node (lf 11745419427) (lf 1144046255204073477) (lf 11745419427) (lf 11745419427)) (node (lf 860233) (lf 8322236492) (lf 860233) (lf 860233)) (node (lf 1153054011731804336) (lf 1022435875957178438) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 8560172056890246201400) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 1144001175227154462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511405016791359471638) (lf 8486529212276024311894) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496542763149099064) (lf 846758103335731214) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214797333) (lf 1035930177937129530) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 837768491972378676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130307766132901) (lf 1022424876948422668) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178761) (lf 6789140490831622602772) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850933027127310) (lf 117656670437462) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 69823216705583) (lf 1080966172667117626) (lf 69823216705583) (lf 69823216705583)) (node (lf 909421) (lf 882793496149786656) (lf 909421) (lf 909421)) (node (lf 3473723) (lf 8560117995003019984918) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384581) (lf 3416479) (lf 7969849213937586257956) (lf 1384581)) (node (lf 11342766245) (lf 783713203023888414) (lf 11342766245) (lf 11342766245)) (node (lf 5302214671) (lf 131949717749836) (lf 5302214671) (lf 5302214671)) (node (lf 2007251) (lf 1152999579327774732) (lf 2007251) (lf 2007251))) (node (node (lf 792721505079378060) (lf 1035923580733145134) (lf 17181687996) (lf 792721505079378060)) (node (lf 8781505959783715618958) (lf 810743596478529582) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061472918) (lf 125352647884890) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 7010483402019495477262) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7969822190145161576596) (lf 117656670355532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577454231) (lf 98964368621620) (lf 16577454231) (lf 16577454231)) (node (lf 135805324288199) (lf 140752723230734) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293455) (lf 7010591491709087449108) (lf 3293455) (lf 3293455))) (node (node (lf 122608365592731) (lf 6443188231) (lf 122608365592731) (lf 122608365592731)) (node (lf 3825606689) (lf 963872583160873018) (lf 3825606689) (lf 3825606689)) (node (lf 1958115) (lf 140752723410980) (lf 1958115) (lf 1958115)) (node (lf 3227975) (lf 7969786158045244817434) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286727) (lf 3457359) (lf 1153025968546758682) (lf 286727)) (node (lf 7010483411371519295630) (lf 131950321729626) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1441185969377509408) (lf 1080966172667232314) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1859755) (lf 1022421580158320678) (lf 1859755) (lf 1859755))) (node (node (lf 1384601) (lf 3359103) (lf 6789194543922755797030) (lf 1384601)) (node (lf 12416524453) (lf 810734799445983262) (lf 12416524453) (lf 12416524453)) (node (lf 6510207049) (lf 117653784674382) (lf 6510207049) (lf 6510207049)) (node (lf 2023603) (lf 7231790286609372577804) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 1116988373152940039) (lf 1153040264614051902) (lf 5570207763)) (node (lf 7583703087) (lf 837765193437495342) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348761) (lf 1117024657037197402) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854497302006923448) (lf 8560027918612425900046) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50031738707979) (lf 8926265420) (lf 50031738707979) (lf 50031738707979)) (node (lf 1107986675349635222) (lf 1080962874132250676) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076870068535266394310) (lf 1022407285298987028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 855787293226024980) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3391835) (lf 846773497706709024) (lf 1597575)) (node (lf 1335331) (lf 9060712544) (lf 1335331) (lf 1335331)) (node (lf 11953940559313576148996) (lf 9371981919621785370682) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584211023) (lf 140754334122032) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 783713199668314117) (lf 846777896827027504) (lf 11476885643)) (node (lf 12550791339) (lf 86867459014686) (lf 12550791339) (lf 12550791339)) (node (lf 6107586627) (lf 136347495694414) (lf 6107586627) (lf 6107586627)) (node (lf 16712114357) (lf 7231844329804901122060) (lf 16712114357) (lf 16712114357))) (node (node (lf 1243006692703223812) (lf 98962489376775) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3959840803) (lf 1144009971320078382) (lf 3959840803) (lf 3959840803)) (node (lf 1558312547387064394) (lf 131949717749856) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1720444884832141374) (lf 999917874062229518) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12684845205) (lf 139647037456460) (lf 12684845205) (lf 12684845205)) (node (lf 136901614280857) (lf 1026919677798645812) (lf 136901614280857) (lf 136901614280857)) (node (lf 62129454227529) (lf 1022418280549646358) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211553) (lf 6789095455934860443670) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1613957) (lf 3457383) (lf 1044938478381236256) (lf 1613957)) (node (lf 15369314469) (lf 1080990363332509798) (lf 15369314469) (lf 15369314469)) (node (lf 1035945575462789254) (lf 1026938369496236108) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13577312605488510992432) (lf 1022424880303865918) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81605370723237347941498886) (lf 86867458637831) (lf 8560172052492199690288) (lf 81605370723237347941498886)) (node (lf 1062952877965000844) (lf 963857188119035934) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16443449541) (lf 1035945568885227606) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 855787292689154060) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671562903) (lf 102259816349703) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447603) (lf 95665833902126) (lf 103916265447603) (lf 103916265447603)) (node (lf 1876195) (lf 1117024657305698416) (lf 1876195) (lf 1876195)) (node (lf 17249059056) (lf 7231817312605183361044) (lf 17249059056) (lf 17249059056))) (node (node (lf 1302559) (lf 131950455947342) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 1080962874937835572) (lf 12685107381) (lf 12685107381)) (node (lf 136905372803301) (lf 124809469181978) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260721) (lf 7231862349700968775702) (lf 3260721) (lf 3260721)))) (node (node (node (lf 335897) (lf 3252619) (lf 7010510435711887654948) (lf 335897)) (node (lf 1384489) (lf 136348502556792) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 8322285644) (lf 14564270277) (lf 14564270277)) (node (lf 958515) (lf 124809469689944) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 95666571935790) (lf 882809993186279486) (lf 3288473613)) (node (lf 97318524477583) (lf 86869740879902) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415303) (lf 9372026971011221946454) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 7010438366023221690382) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5973155865) (lf 1116994971095728186) (lf 5973155865) (lf 5973155865)) (node (lf 12819308711) (lf 8486340042399976734772) (lf 12819308711) (lf 12819308711)) (node (lf 9003074085041039229092) (lf 140752723214348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326217) (lf 1153011674492731412) (lf 3326217) (lf 3326217))) (node (node (lf 88521357582479) (lf 1035945570965700694) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 102260621819962) (lf 17114325179) (lf 17114325179)) (node (lf 909387) (lf 140752723378208) (lf 909387) (lf 909387)) (node (lf 3408193) (lf 1153029266813255702) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3260753) (lf 6789140497428692369440) (lf 548875)) (node (lf 8191210140077751713934) (lf 139646903238746) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5033746499) (lf 1026922976333529146) (lf 5033746499) (lf 5033746499)) (node (lf 7584194661) (lf 124809469280294) (lf 7584194661) (lf 7584194661))) (node (node (lf 1138699) (lf 3473791) (lf 7969822193439333613606) (lf 1138699)) (node (lf 15637881001) (lf 810734800788160542) (lf 15637881001) (lf 15637881001)) (node (lf 7583932489) (lf 1080981565829988430) (lf 7583932489) (lf 7583932489)) (node (lf 1859795) (lf 5903633720499123699724) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1144009971790233646) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 11879702697) (lf 9371783754641110941742) (lf 11879702697) (lf 11879702697)) (node (lf 12691900407449987498008) (lf 1144050653250650202) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1007707) (lf 846773496498749454) (lf 1007707) (lf 1007707))) (node (node (lf 10671579275) (lf 126452897726540) (lf 10671579275) (lf 10671579275)) (node (lf 3825639465) (lf 963869282344288308) (lf 3825639465) (lf 3825639465)) (node (lf 9076870067985174806694) (lf 1022421578950361108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211543) (lf 140750106034196) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3539291) (lf 8560081971703559094304) (lf 1335443)) (node (lf 12013838499) (lf 139647037456480) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 1144016568390221882) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927727) (lf 1022435875017654328) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206973497100812292) (lf 810734803271188510) (lf 1153022671488221232) (lf 1206973497100812292)) (node (lf 11879669925) (lf 86869740716062) (lf 11879669925) (lf 11879669925)) (node (lf 1728659) (lf 1117018059967332430) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 7010501415318493364236) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 1035926879268028468) (lf 10268876947) (lf 10268876947)) (node (lf 12148170899) (lf 8855401021365870575662) (lf 12148170899) (lf 12148170899)) (node (lf 12765696388194831515674) (lf 139646433460320) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358953151) (lf 5682272796012252938260) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1548443) (lf 8926216270) (lf 1548443) (lf 1548443)) (node (lf 11585104751532957909034) (lf 98964368785460) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66528037642313) (lf 124809469149206) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 1153006177068728342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3359083) (lf 8560145022098342395936) (lf 319495)) (node (lf 56628003282983) (lf 126452897906790) (lf 56628003282983) (lf 56628003282983)) (node (lf 598087) (lf 117656066375756) (lf 598087) (lf 598087)) (node (lf 141303419347177) (lf 140754334236734) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911371) (lf 1026907585519583262) (lf 140752387964976) (lf 96217938911371)) (node (lf 34637904994343) (lf 9371909846634584522782) (lf 34637904994343) (lf 34637904994343)) (node (lf 2007189) (lf 1144031961552732246) (lf 2007189) (lf 2007189)) (node (lf 2023639) (lf 1153029266142167052) (lf 2023639) (lf 2023639))) (node (node (lf 14429708439) (lf 102263641817146) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447573) (lf 1035923580129165358) (lf 103916265447573) (lf 103916265447573)) (node (lf 1876069) (lf 124805308178464) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 6789122476433113088020) (lf 3227907) (lf 3227907))) (node (node (lf 18144022421519) (lf 8322138117) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228341807) (lf 1144013269855338548) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803241) (lf 1022407286104293408) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522869) (lf 1153012774138593302) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1106053) (lf 3449251) (lf 8560081973902582349860) (lf 1106053)) (node (lf 7046766631) (lf 139647037456508) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 1117018059967332428) (lf 5302231115) (lf 5302231115)) (node (lf 811091) (lf 127558584352872) (lf 811091) (lf 811091))) (node (node (lf 401425) (lf 963865986695086126) (lf 1044939579771912254) (lf 401425)) (node (lf 96218744414351) (lf 9150666011339979096094) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 126450683084890) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 7010456380421731205134) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14563877015) (lf 102263642095674) (lf 14563877015) (lf 14563877015)) (node (lf 16577405095) (lf 98961281613876) (lf 16577405095) (lf 16577405095)) (node (lf 1892455) (lf 1022407284896333838) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 846773496901402644) (lf 3260685) (lf 3260685))) (node (node (lf 122606352326799) (lf 1117010364392734806) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325167) (lf 1116994970222968890) (lf 17114325167) (lf 17114325167)) (node (lf 614443) (lf 1022418281489170468) (lf 614443) (lf 614443)) (node (lf 3547567) (lf 6493974574551758274586) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 8560027928508030550048) (lf 77978150488493595035746308)) (node (lf 53328528793617) (lf 125353386082400) (lf 53328528793617) (lf 53328528793617)) (node (lf 14161584323) (lf 102262903668794) (lf 14161584323) (lf 14161584323)) (node (lf 7315693645) (lf 1022418282294476848) (lf 7315693645) (lf 7315693645))) (node (node (lf 2885902347) (lf 98964972404743) (lf 140750106181670) (lf 2885902347)) (node (lf 3959808043) (lf 837756397210255390) (lf 3959808043) (lf 3959808043)) (node (lf 7584096329) (lf 6443188302) (lf 7584096329) (lf 7584096329)) (node (lf 8389599349) (lf 7231799293808627335180) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 98964972601396) (lf 140752388145222) (lf 10403111059)) (node (lf 132503030849681) (lf 95663954690094) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384969) (lf 1117018059967332448) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756268) (lf 999900281875922958) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102815008776339) (lf 136348502523980) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639513) (lf 9150548929844295155764) (lf 8120639513) (lf 8120639513)) (node (lf 57731273498697) (lf 124809469132820) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162395) (lf 1153029266679037972) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3490145) (lf 7231952427191074488352) (lf 1089541)) (node (lf 55528894308389) (lf 1117018060839911524) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 125351037091916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194343) (lf 124807321976894) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155211) (lf 86870344695838) (lf 972880885416919088) (lf 1155211)) (node (lf 11879620749) (lf 86867861684254) (lf 11879620749) (lf 11879620749)) (node (lf 14564352197) (lf 1144040757645852750) (lf 14564352197) (lf 14564352197)) (node (lf 8523800679) (lf 846773496364531724) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253525) (lf 98964972994612) (lf 1253525) (lf 1253525)) (node (lf 12550824099) (lf 1026916379263713326) (lf 12550824099) (lf 12550824099)) (node (lf 139652943757470) (lf 9150666049822886068324) (lf 139652943757470) (lf 139652943757470)) (node (lf 9445881521099734106302) (lf 6789077440436839301140) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684894349) (lf 9060483150) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 9150611980239078457396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108807751488355205353373736) (lf 1022405086678351898) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162407) (lf 846764700942467094) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3408241) (lf 7969885240535582031904) (lf 1368199)) (node (lf 11745435815) (lf 1117024658043895920) (lf 11745435815) (lf 11745435815)) (node (lf 5973286981) (lf 126450683035724) (lf 5973286981) (lf 5973286981)) (node (lf 9445818464107210014896) (lf 1044959921273897028) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 783713206245908614) (lf 86870479306782) (lf 7231979461982978293816) (lf 783713206245908614)) (node (lf 34637770711055) (lf 1080950779504443422) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106488855) (lf 1117010363385905238) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 5534689832924518449166) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797335) (lf 102263641866298) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 9372062977818008420398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 107598678076773038304280644) (lf 1022407284762116108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 8560009907512451268628) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870935) (lf 139646903238734) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341871) (lf 102261024456762) (lf 8523341871) (lf 8523341871)) (node (lf 9150634525732254580904) (lf 124807187529760) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359035) (lf 7969786155846221561878) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646727) (lf 3219847) (lf 122058408493092) (lf 1646727)) (node (lf 3825606697) (lf 783713201815928862) (lf 3825606697) (lf 3825606697)) (node (lf 5167996997) (lf 126452159529036) (lf 5167996997) (lf 5167996997)) (node (lf 2023669) (lf 140754334580840) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 95666437881902) (lf 140750777450566) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 810743595539005486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191327264458147414166) (lf 139646433230938) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 6493974567954688507918) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416458905) (lf 8926117964) (lf 12416458905) (lf 12416458905)) (node (lf 12013854871) (lf 1026919677798481972) (lf 12013854871) (lf 12013854871)) (node (lf 108203214782563297027211302) (lf 1022425976594284558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211535) (lf 8560081965106489327636) (lf 3211535) (lf 3211535))) (node (node (lf 122606218076311) (lf 1144031962157006934) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228325425) (lf 963872581281824826) (lf 4228325425) (lf 4228325425)) (node (lf 2056429) (lf 1022425978070679588) (lf 2056429) (lf 2056429)) (node (lf 3342661) (lf 1153009475872096282) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 999890387479085088) (lf 1597573)) (node (lf 10625756950164884619280) (lf 136348502524000) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 9371972912422530613306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941733) (lf 1022424879364341808) (lf 1941733) (lf 1941733))) (node (node (lf 13624254603) (lf 125353386082309) (lf 1153029267886997542) (lf 13624254603)) (node (lf 1400995) (lf 837756398552432670) (lf 1400995) (lf 1400995)) (node (lf 12396716473472743178256) (lf 8322236494) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 8389566517) (lf 6051252709085342334988) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 963869285364187188) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 95663552053294) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 1117019159478976608) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065756268) (lf 140750105985038) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805797005) (lf 9060712524) (lf 10805797005) (lf 10805797005)) (node (lf 16711622837) (lf 1080962874132348980) (lf 16711622837) (lf 16711622837)) (node (lf 62129454243881) (lf 1022405086409916438) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408159) (lf 1153049057888632852) (lf 3408159) (lf 3408159)))) (node (node (node (lf 565253) (lf 3457381) (lf 855787294031331360) (lf 565253)) (node (lf 12148056227) (lf 125353386279012) (lf 12148056227) (lf 12148056227)) (node (lf 127008023044291) (lf 8322138188) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911023) (lf 15235530940) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863553039) (lf 86870478929950) (lf 7231979457584931782704) (lf 43433863553039)) (node (lf 12684927117) (lf 1116979577060179998) (lf 12684927117) (lf 12684927117)) (node (lf 14161584277) (lf 1144050653250650190) (lf 14161584277) (lf 14161584277)) (node (lf 16712130791) (lf 1153018271025725452) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 102259682131973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 95665833852974) (lf 31339638464533) (lf 31339638464533)) (node (lf 193520556769312) (lf 1080990362728530022) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304358969585) (lf 1153003977911222292) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1220749) (lf 126452897726542) (lf 1220749) (lf 1220749)) (node (lf 9224227824150619963546) (lf 9150620987438333214772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 132506789404873) (lf 124807187480602) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309863) (lf 999887088273063958) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335877) (lf 3391859) (lf 1153040262600785952) (lf 335877)) (node (lf 127005338427555) (lf 1144046255673950320) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 139646433181772) (lf 7047159881) (lf 7047159881)) (node (lf 1153054011597586608) (lf 124809469542470) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2214731791) (lf 810743599498428462) (lf 7969885253729721565240) (lf 2214731791)) (node (lf 91277957943850287122137102) (lf 1026907583170740254) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104419007622332438) (lf 1026938371106963542) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303956300009) (lf 1153002877996924942) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3825410069) (lf 1080966172666970117) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 7896044232040197341236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705812644037) (lf 1022425976460066828) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211529) (lf 846766899831537684) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850933027094542) (lf 117656804655190) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 69823216705567) (lf 1116994970222952506) (lf 69823216705567) (lf 69823216705567)) (node (lf 893027) (lf 1022425977802244128) (lf 893027) (lf 893027)) (node (lf 3506491) (lf 1153022669743390742) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646725) (lf 3441021) (lf 1153025969217847332) (lf 1646725)) (node (lf 11879653543) (lf 8412499010814847860766) (lf 11879653543) (lf 11879653543)) (node (lf 5302181903) (lf 1144046255204073548) (lf 5302181903) (lf 5302181903)) (node (lf 2007219) (lf 5534689831825006821388) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 1035923580867362862) (lf 140753059151976) (lf 1204243)) (node (lf 8781505959233624260750) (lf 810743596881182766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1144039658134208602) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360920) (lf 999887087736193038) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269787) (lf 117653516156935) (lf 1269787) (lf 1269787)) (node (lf 16577257623) (lf 1144013269854945332) (lf 16577257623) (lf 16577257623)) (node (lf 135805324288167) (lf 140754333843470) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326223) (lf 7231952420594004721684) (lf 3326223) (lf 3326223))) (node (node (lf 105014031999119) (lf 9060483162) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969377509408) (lf 9371909862027747311674) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 2056431) (lf 140754334023716) (lf 2056431) (lf 2056431)) (node (lf 3260743) (lf 8560081968405024210970) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p32815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48de0bc923581f60232919c5ff0b9a1952915c0b9058d1c2672287091c2b19e434087030e261464501c5331ce528065018a010119285e50a8a17011937fe3d7875e8e1348c42e6922b0e1248d4713923306360ad46ff82691c2a0e8c8b7523584d609c470a8dff069a0d82384d2310dfa17349158709246a06ec6f452359c4e03ac73681650382367401d8e6d0d1619e42698047085e104c73281af00a211446e6806d02061d8e3b1812710aa1e1a8c6c515108f01b48c688208e13070c915923124661bf473683010b7a17341c688470da235a4384923498d71d84433880c8e1303a401c845b0e1210bc2098e6500a231ac30c871d10f6133443e8d9d0fce0584036876310aa208428a853d081131ae389871518d548d66b487130e2a396c23c8c6b98d62f6463983d322464762919c0470082396c6b48479131548c62ff86548f63219c3d8522f94822914046522b8d1217fc33c85c70cae0ad42b34d338626196a423c7090e2634f438a8c1d07a61a0433c922b0e061c042c885bd108e34ca66fc31b0119211e65886b70c561514395888f10b6211c906851919bd48ae2ff922b0cb548b60e182c4a4570c041c687131a7a1c5460e83d319fa17fc32a85bd1a6618ac3949123a2461002914c17b0119489e18992238c760bea297c3b3244614ba912c19122630f2489852238fc21fbc4174d3f8e261b1431e8736904b34fc41247298e1e1ca2910c0fb044920564378814a43f1fbc3f0521d90b6211a8cdc5f123361f72394c3d30e51486e44387d70e4b1c34392866d075d48668ab8878a42f191c18082f6a2bb1c441e88183224a0ec42f7915ca42b128c29352138e22060c295512587a244928d1c5452345484635b862b0e45483e07a80d2a41b10d42b951c38eb6470a905c28b07514826278838aa40f11a4046479790ea1e5a902d18d00d9480e14485d88fab20c43ea52018946136a8ffc5810bad47f63128722a3f7214c2f851f98c721cd28fbc6c70e6947d638586b90e4d1d563aa887aa3e70cc48d6512d8e2a44b28dbc70f08e218648db51f1854e18328f7c19123c547b64448824a3871c3c29585290bce470a8f5c70d0e5145863188728906f21ec43e87e68eb71c2c443888b0eb61d5443c882722c11d5e3ab8836a3d312ac27c51e7855a06648e251e5832247161f287152389478e38a833107ca0ef28f0c4ad095e00d28efc71507d61cf28eec6cf029e0e2a27ec6cf071513de27e868509ed476e38687172356476638686b70c561c922bbc5450aed475e1f78736a3ab0a0c13e8566a3a715242a68264909f1d6c42785f0a3a317c443c8889109d473e30e917505860c4c132482d8eae20b28e6c61923971c348e48717229721e43ad8825110e452a8e4c4730c621c3433086650e46340429351c790fa209a680cd01104d46a68d4888ca38b0cc41e151c38cd61c8a8e0c54b0a9a00d28dfc6b90e45200e42d8802a37b21ec43e8856a37712ac27d51b988e21c348dbc88b0eaa209c443875b10f21c5c3328526a36b1c34392519786621c541f282a7232d46ce1f291b185420cc438a9196a35f151c30f9170a35b1b3c0a78384a357464c44351a990de21128d3c29705b546961e483ba90a321442f851a3886a15da8d0c2c9233f03e418e519d8be220ac8cdc85b10a51c8e3868722a33305ec1d4519783220f0a8cac8252327222443c519190b61f0a8c7c0d901ae00a40408150a31b21543b1518b866a1a5408d83848af7104c22142e980ae15ec174826486c3011413e822b04950d5e1ab867f06c146263c1918790ee1e9a089c11502261a5202fc06300be024c057518586560eea8c1c6cf02a146061948384a23f1b3488f505788b6113c82b517fa2fe409413d902ea2ff09dc13c903aa2fb010c0b9808ca2f70d6c1ab86a70d560a242eb51798d5a0d6a20cc059083145de02b829d053e09928bac27f04fa0b0a8b9c45d08aa414a20cc419088145c638a82a10c1900060078001084545be02b8281011945b602c8465011945ae3229064a0c3418439990649eab3d643998f548f5f21dc3d7516982ee08923fcc8750ff1459e38591630a560ec4412866722cb1d6c43c871ea2c71c2c3eb87df0eb61d5c43c882d22c314a429586650bc21c7a8afc3db018207728aec6730a59456e15082c9035a0f022efc5df0e3e21e43ad87d710ba0ebc2f686748bbf177c2f191598cea0ebc430886f0fb5455e44487d69a7f22244194d018eaa222a659d0e708f23b1a63acd4118ea21e43ad8825110e34048a58cb298eb34fc6a0870d18e94556195835e98eb31d430c871ca2a702ec10351518a8e15928a7c79110ce1de28a6c6cf0d29452e386863108e61c8c33585268eb31d643f651498e3a178c1d75147848a02328a2c71505420f028a1c2a122831c5419883baa27f1c3489f51398e1a44e43ad8879226a1f643aa888b227f1c9c39486610bba1c6289ac3b10cce44d289ec88b227721f43ec51398e1a1f5c44383b10cda1c9a89bc321075d44d61d985e30e3144ce3868825104e1d6c3aa887911161c5c2ee8722a2630a841df512f8e2a05fc896c2a107920cc41e0485190fa2142895c6970c321c62894c5050d6a449e34d83930db1449638781830765448e3f291219112221a88fc5490c7e098c2c74449883211222e9c6c90e7917462e8808b0ba5) (ReplayFast.packedGroup 6 0x214c3eb88890fca011c2b28a3d0d42221c2de8a4d0c5e01f4037801d04ca155410885910a860c041ff838d0d4a3e442a987ec914701040228e1490c30cac1e3835e8aab15543f4c041008a0c4c14e82c48aab15543e0c9370e571a9c9424555808e159451e890b0aaa1a8424e9289008a1cac35287c120e20ff480c47c180820114162928705421f5c4b6888906421f2c1a0472b808e159451e86a1093a242c944855500fa01bc44385bd003a099452683010d4a1f0493c928b0e551f0636186a1121618bc2a188a30086010401b80451bba3b2c37e87c10fd221848338f6120263abc83e824f1deb0574072845708f249fa3f4c079003201bc02288d501a2440477a47c1921601e400c806f008a011c83d8f0510c203422aac7c1008e159451e87e90aaa154c02080450e5649c26b6c6030cb51cae352849d12164a2444385bd149a18bc03e806f003a09940238565147a150c325872b1d960c7c198896d0e220a5c1d787dd10b6214c3f6c5f108ee266a395d285126e1b0c52685431ada1cdc536890b0fda293435b870d121618bc395860d08da48944b682970642466c1d74d6da50a24dc361890b0a8621843f6c8d5018227423e0c041008a49c40238565147a1fa43528555093a242c94488870b7a2934317807d00de007413285430602192c6ee8ecb0f824144361890b0c5e4a1449b8ddd0d2a128403c8043003201bc430925501a229b476d8d6d0d6e49ec19e87ed0cea1fbc4324ecba50a24dc3618703251e0e0a6eec31f066225b4422c711052e0ebc16e91910fb91f0694289370d86242c52685910a861bf488088d510c21cdc536870d108a1a4c1b28331248625b44f882970f81211639b8a6d00fa01bc00e8265121629348ee89f124fa1f0635b862f05ba1f044378845241a2742430c36322b2128434a47e9893a242c944807d00de221c2de801d04ca29340238565147a007c03f9283221a1fa484f82d113a2110c23f90c48fd3242c18092850fd21a8449b47e98b22150c02180470d864a1449b82371f223b2c7a98ddd2096495493d833d06c629b43f486950d6e21bc25088609f234a1449b86c30086011c381928d1f220cfc86b528d926e150c947831f066225b4388829725194a3e03d801b00de1a541c384a109c245640a84ecba50a24dc36188a30dfa3b2c1b186950942456446a91018432288a765c0df0086010401b80471f223b2c880815d012202bc22d9256a2b30f948ac829712d945661f283f112da29b438883210d6e4562886c07d00de221c2de801d04ca242c33b867f0de60e0c1c38a4d00de007c023807f13a2110c06088d5029e080c4f8843522194a361d787d7111220ec2ab928b8c2e266a942c043008a4a12938d2710cb54a161949284a5130f5c93b86bd14d94a1e0218041008a0b1414982a112da1c441d7831f064224dc942c39f06b94a0e0238079003201bc06a8f22a50309a47085257a4ae01b2443c6a5110d49fe0369257016549f6020804505260a5c93782c8a4f70cfc1ff5279808a011c840526f879225b270ac2a11c2939ee9378041008a39ec0728ef4a4df0104022926ea4ef0f341eb8a6d24eb18e439b52738082011432b92718c060b12937c0df01ba3a7a383d1f91a7e138c1b38706a4d718dc2c452678a6247e2932c045008e403c81d8551206d221e24e888714da1af431c87010cae1cdc1808a2307e2235410c9255879a0e341f383ef073e25b448589370e220a5c19083ff075e48ce8ab87e4910f274444392318c761952443c90b0e1a1b0c380838d07ae458444388890fca197c18084008acb151c2b2472b8e1a0a4c150896d07ba1cac190888b22760eba732c3310705159635185c70ac9396e0228e1587920b22384c21920c5127624e87090082011c635899a8e13127491885bd0e12185434e8041008e1c4c70a8c6b1345385602080470e2a31ac4c6894107a6476a6ffc85b107d31ae72d84791ad1280e31585728ec3219c3b0806c893f31ac036449d893e48cc91885cf0bfe196c92a86431c2a127240fc06d1bfe08e2406c69d0c2a150c1ae82330e2f1c5c2ac4679907a21bc43f449d8cf21a049328de901da1b44736845b02ca14f424e880d10ce207c28a449f8cf21a0491992310b9e17fc32d925524ca16f432186d11bd203b450187031cda059429e849f088e399407a9266893f39b422d868b0d021354289881f10ce203424f926b1cca13ec07a926d82da0232935c57b1cb611e46b481c31c89280e501851f011a03d473284e31ce5280e3898a02a4d30b94132526787460232932d237246a1c0a40dc81b0f1b21d43c65263a43a20aa91ac17724694956029805924aa1bf49318e6524c9217e43e885f0ce93996732847f1afd4996345805500b21a0427d89ab1cda135c732526380aa36d2930c4d713551c5e41e886f10fe1c5a3b1c76300d9491610f92450f21497e92d812724bb20743c1c8770f05496e22b8514a4b301b40579257a47a1d7a92ac05700aa1a043468386a30f040409f476ba30e1daa920d241185e0f5c586524187a64902929c05500ae0e2a928c6a1249f21bc430c8610ce94936433881ea4971e943bac8750ee9492610f9247903e491643387a8a4871adc31584fb08621cac8d48572a4830f3c5ac523f901648f643b876a9c2b1bf470a523b84060e1a91cc14f070d)) (q (ReplayFast.packedGroup 6 0x110a220c0590881111e02c84468893016422447398e261ce239bc7130e6d1cee389873a8e6b1c4c39a473d8e261cf22e9c7130ba50f0e38a83c284631534118441f8a96107a06ac05301a9036602980d88b1f15242c7415180aa054206bc05301ad034602980d081a7014c06945678a8e159a2b5c5470ad516362a4858c8b1715242c545898a9216222c3c5490b0d092e022824a885f011c21743bb8e2a0eea1dec71507790efe38a83be87831c541e045698a8e15a22b6c5470ad93dae3858f6a92a701144a945658c3615923f4c61d0fd1456602b91d28e9b1d3400b513781a2028c886c0a50c19049603681250f061d7a880c4450a96106c34a50d78d2a048483d50c58c0e0ab41558695096312c42598034a13f412429e90faa0f7181c83d507d82c200fc92f507b8c0a02ac8e05067a4760e0a825d04921aa0ff485e50238c5615d280cc67b0d061bfa809d06d07f640423e1c54904c61f0a7c8c33107ca47727b5c70f0e1a34427b3c05909ed3d862a6860704960b127aad0e507fa418a6eec3a31bb93c1636086a51d9714643814eb18c6618ac5a74eaf8956134a70ac16f02da1c0a6eec3a10119254e03a8025049522a635285210dfd221e385888690f70a5c1ee863310a71c2c757484b8cfa1384381483b8d3a185438cc70b0e311f662a487c28e0f0a8416243ff8d7a49d2037c7e907fe011c2b2849d00de212c3ec86830a9201ec03c872b1256237448987070c2a1a741e7893b24ea0fc4112883a8fb30ffc34f884b00de1a0c2a480470aca01ec03c849d0fb223ec47e861512a6243c93a83f11152089447b82191bcd1f661ff884b00de1a0c0238565093a1f6493a887b12e20f3c4298a4090f70f5c72647d980de181c022804110960ffc16283010d3e1c2c023856500860f346cd8dfd067e10043f3887d10f61f6438c87d70c2a2562425c06f0792181c158c041008a0b22037c3ff008e159424e82b100de228c395870791661c2c49588dd1226185434e8eca80df011c2b286c30e5624ac49d86150d3a49d41e683f100de212c41d406f8c721b0c037801f00fe16f42c485870e0e110241dc01900f201bc06888af11ba1c2c00e807d04ca249410c87191e0221ec43e87e720460b44202471b8e161c6a3ebc297226d1f0e2de86bf24d50ac61ff870b008e159436182b11076228c3eb88fb12b222cc3e147d784220ffc30a869f0e16010402288b312a61c6443c887b111221f43eb87e7080a0c04162871f052644dc4ad483b893a1b0c158884b008e1594520849d05621b0c41d884b80f601e48fc927503e2089241dc3ff11463772158c6c307fe1c2c0238565093a0ac447d883b14820f5c3e188a312b11f0e31980470aca0a5c19083af0fba1f8442d87ef0f86224c8ec8a310b7a49ac38f883f849a0c0416d483b8e16010c02292750e2e0f341f88959119a0a5c19083af0fae22243f28a1504323d54201833f20311c7e2de86370cad1c5e1f3927485630ffc36882b111461c5c45986150a861a7c3858043008200dc02280470c86254c80c90811ece3ac438c815d01ca220443d885b10fa20fc3f385590b221164939830108020e3c2da884b109a219c418876d0eca02bc001806c8e2f12741ff82b111461b0c38b9275121e25c41e7871e8e2f0f341ff82b111461b0c38f86150a861a7c385883b0b221c5a41dc6390ca91c7e30a85430d3e1c2c4878971052e0c841d787d7111220ec3e58559068216441c685558d4a1c02158c3ff093a0ac436192750c2a1a7c3858e150e3e15542de8a5111fa256c1eb8ecb8c660a5c757c7192326486a2aac70b008e15544598eae8aab49cc1809275121e25c41e785548fdb1fb48774eafa2161544881480790b6201a70ac6c324ea185434f871f12a637764878971079e214a4a9d1db11670f5c1e988e08fdb1544873471f86620a848d242b187fe185434f870b079a1fb42de82b111fa228c6ee895a856301f4037801d0fda16f413283cd07fe185434f870b00f2010c00c91db1146214c1f880d11c2a254c14982b11d5e1c7c43c887b111221f43eb87e711663de476f8f4b1eaa3dac0e582d1115122ce385833f067a0ebc76588b30432100a4a9c01900f201bc0688591079a08dc30a85430d3e1c2c0218041006e011416283010e3e220443c887b10b6222443e883f0fae1f9c2ab8f0512a63a3476f8f5501ca11e4025821b08aa49fa4a9cecb0642254a782c33f08013b2e4a988f7052e0eba757c01b0032066a70ac0430082006c00c819b0389214e30a869f0e1625c46ee890e8fdb0ffc429855124e60c041e6861500861a7c38587ed1f3d377614b8321075e221e8b287d690a749cc18083cd0c2a010c023869f0e163e5c3f6c719067e17c64428759080115564b88a51121e0a5c19083af24d61f74126885b13ae1f0c31a82da87ff1fa41ff44778dfa134a1ffc3ff0d06221c2de8a4d008e159451e849d121649dc3958937121618bc303859100820114164899b24de185c35085430e220a5c19083af0fae1f74444885b1076214c2ab84770be10ffe3f483fe8aa70c841a043ff87fe011c2b28a3d110e16444858543093a4a2439589370d42228c4b68711052e0c841d787d7111220ec945855887ff1cac2aa8041008a228c1ff81bb05950ffe24e890b251225b43888297126e0c841d787dd10b6) (ReplayFast.packedGroup 6 0x1e463c8813c9ec700ec01f803d1ec54dd62578694a6e70a7417c53718d9a163a9b7c7b50ebd4db63af88310b6d4dae2ee8718a6d34a7438d5367896213e29b2c6b723b246a44325363852e0b728c3c461230d4d8635b91d9253220f4446535f8d3e2e6a9aec715066245329a1c33126854d6e07980d6a6b304a49abc7830f1d4d5631991b4a6a7075477e53518f9a0d0a9a7c48318954d361c68402a2cb0a9c8b2534b84ea48121dfc6970e350ef61de83bf0d0e180c39b5349815e4d1e3b78786a68b020418e534387c60a9c1e1533fa40a4cfa288c81b0a214d063588726a67f208428850c5a18a0eea98cc6c326314cf619883e326154cee131838aa657060c995523fa47e02c299cc6190e394cde08b8150a66b19ac2f38526a6170a9c985928aa4fb0e7c93e533385424bfa998c891110644fa997c6610e314cb60c183d110f9449614b9124a6570f449734bed97da120c5ee53298c060f0a993c3310d294c663539318a64b1ac498253238d5a1a52990c5ef076d4c7e1f0931d8c6647aa93ec32924f921b6364864110d94c6e1998264a6330e7c38152f5a5ea0ed298bc29d058d4c5614e82faa6271aac34a531184920d7a8b2c3c722c92e1e5bc8483170d4bde1e392f6a61f04e48bc530d88e618d4240530b835e0f0a984c47124254c1e34f925ea5071aac94153058e3246ac39353038bd6149a980c61918c54bfe1e181af07754bf635e8738a5f71afc2c752f98492159a97bc32b07794bd62f7852aa5e71ab409c84d2a51f489494784daa5e31a7c38d52ef818218d416e52ed8eca21e2975c7610ef14ba630582c6a5cf458c1d852e5810a0892971d1950a554b86195835aa5bf0f648b051458792451296ec24925b7187c2b652d98bc21c6296bc83d0fb54b561958694a5a7117413d849f893e126a968c6b10d2e4b22051c0a301b14b3e1509164a59b0aac15691e0a5971b1431e8734a59344cc29385e10bce4b1e38c91ab0e454b161ec8726a587141429f52c1906a20cc3aa91210e324afe2ee8722a57b448429392bb8bce1c8a95cc4310b0d4ade28086d4a56b46ac38c52b388261102958c719255f48641d852ad83923f92955d05b08fe3c02954c7f108494a9e8e38526a54b108c3f1806c90232044434505fa0be416c26b8fc2a547217c4454767905a1d9a950c0a101a14a7e35285210e054a763aa886aa5370a3c2ea52998d32165436b5297851e176294ac83d10514a4e3af87bf04a14a4626c928f902a20a2946c26f0ec14a2e15383baa51348d429547e187be1f84413528786420ec2942c0a101b14a0e1248358a4ff09ec136886ea4fb1a9c1ad527b820249e60a092778f1a1d4293ac6a922a149ce05080d2a4e31904935c6bd0e6949a6320919aa4cf190439d525f8c321c6292ad1950e35490e34b923b8c32489491ad1950e31489e2718524a44b128c90dc4710a4d485678081d11dd5483e10c853ea41b0a342ea51fb88e6149a8ebc4710a55473e30c91daa373141436a518f852e0eda86fc0f501ad423e847857121bd461e2098444a2b7165436a51498e1a490a89bc03924fd2036385880c8a5f1c4429751358e2a456a2efc70b0bbd408e38591489ec3014c89b4a038a8e3d82444c057239d21f6385913490ef1aec90648758c2246e2437c5452045212e342884a8e2f1c4c38b486d8e26475a3ebc7110fad219e026918690cb151450148638e26499a42ec05724d1216e145923490ab1c3c90a484180aa463a41cc45700010ece38883b28aaf150c2ab45738a8a15ca11dc03d047508f601e823c847300f411c4425807e1092211c03f0845109e01f8426815f00e405740b1807202c2059c039016505060268140827f013409f4143809a050a09ec04d027904a601d81288187012c06140c78096031a062c04b0189032602580c884a7013c1294251809e0942096c03b025910a601f842884ab013c12a412b807604aa093c03b024d10e602884388877014421d443780a210da393c70d0e4d15d62a285748ecb22243b2481191122102407c8891021005e42a80168feb21543fa47bd90aa1ef23d9c8550f651dbe42a876e8f8f21543e3477b90aa1dea3ffc855101d1ff642a87fe8e9f219c3a747f390ce1fca3ddc8670f751e4643387908f0b219c3c247ef90ce1ff23e7c7ef0f9d1e8e3f787a2903320e440c47a190721e8242cc85b23f5213642d8858907b21bc43647cd90de1f323fbc86f10791f8e3f187f690471f8c41148018fc62002418c83110991f2641887c88f7f20c43df47b590621ed23f8c8770fe11e6643b87988e9b21d43a647b790ea1eda33ac8650ce91d9e43186748ecb217433a406d8ece01b23afc76500d91d763af806c8ea31d7403640178ea2005a3a9c753002d1d3e3a780168fc31f843f788932369209e1ef8183076219cc38683b30bde19b42f491b5111621f4413852ca2c31c348b043af8e220eba1dbc711076d0ec638883b0876b1c441da471d8e161c72895c70b225514ae387852a8a4f1c3c29345298e1e14a2296c70f0a5915662a185588ab7150c2ad43ff8e260ffa8fcc71324e947de029920ea3ab152493551318e2a44c28e9c29d244d469638991f8a3371c4c8fb518380aa460a174c27f05d1464e2a391d48af701642bd51858c6246fa8b2c7152309099602b8264888b0164222444380b2))) (q (q (ReplayFast.packedGroup 6 0x3baa279c8470a1912fe028804f1e4a3c3494f85810b0616149e484bf0dfe504438044bf9afa35fc0278f0d00a23c9494f85852792160425f84f31e520ddc25b945a89e7013c786836d1e364a7c1bc8f211a7e13ca25fc789009e3c341b68f1b1afa35fc0288f25253e16149e485811e5a0d8478489071e5228e43698935067e3b7c25f93ac920f013c786878906c23c246be8d7f00a23c9494f85852792160479683770d2a12dc25c8906a7930144792804f1e1a4a7c2c08f2d0b0a1e246bf8d7d0cfe1aa41b683611e363c249e48f29096e132c483cf23120e3b7a94fc789009e3c340288f2500aa35fc6be837f06ee0db478d929f09d213bc7828f290d520d84a2c8f0927923cb294fcf1b009e3c340288f25230e3c8c94f86a50d520d8478494591e5a4f242a88f29125a132c8ff54598506516294fc0511e4a461c78d804f1e1a35fc880846308ca4a7c7948a3928bb0d84a2dc61f22a128e67968f231e1215ac51c545988ca175a9e4c6a90d4a28e43698f23126a13448ffc33f1dbd1e260278f0d00a23c946bf8d7d0d5a1e241bb84ee8f131e24356804f1e1a01447928d7f1afa0dfc1bb86950fab12b422047898272014479284651e5a118c7948339009e3c34002805b00ba3b7c09487890faa0db49e48f1a94d70a0c8ff4a398da6154451c4907867e154449644f3809e3c340288f250b02098c79686d314d60f5c48344ef89de13cc34a54578f4e1e0c0945455a3064eb2a29c2d721114e06251938087770cdc15583baa8a31b8c3778694a89f0154029820ea89b0f9c2e9541fa83e21a2a25c5490d964c8e2559322a8931ae425192c88cbf128c8ca465d8cbe17cc32e48778a8a21daa23c16b02a1465638c919523f5511635a850528871c64a20d29d0da94e5e36193278e2a4c9a408c29f05464e5a2b9c6d5102215caa1fd1b50bd20ebaa1ec3930aa550ee2dc86370ca950e68fd882d11061c72a1bc183250d50d69198400a8671c4c364943186521a52a17c5910602191aa16c6cd0d2950ae124861f058521ce439888ca85312ac29248758c4a21d43915427865e04c41ad53bd85960b1c11f93bca84b04e41ab54238d0a1c12a10c6c3073e4602a0fd1210e45507609c927ca5f3187c97c541b87e20542a0cc5cf00de0232a0bc11902361b9637886e50d294d9e0178029028a4d9aa0ac2d704a1504e19f8238a8231bf4374836d0b11503e08d81190d291dfe400877e8fdf038c058876d0fde11fc21b540d8c7e0bdaa00d4010ea1502e0b784e902a150260808128a5f7175497d85daa7cf1134206812727ce108aa03c61f0acd50160e39390a807039401c815d025a1e1c3b79205000602c2a00c78d0f6e04f412881c727ff0b3406844e78afa139c22253d981ca00e402681010ec54d1630d85d6a1cb01ac033847f03b610dc0a188010f293d5620684228f9318f439e473b8ebe1f241864309a7da418c10c8309219e0c1c1fd910910da0fc439d48eb8a7a446a39dc48914ed0c26184808b010a190c436831c86134fb483183092596190c7aa853d22364fe4292911d11d6021c040817b219e0c74872864104f61cec17293d89eab4fb418492cb0d7a49c4223911720c6087432184910a7a125c88d8f55219e1a94260934522223b4c20680b327fb108c9fdc7e30ee53d5647586fd1ea94fe62ec93f7810e14929fac6c907e21ce29f9c0810a494d1607c831d051a0a2c38047b1810e4d1211dc7b10f7608a411d53f18eee4fbe91e80aea7db06ec87e53eb88ca111a9f4c64107e61cea9f3c7e30f154f760bc8524a7af05849d1519b8d921ce2184c30927ae0c048cd86030be64f729f2d15727c71f942015269836e0b12475c64522390c2683193d706160c241839269043643f42448491092e23ac89b81c31da54f86244849116214f7e37e85d8a7af49a49ef93d72336180c2f9864320c603ec0dd81b9063a0a14164423b8476164c12953dfa4d24f5c8cd86030be640c49eec1b903760b1a9ebd0cf043a086432193d7063a099c13f93d8a7b7114c3b053d9843a086c8518491092e013c89b90fd05763b4a9ebc0f901ea3b4c795848909224e529eac08b06394f4e30893d18d3e1c629e7c6cd0c7e098c2c4438984e600f4026815924090e061c4868707014f36147846b0dfa176a9e5c1610202135c0a053c98da60e629e3c5250d4a1afc34a44b7896e131c34a53c5824e1e143bc53c3823a1a529e0c03108814efe0808126a77b0a8c01a53bb8f0a1f129dcc22f04950d56144802f02260d549dbc56104951dc62b185da80cb01a4032806b04721ed43c48771276b04a400580aea75301a4032800d00224ea29d9c57d0bad4ec63b780b2a75f0dc41b28694a75b0ddc34a53ab8eda02ba9d4c0af274f4d1c09353a5845208ea9d1c103024d4e862788440a73f1e3c3c18126a73b1ed43c4539581224e529cdd23d0eed4e660949357027d4e5e1978034818f02440635395818a1ddc91e80b0a727024c057818b0f2e1da29c8c09901e2034a392d12122ae1c929c7c6910d060e1a9c6c6690ce24e2e8da9389a27a0eba9c3c28504954e163618382a70703ec8b44da182ca056c6d05207808e481a439c83d0dad206640c8872a7031ad428284d8a6ff19b41d7537d86d60d9c8ea537b821204f29bcc173069e0ea29bbc09501893bde07680e31ded) (ReplayFast.packedGroup 6 0x555623585248ac3386c70c83350ac212bc34a8353217609bc844836721620dfc7e9806701fe00a4aaa813d038e07440ed90271e1e03cc0695555805e099c12586a32aa31e3c3c1806701fe5544aa9c1271edd554613381730751553e3c787f1084d3d56a2d824a8b930ce409445618ac2386470d84af06a5158670c8e1b06aa3dbc19a837f1fa6099c07f802f0496158434a84b3023e3fec2e48177204e0724a5a45c986fe3f4c035806704ce03fc01883a90b761bf42e490b7088a42d426b851086ff099c70c8e1b06fe429c1b68371211209bc13490bb2a8e41b21bfcf551c32386c136827304f6422483690bb06fe553aa76c6ad29d9553ea76940eaa9b1bd4a074f55821e3d5408c9178aa930fe48134f55aa9242ec7aa82671c32386c1b686cd2112551c134906c9eab3d5485d954984de09eca9c4f558672043c7b7806b00ce018c13380ff0052386470d9549281e1aac35385d7010a11942358469216a42dc85981290f0e1fd47aa84791d6e06e4813853d29b2071caa2954b81a63c3aaa4c10f023219dc1b8835aaa8f046c017940f06a64edaaa2c1cf03963f4c08b8ffaa6270ca4989554382f203cc0f78224aa0303a4a805541812602c2a9fc44f086d49160ab81c9248a04fa9eed3dd0a6a42e2a9ec4c1216554d60bc8224a7bb546c0e395351ff64f747e98109036a3dbca5ac15529694f76262951b27ba54ee0dc8eb6aa73429c1b69088a7bb54d47fd8f6f0206546c26084c321664f74a9bc1eb21714f760bc8e191c360544a0793dd06e2118c85390b502be11e49f355358346546aa99c1e1266d54c604880dd0189546ea8d90b9038e14d2a96d40f02a1546e813951b1c32131426084c3096a3dbc85980ed08aa54b4a9890bd0df614943a2943328f954c6853902720960fe485895312a661d8c13d90b921761ccc37b8744aa67386470d81012a5e3f4aa98c04f009a42241bc8fd2aa5b05bca96552f86ea0df434a552d9fa60404a5ac1270f021e34a5a43ff8e7e0ffaa95c6fd0dee412aa94c4630881549e08094d8aa4b043c0ff8150aa470dac1b18694aa430a248b6551f888242d246dc8db11b20232a8ec28f0751546e70c8e1b02ba058c0ab8f6f214e3f4ca8cc4b909964eba9edc05127b5545e00d80230119545600c802101190d4e1a983490d2953fe0fb94fea76b48f49da53dd8d861b3c9ee542981020214a144843882a10ba2bbc85f108615daa89c4e30881544614785d6813f05749d1409d813a027c30654ff89ca53faa87c563085d543616b80c2aa1711fc062550983aa4dda3b1c03b0ec5541e01d816108b61d8aa82c1f92541540e048950188f202c2a36c61d28d953fe0b79336a9fb12ac27f54fb808203dc046523f88aa038c23c8091247e126aa7cc3cf0fad53de34b871885c70b8c176860ca9eb07dc99b54f3820653c619f8128a9df021c04485810bb11dc62348770a48f087c923850ca9db15841b054eb82de13940a854e9809e114c2b8875f0f7e094aa73c03d02b6013422f934aa9cb055c08481c9248a04f2a71c10329c30584093925d0a19537e276811b02a14b960bc92e527b908f613482290479537614782870acd536e25585190d4a134aa6cc21f2312049a959c4612565535e01f84572409535604a80c2a9a70fe471b54d189ae36c2a67c3fb1c3145d68ba885d0709533670c83fd1c51532e01f9204a99302848e054c78a7a3712a5ec607297953161cf8d1ca987015402b938ea983014c03882ff0639527ea4f8e28a97f181c0dc94bd85924e1c16354bb88f203a405954b9835a06e46db54b782aa52d6080813ca9671a0c348838b24a6052c83d54b18d061a440f681e707152ece2a3854917662edc2cd8bb4a93b117422a8e56a50352749408dfaa95f004411c54ad8ca61742a55c16502ba3652a54c60705621a3c34885470cf6015c1b091c106b60db409054a78f0e049aa52c0e52947024c05753878a8e15349c354a183de0bfaa3dd47b177d527e6c6833f1be138f629e8e3ca93b09d41378deaa93700fc01e8df4a93308a440f5497a9261d72a4ac7610eba1db49dac7832769524e3c1812ca92300ec01f8d90a91f03d4175831ca91b1e1c094548b86a23472a44c53d1cd1521e04c80d4a8cb1914a324e019c02388c1358e109c0309e41378e00a8cf118ca3354858a7a399aa41c53d1b2952066c984d71b0151fe0418081075151f6044808b0751211e03c8846903704fc40d850ca8f7164c5e2476b81ca024c0e480af0ed6087aa3cc78d027951de2a38549051e175c04483a89a3b151c2a6929e9a2b345468985a51a3934562ca859b1a291f2e8ab87ca9b7336f46dc833f1b0551d62a88ddaa8e7055c09f4dab80a201346d554718a8e1534144824aa8df128c294546d8636196aa35c5470a924a6c9068a02a8d320c43af54678a92152c2718444a8cb0b4439d54639cd614f46f354618b2639d21d8c88b22760ec2a2fc5470a9201dc03a85d4a8b3079c1c254119c660ff471153c99bde154471552f982f6023414592f8a75b0d8417b52f9850e0b1294fc287049529ae3508551068128e66ea8dcf067e3612501cde71c6a0ff471249359cbe399c26b8dae920f151c2a48089010e1752423c08301f603dc50147898c4a1ac48da45858d564be22c1c46514d514461d486d10a22050225fc04d097e)) (q (ReplayFast.packedGroup 6 0x409c16590b6817b051417780bd20da3dbc01d812f01fe008c00d821d096642dc23582cb204e1344046852501b603c426a8f0f2a8a4e7c4338fd3022e13a47fd90b5012a113c975950a89a3008c165816f02f63f4c853833f01fe04a43c0878d02821354a8d44b39ede0bbc0a280ff025e541c076837a843b0514011821d216e0b2ca95421d81fe3dbc093878b10461b4401884b3216611a410e85150a1e114426a90b52ab216ec217421d85de3dbc09780ff2a0e08740a244b39ede03fc093878b10461e1c368814505de04bca6b925b043b08741bdc1b9204d05167b782ef1d6e0dec25990b702c2172407f81270cee04bc018855f028a13443b184512a3d1346a8b90b701ca03748138f0f02d613442be90b48b9304bc07f844b0b0703a43b1414589aa3adc07f8f6f06f612cc85b8161024e1e043c6855f2a2e05140a08fd28abf03fc0b081270f0e0bbc097803101b6535c859855f085d12ce177812f01fe008c00d846b0de2131c85984b31fa605542c1808d0a4a036c3b1844d216a138c85c458382aa04bc0bc8583204e42d422693d8896711ac177812f01fe008c00d816f011a036c2598763089a42d427485248967045c7fd8093003611ac011816f011a01a40ae815f204e429c25980f32aae3c3c26a84e9216a10343f7437b9ede386470d837b02aa05840af8fd3216e429ca0b85c9281d0dee75b80e906f515f67e987810f1a4f2a268c0290046006c018844101a607bc9b3437b81fe3dbc177812f0052008c00d802f0062386470d87630896134422890b523c20dec9ee44d19ede0bbc07f812f0ec642dca9e844d0b0642d21bdc57d08850bbe02684d11fa50b2e23593b685830b042fd82ca817b3dbc05e8fd30ff213441bd902705de04bc07f876321cb03a4a9d47f99c32386c0b0815f216e429ca0b95470b9313acaab44d18062014402790b521120534232858108890dee2e482ef017a3f4c7b780ed06f642dc0b7846b09a10dee076815d025e03fc014853d0ec65364025837a8b933dbc05e8fd302ba0bbc09780ff0062021406d876300a242d49d090b889a33dbc05e8fd302ba0bbc09780ff1c32386ca0b87630a4a014427490b486ab012c3b142ef817a3f4c0188e191c36112c1aa90b509a242cc22b90b709d2110205ece191c360bbc85a84d12166115417790b5017a160e232837f8062544c85c40bd85de42d47b78155009a04ec09780ff0052006c05e855d06fe160c8b6817d0ec606e475b82c701ba0a7406a8f0e8b070554026812f01fe15fe06d876286ff0554026812f01fe0dfc3b144b3810253ec23c8eb686ff006c06d916d02ee0dfa05ec2ef216a11947b78155009a04ec01d812f01fe00bc1258339065e50243c087870f1a1edc90280db096645ec1ad856f0b0219f48448121027a09540e380bd0b0512ce00d80db22da00bc12584650062386470d83a70bae15f41a984b30881134623280290046006c017856323c2092c19786ad22f21a5437393b286f7071caa542ef85de0d56228844d216e0d5485942ef9ede0554026803b025e0bbc85b846b06aa42cc20684d100da1f8c1bd854f084d0dee017837b04951346011801b01b602340bc837f81da409a1bdcf6f05de42dc197846b0052008c00d802f1c32386c8f086ad0dca0d6caab944b0bad0d5623580290046006c0178e191c36158c8f0824b065e12dc37286cd0bad0bbe0aa80ff005e4f2c3c7878305de42cc2b185c904950bbe9e5878f0f060554a2b94090a9e0ce4125412f805e099c035837f1fa61344853827304f641b485d812f08ca11ac23490b5216e42cc1778f6f0ff20ce4125854f28ad0bbe1bf8fd309a2429c13d90bb025e119485a846b216e135c23490b3081a0214139906d04da42240148e191c360d541bd90b121ca3c3c06990b903de5522097c4d1214e09ec85d827320da09b4844837f1fa6019c031826701fe386470d9177022204541aa8ffb0cee15fca1682cd0d860dec2eb90b10aba075c09e87930ef6535478782ef058e008c00d80f1025e0232a2bc40d2a9e4f2a9dbc17929f545de2689177065e45e28bbc023003600bc01491e109a2429c13d90bb04e641b4136908906fe099c70c8e1b04964edc2ae9177058e0cd40d68120a85b00bc1328335285945de8bb857f27bb0cd434a5375a7ba42da989c5630bad1fe626b806b00ce50243c087870f161fe43fa88232ab614323cad457043d160e9398f0e8ac305eca8e44d19c3638642b0906d04d242241b78335005200bc00d8023006209d485d84d10b02556425886950de6160c98980ff06fe3f4c03384d52aa20502268c56120da09a4844836f04ea42ec19a8e191c361344379937489a342d42b0906d04d242241b7827521760cd41bf8fd300d6019c13380ff0052008c00d802f1c32386c268817b08d6555c26a84b102821a543c984c70ffa42cc206843b0ade175c989951c89a342d42b0906d04d242241b7833506fe3f4c035806701fe00a4011801b005e386470d90b709ae05043c787930f2a1e0c3f887fd1046478428686952ab642cc2689552aab701ac20684370906108a2b0c37f1fa6019c07f80310ac21b341b786c30d9e422413790bb2aae42dcaac90b509ae05043c787830fe2556c19c835102523dbaaadc06b04ce00bc125854f0ac642cc2068426aab31194222555782f6) (q (ReplayFast.packedGroup 6 0x8fc1185553832255461959144aa9f0a84161487390e61e2290bc63f279e098c2c89216aa9b18ec14e83130c3a0bdc1b082c2aa5721e42f4952aaa970a7430e860c8a5f060c8f587270bd2179c335852eaa93447c9e7954788ca1102944c47125114ad695a91b4aa8b4f4490c87d6a97f17d4a5f45778a8a15daa0cc5cd28314f1e2a493c6a18b1c5486251498a8a4522259d467096553a613794e8a98301d4a6054a98bea52a2a6cc15d29b108ee13d823aa2030164880442988aa10a2945c6112515491608492448a1f09bc28740bd81c602f2a16d159285938663588e188dd3042437453d982ae4f629fcc46b27f14e362f2938caa371b1ca8d551382b6544a9f9c15f27e553ce0af94f28de3038c378550b81c6542aa81c0e32a051dae0ab876aaa7b0574093539581ba4e52a09c27328254f7e14793dea5331acc94c531385124c4aa39c28928e554960b495248ee30a243b8550f88d2543a423c5f5108d52f62fa94bc90ef18b443b543b8c3650ea063c0dd018d3bde0778ef6a4ff1adc93f486f8d6e21ba433c15510cd219635b886490c71b1c431485d84fe217238bc6c90e2d12fe02584bea90f03c4a4347c98d8a1f2296ec6ab25b912762fb849c8af711842bd553b860e50d2a9cc3070be24f4a9dfc3e722810cbe19793bea87b1a6ca1e5435879e50d4a7c531786264c5aa9bd21f110a1c6a9d9c6bd276508861118221011954ae8ab83aeaa3f17742f1938aaa3718f43e484f10b1d482688f8263241148a61459228a7f718fc2c5456b8d5215aa989c469262510a6074847908524fec059551389ae04240a0527383e649caa7dc04d02b61d82a78c26f0aa24e92a5ac6a30acd0bce15482f3221951e60fd9272a8e7158c125545782ce1d82a0bc61d0cb14ff601f87f30ec2002421153a981ea4a82032d3a900c94fce19f812ca7bb072ca6a40a78152029c30653c38d52021a9dfc32d00691f2e19094f90f960d0a9dbc6c723f14ece39f91a4a5ab1c5496a53a18c820fcc39b539f872620ec94e9298a6eb45148b89367832a064c8e04f6181ea3d82945c3070c8d0bf604293f285eb0bf430182f485bb18a416e52798a8a188c42751838b764f3a5abcb57223e350a8bdc89323d544564408dff0ab54396198928a9c331a5c96348219e4e11fc88a46ed8c6e161a372c1012969144e0aa93be89d7460ca6f869485df13c40a8411da40a208428940878c36159a034c11d1fa6053404390b500d2022c9e0412f8d4a503a043c11d1fa6046408d8069010e022c70c8e1b025e11442268453216e42cc85d86e5098e1494275940e825f42e408e8fd3021e3dbc01d812f00a20bbc034917b211209f48368281214e045c7fd94f30f0e4814376902703d6439292dc7b704a145ee8bd8f0f005201a404180d3023a3f4c10090b8a2f704747e9917b24b6037ca9b9026a4b7071c08e8fd3022e3fec04a805105de043c7b7803b025e1d843bc950d2162080c85c517b823a3f4c08b8ffb00a20bbc0878f6f007604bc87290272a8a037c3b087790de14396034907d810e020c11242ef823a3f4c0878f6f00d2021c0458e191c3605840af90b7214e0bbca0786f50a4a139485c411d823a135483e9374823f047c9e1507d823a1354034808b0062135ca8f44e78122139a287c2d70a1d139e06e80b0823b139c0aa8f6f023a06d481344e789ce04cc7b744e7823a409c872804d09ce1e3c3c98783007604bc902806901fe117485d8289051e41b4a7890a689cf03fc0a0411d809a04bc07f803102ae41f47fd811f023a04447b7803b01da139c93c51778452094283ec04d02ae03fc0e494730f2604bc07692450a7a42dca9e803f08aa48123fcc40d089a108a034c13300d11fbe231808c8de30254a8544e78896117422790bb09ce42d2374c03901da055c0e4804d0afb51e43a844e79c32386c22a845b216642dc26384e70d290dee1b78694817b0764a8540698afa1bc40b586e9017a42ec1bd90b708be01a47b7812f01fe008c00d8763024e014402580030f0e42d4787876f01e6023423090b32a0254ea378c6e90afa02f485d837b216e117c0348f6f025e03fc813853d0de242cc83e87630da6013ca9c46f188be04bc07f876300a242d485c84f125651bb606f80e51e1e15fc75b46e981b615f4011801b0dd202340b5902701be03947878eb70afe42e2374c08901b615f4014814b01a63c3c06f8225204d17260f582248aff08049c8457d817a42ec1bd90b708be01a47b7812f01fe3f4c0268763217203b407480e3204e3adc787837f83de4e421bdc37b216a118c1bf455fa40a1eac10f437b817a42ec229805106f6409c0348f6f025e03fc07687628a1f15c412a44d18dda1b84a07437b80d202f485d8f6f06f63f4c02690e508ba04bc07f87628967118c0bc84e309650dee0bc80311c32386c08d811906f642d423184e909674f1c222437b817a42ec22e817900d23dbc09780ff0046006c028837b2166119c2bf808c86f7014408b8ffb08ba00ec09781b91d6e051604980e924ae5402034cf6f02a601a40aa816102be3f4c85b90a7022e3fec0a28eb701260dec85984b3216a12de206821c8967386470d846309d20bbcaa6852486f7046470c8e1b08ce12dc177c6e909d6149210ec47927fa54020a2cf6f02ba0dea05ecf6f0046051405e815d02c2) (ReplayFast.packedGroup 6 0x257461186972cd62fe45f58c0516cf4954b2c495d92ba308439f95e092bb1844b3a495b92b625749e9883b16cd59d6b358bf917d63014b39c4a328712d9e5b38811183559c63588722acd730945ed9671184e59ac31c95daace32fac8e68c048acf1aa42b3566f860e1012b36d1212be559ae6108c1109122faab34c4ab0a3213e2b33c6bd0e7952661349498accb02440615663809e4812b30c467008e014c07a9228acbf08a4a7450db87f6436a092c161020604923b3c70f244a128c3b3479d802e1e740c4565d8d5a0d7ab2dc3c725c304e435692e0acb3128c8fd56578b225956aab86791075594e92b94a4ac9721343ee4811879604e496e964b22ca10b4408565182021d8aa15c29d06260f2ca15564f88e22162b26d29d107514be1ef852eac1f151cb0751f18e2a47c205ec0950179579636395e4832f181c0cb46138c22184a9efc46b27bd500602794008a23056c288564b8c3e0f2c09c92dd04920b248b2842d016e0cbab24c15d0ec5575605295788bdb1b14aea43b5905220bc927921f0bda0ed2b23d1c710a91376028804d09b959162dc8568a73304049cc5643852e0eba957d2af0e3559062898f8eac7f117c279563d8cf21c62b1dc313282d58e62c89416ac6f104c2175321a276471c99056358d52516aa50c1f1294148c630e92309037056c40d5321a64214b2adac6192b6958ce2a186172c631c44319829710b1585eb0b87daac5f20f49c6562d8912124461b562589222dba680cd012c49209e2bd84fa8a5f209c89e852eac5747643188cb4ac530a7431d831305ed589e90f88930fbe20b425191b50bce14b2b12c6312369588e3199622855f0abc15c860cac4718c4592458b8c6e162a986c0c126195886a8f92b4ac3f0a5c443c887075d58762428c96ac3755145475619853e51cab0bc7cd06815856ab9858eac27184438c52ed8a864bb441d561180aa014c1035351a6a221fa981c87f10f2493c8f6930284bf0a9412f484f852e213ab07c5490ba239d21f0c3e12369583619086b127170f7431982972715582e05d82fe909f18d4237884eab6711ccad947398d9214d439c56098c060b1a8a8c61b22a1581e30e82c4a87f44848ab943eac0b1874163535587ba4d52689c5a51a25580e19092ed27a1580636495f4abff029c0e255f9abf22dd2afec22f0d2956461999590a2730f4c89c55fba1f643fc36990d4abf32eac2428b84abeb1ce4afa873cabef0114021835eabeb18e43a5555b82d2556aaf9c3d726a955361f6954c8ceb1c3433a55df90d61c4489d95deabe31b348ea55ef84fa0992af5c6332bd557b631286112569340668091faa71b1f6caf64675a71a19d4927921f2bdb2234a1f538d8bda4e32af3d5e718320f5c58455eb8c622c82af4d5370fad47c631d91f0aa9718ecaa555e787a60f3c5a453d5810a4f52af2c5310e71578e1c99538906f1c6c41b8402abc31b241f891f8abbf56f442f543787a250da8efc6c70a62477aaeec3f10ba5576e1f885310ba5568608081552b41576609d84daabaf0a849df4135865204d41ce835aabab18f42c35577860e55daae9c3cf07264f94a7c52f78d8e190497b55cf872654ea97bc5312b9d0fae1f592f6a3630fac8d855d18c82573e1f9873c8aef18b421a8576841b0fc40a78531041957361e883cf1509572e1949282ab930c0435552398a8a18b42398858a38b16e49e741998d9e48e20cbc68306620f948e2819924a6065c8e055c782da482aae2c5850ca61aaa97bc19125ed570e13c855eab83455cade55bf9682098c682528387964a0aadec5ed0ce20eba3b4c74d0ed150be09d824d0715097e12f942e8d4f1b0c353839f0e0956ee3f8880a884b154421254238cfa508aadcc45d0ec11afe35f8586ab6f19fc3438704ab6b11bc42c55b38c6a2162accd37702c65662ad8c05700b2163aad7c60b058956b618386292b2a4d8c0e584048f331e3c3cc8188ab5705fc9a155a984560e1aad3c22b04c915d63598574ab4b0f9c96755a387ce4cca925d24b043d56869ac813cab3f306c2c28b668f2b040c0ae8794a313462410f559d8b36566e35986d6a6530cc41f39329289955a61f39568ab33117497555858a8a56123a9c7bf0ea5565e1f6933aa35b0fb48d65595879e0a5c1d95593a43a21daa6ec5450c5a2162355c3cb0d564b742c2824922ca4a0ca6e8469058202e48be5591866a00d2ac7c6cd0b1917be2f783b2ab1b098c1c1558b8d9a098c1c35563a79e558c88f558987fa411a2f5c5eb249d561e1e790b0ab0b1aec927432d8b221612118c32d0461560e31e86c50b1108c614f8230ab03011402082c0aaff19041f785d2aafb1ea410f46138c26183c6385311823e066a8b2c6ab26210fa61f491649e2f030478b557b834a0b22abcc41508e94b3e1e292ceaaef18a432355758d7e1622872c3e321c955ce02c843f006955c61408264a81b098ca06533b8d9a4ceaab7c59b1a6955b602a8053041947de17b91f705fd55ae01680d2a327464c1325569a282180c2e95567a89a180c8f251f587b247d2ab2c2a707d20f0a953c3d923d546fe8df84a3254e222aab1c28f08ca176aab0c61d0cb520fe31b8659107e4752aafc16d02a1557613186cd279e0e0c2c8838d0dad50be31f82f7285e1622aadc10f02a1555e30a869d0ab14a2e314928a8463))))) (q (q (q (ReplayFast.packedGroup 6 0x350499594430bd216549c45443a65653149f4c6070bea48b29c4c6070bea4e2468e922ca7130e7c9aec7432c1d4cae2a38d390a9235049959351873e17a42ca85d11c814cae30385f51a3a0b0a990c11729914b7e38085e90b2a39d2931c6830a8e152433d85d105061c0c909c46b0ba947ce2fe860704ae0be2699c63b1a652f0e5e68bbb0b2a2f0a576caf315e2166c57642ada3e63e4415651cb8c22472a8f9cf91032e2f12130c03304c2110a5e2c4ab17893e4603d8043008e3e441f291f30502554ca6d83a8855b3e441f291f305021b3c1989253029e554c0c8947d28fe55941e18221055a035410351d1a6a21c628d1c5190dfd4536ac8914ca2b7128c9684d498b9a173c0464d478d2e510a69bc59122a134b688b847f1e5534ae47180c11169349603980772766149468fc6c7095613fa4a2c9451291341e9088bda99c71acc8ad4cd78c6259c24a2c9570906251265cc63d0d8a56c235fc5bd0d7d31ee022952089ff015402c84fe9853271c4e18034978b1a949ae4b5187f643c23f7c0590fdd17a62f48d0695df0934b054a5588e621549318b448bdf05b4a7a45e98bd22f146a3874b0bde31ec43c91ed22ae3194614932b29f22bbc5a88a5527d1319615083c9277d17be6a485ef19ae0f4c614466f8e1e50e433795b294af128cac245ef9a9231948d58c7a8bd30f2c2f4817f2aa230a40c18aef0bde351c3a58c7b21fa21e48f6912118ca352452ac53119c6596465c45ef8bd205fcaa88c2907a60f3c3a585ef1a9117a62f48d468bdf21b45a845e994aa295c2f4852b105a220c41d88111a6d17a62398cb885bf17bc8b342d985be17a416c48538c66214a68bc38303ea0e1a63dcc7b0e3933ce34f923a98f7186463d4cd799ae0f5c5a84cd787b2465c5774c65a2c232e21dbc4a32c4e4c841db888b0bd246d260ad1d9235221ba5d6c7cd2719221e190869f110d2d1635d91a286bf33cc1af8d2a95cb0f3c861435f90f60d7c6324a1d8e221c6444088792b824dda338c5430c2a474441d46698cde198c33486710bbd0d7e2389617105a0d7c60a8a1d24262b9250ecb450d3e1a745d68a1d1a2d2d1630c835f182a1c6443c91571a3e19cc2518cd70a621b1c97b95f5168a0f34b214d1f88e2585c4168526994f53e4b259576943f15242a385d690f75a8c696835f182a0f4c696887b0c62329a43dc87b1a4a34b41af8c1510a60a5c5a2861d062618ec3a2865a90a7214c50f86672711287e8da866110a521ee696861106be305450f8bad27a61a7c440887910f621348908b45053a1894308835f182a0f4c8ec8d1f242e0fb465392df15c9287e69686250c22287c194969f11022134ab1861f0b0a1644ae48646aac7184469686430e825a7c43c912106521ab431283cb1a2e1a741af8c1507a65a147228e4310f6476435c8b451a3e335cab1911f09de562ab4fca1d2d41585e69588832c2e349441d8d1727a62eb450eca1f143a2042b0bcd2b0fbe220c1af8c152d3e20ec68b96a5168a50ac5d683210d3e0ebc1e996171a595a961af8c1511061f7c1e796430cce1c64b51c61918c95a7e1af8c15052e2d14441969f175a50acb50c83b1a2d5a7e2f1888327a15a764168891105e487cb3f561786be3054abf8c6519e61864944923b0306335c2988ae4866f0c843eb869f2c2d0aae19b82ab07855a6e78e903f039e3f82b4ccfe3039e3c7a8d1c62d2345596e35b92c6abaf1ae4964435f9a560a848d98ae506620f2487295d707822d14696817f0c6633cc3ad92a6832755440ca819323820f14967832b0d5a1c54b2d813906be08fc8f095228137026c01a56978ce619ac332962187a654aea8f96212a561c62b4ac8790e315a4e356804500860d72355c61f0d555a463c2874f00b604a2a4cc04f29314cae0c1932aa31f128c0c1852ca2bf19cc296479f830611cc8af879f238e44ec2968673231d15ce35a84350c5a15ca8dcc6b523715a3e2328442a62f187498b484f8e22213ab46d58b07e95a2e864855120e1417606b8efe9e4f41749ad8f26ad13164421885ecad0f1654432568587a64ad22b9c5950ae559d61269674acdb59b443c43e18c660f8295ed1ed25795a0e1319628ad03120c62e4b31a79e2cc2962c6b1258959fe1e9937eacfb18cc1eb91eaacf746ac8f5537fa3d61c9c2f4937ea85f50bc26f5377852e56ca995c5290ce64caa9b1c08904491fb63f69074a6b304040aa93588f671ecc3e952eb8c4a47aa8d3c7b12441169e18386290e16183c2a183cf052e20ec4408879110a4644426885922ae1d648d393632aee5654200840504de038c23e85a726ee058c9755679ab2a4864a7b567788ca0a242ed532d91064cb2ac6c67f0cee5632328c6510c1959d618091a69a67187469954438d6618442cd9442acd718c43914c2188e63082b00c881109a4a2aa34c639262116d6a3485b4a663118c2225235836a134a608c6190cd6198491a921a97d746dc9988727105a19ac90d4bdb97d630442418bdaa623186c2e38654a457187491540a7814e4c42acfd3470a25309e08b8c258142066a611c3930d361b5a610c631237d306e282912697f31ae48fe495d8d861c124adcc2517b618644ae88791076256c38c912b1836308434f8c230b8e567a4aec95d184e59ac5fc9121230a2faa4aec95d184930161f8960092bb) (ReplayFast.packedGroup 6 0x152c9de80b5228d16de2fa85fd0b6d15062c885f5023a17f42a086588b6f1d1432b4541823a16442fa85fd0caa1d14180838d0a82047434785f50cf621242db8047008601bc37d84d290931a0c3488547148a494c1e685f18be220ea2dbc39f298a04742c886d105160c041c686430a8e2bb4042844b062645649408d3517762d342db94351092307c3d7819715d645a46e793a51ba134d6145811d0a8216441cf8a5d0df60c4c8ac838d0bfa181434885f50c2a1a749ba8b57823a0c4c1808b5717623064a1a8b4896af0c0434186911a6a1c6444287590812100471e8219290a0f3415d8aa1035e2d5c1c54d35823a0c4c18086830d221c6444287590812100471e8219290a0f341e782bb035e0e2c5428b57840252ca576c11d0636377252ec5fd0bea19522a0c591023a17f42fa85410ca9290e34186910a9215341c2885d271d150608e85910a8e34f42a48d450b2a35342a08bcf14de29b41e58174908f51d46e741758d4e0e7c33d86830d2215242a6835b06b205d44238285056e0c4c52e831b04ca043c04683830a3a5494ac5955a908f1a4433d835b1a822d5ca13859d8362067483d45418a8e34f42a48d450b2a35342c886070bea0ce42a08847071a34741d186fb058634bc536811d0602290c91081970b3a30ba521ce3d1bad211e4238339270e527c69786830d2215242a68a431c52375c10c94d31c7e2bd442e906694870ce40d894bc908f04742fe85f50cb11d9e53083868a83151c69e86a10a9235142ca8d4d0cf616445368a6f0d0617f430286910a8217d4423870526ea30bc1908c851a22146467586bb0ecd241e34186070d2217d4162888706260c641c383f526a2052c0ff907a910f181c2fa82c506260c648ac4847823a221c0e18846910f29b45378886908f0ce468e838d0c0e17d461782c506021676189943516b1165e10094ea861758f42ab411d8e8e047211dc07f00ee1a0c34786910d1219ec0da81a321ad047611d86830d1e1a4434485470a9219ec2ce945f0ba2241c94d86fd1a7601fc08e9463044a39c40d181eb03de06e40da90d6823b08ec2a485470b3a1744a62929b08d2526c232844b073e1b4437e85910b2e181c2fa8d1b145a348c5d8860f0c4639ac6fe8e63046e34bc9e98e4311022134323830106160b1408e81b71bcd04760b283fb023a393426b83691b6516762cb85470a92167468d94611a45167611d85971cea2bb480c85970a92151c8f98d350b3a2bb41cf8a45148253146fe8275108e14846ee48478a8e290c06d88471bce086c24891370172359a8f9caed298a37f42a884c11cb108ee34186910a8e152433d823b0ba2241c69d87470e06498c2358383070e2984a354d439bfa38d419f8d9a83c71a0c34786910d1219ec0f481e321ad34ee2a38549010a020c2ea4bc38a92152cb474aed8a922bb2575cd1b04322baa5abc17901e61a0c348822503da5162576caed0b4a164c6a14aed8a8e1524ab78d3a8e871914712423b8d0619ec9c48b570c0e17d43a18bc304760b0c0d98a0284772d5c3a18bc323e6530c021810f2382181c2fa823b016e06cc164423b8a921d0c2cb8e7516ae2f0c8f994c326ba053c5768043021e47040478e351bfa390c6f382bb042a0fe46b38e4d015e0de43b6823b1c254d7608780431c6a556c9ae94cd1c86379c15d83f91c9a5494ac5c1f520f553360f081e720f60aec721535d9c6a280c71281e907ee39328f9c6830c0e1a442fa85490a9a0e149c7885d058606f41624bc38d2219ec1ae85470a9239d46fe8e351b360cfc5e14b578d061a4434485470a92153433d935d04960d840458383070e47cc08b814d02964404a668743228a0fd473a8e351c26398c1668b56a3e70114a6191c1016e0114a6191c10a9a151c9ae86830d220d841c383830496022c9c385490a9652f48f9907b03fe53343a1958b059a110c73a8e351c26398c5abcbc3072615c45ab558b8bfa181434885f52ac74dd41fa54cd8d0619ec9c4c7470e0147ce348868307060ee40508d1723e60fd29aec3cb0e8e390a9a8c6830d2215242a682650706345c1fa4a5d8d06181c34885f50a92153452e532b8d061a4417582e707054b7e087907a9c6f1a4433d83cb06b6181c2fa82c703623506a668dd695e337943228dd28b2f297c2cb8c2b14c6221e2fe86050d2217d49ba45978a8e152434186910cf6165c3a388870ba2241c931870307060e1c23585d528d6020c530c1e9044929768ba938e910f151c69c85491a821a0c33d92de8b2f151c69c85491a82165c44393511791221e1c68d4b0672165ca5e8a6314be1a3c348854d0a9602dc01a81ad1b7e221c0df8121075a0da471b48878a8e34e430a83210d421a3c3488a5d0686048c443812107a2052c5784a5d8a8e34e430a87cd10fe1c622cbd32b26ba0e7ca6283a30a8e34e42a48d412712165c2cc8bc906424d7415d838d14ba29846a586150b221a840dd81af0e32474443f87cd14d654842608747203154866ed8d5d1b8203940ae9652a7132f2415d828b071a298c52f868f0cf64e24046844b2a4211a423581c109a554862a38d390d420c841c68d4b0c2a29745308d651bf608dc0dd8de523a253260ae80e50ec2510e902876d0f0e02bc005953ca7130c04188943516a54d762a38d390a9235042f4859526b94cae2a38d390a92)) (q (ReplayFast.packedGroup 6 0x8f466f82291bea347472dc34d1c75337ea0a82511aea0b3410080d6847b09ac1378e1f047a395a4fbc16d00aa151c2a4808513ee09a4135826f1bea387c72b8cdf253527de06d8085009e151c2a4875d13ee395ca8886fd08b6394a3d6ce09009e1e3c01d86830d2236a41c58155020252dc0a084d50f5a387c1358e5520ce398c0e38e5b044a35d40e78ddaa0cf0554080814109aa1a0c34886890a9219ec044817b2202394c9e58e509cc71a0c34886890a9219ec04280db2202419c3ae4e5b838e08946ed81c928f237023d6c1c70f5a35d43d9c2eb21bd1eb60e381cf2706376a3b3c28b06ce45641b682e71c8e36a46ba81db296d1756027826f0eb91676027804d1c120db46d4423d8a8e152472c86f92959054e07d838d049a054c72d8e570da6394c0bc86830d221d9a0a9c1531bea08a41368e6307321ecc11c415382a60b34136804f050a0adc9c38d5d06720e643e98e59007203ec18e8653293a03a49024153847a17540a9816302b2376c6d48055021e16740f392208bab1eb42ea826d009e445415b8d5d00721d743a8923d0f6e094400680aea22b013c6fa949b04524a4a2eac5470a92112c72c85d52939419e2278e5093ef112c4fb8453203334d4728423d871a08f43e8c6910cf60ad41ad9386847b36440af949104da09340278df504520cfc12887b90f6e1ebc3e8823d07321eb472d87510b56395a731c339270e37d419f90189cb71b442a38549295a396271ec44b073652723d6c26d1c7a37d41148e5b1c3e496c7318ddb0f5a38f46fa8229282640666c88e6b836638ea731c0e51c760aec6ae4e3d9c7a387c72dc0eb01ce39366ed8e3f9aba06dc71d4e3d856a38ea2eac28d0ca6175271bc18f2381212630385f5109138a6a698e288b3b010c2ce45938b2a164c2f44e1380a6015c17f4db38c8e46f4b094d3bad2624ea68bc0430a9a152c050811100692d5e0ff812086b31a4433d969306b20d6c15b92de95db595c32c4aeb8d3a48ea52eca5d1bbd298622e845b1cd129766e885711bc924f649e8e74948b185434e9115107527de22c845f1ca508f66fa823d1c1124f670985711cc5150673a8e590aa237f223bc46b07370a3450f411d872650d205ac39b037e0e6c05a8477023a24f40e18540927b151c2a4828f13ed047623b839b016a04742a3854b127a0aec2a0897388d210ba49ec5fd0bea196437c865a88ef11dc2a081c3073516de347867b09a511de05a828f0d1e151c2a4867b14ba02d4347867b08ed0e6e05a8549148a16dc49e839b12e60d44575931314c12bae05a8a450b6e24f44b9834d0a8315047204a618d1e151c2a4867b14bb29842eb49f788d2175a4b9ca450b6e24f430385f507960b2249ec0b50a82047434186070d2217d468e947705920b14443828b24160c4c9bc816d1b320e2c6d883f5038e1b922dbc11d016a2914a62839f15d60e3430385f5058a0c0418985b714ba30bc5ac9435179d16de05a839f0a820474341868f0bea152437e85b700aa016449e8a53122225cc27d94f913b227dcac987dc94bb291405a839f0bea181ca62811d0a820b2416288871aca37ec9408a5d0df639a4576816502c237940d98d9895db1504734845b01d238440278039016a0e34a4c91370d3e186423c8b57008e395a575c31b120d291630385f51cb6150430385470bea2bac1e29551059208cc9b38a452caa29ba575c3c92979298623584d28b6f0e8c37c941882eb0d3416340b582ea16dc6a081c30169295e359939e816b02d42db89078c0e17d41624847850609922dbc541023a211c2db4849816e0b22423c3c90d221a0c08e80b50576221c1c183cd0626290c2a4884907ea5a4c536893b14a2243c4b8814f0e161a7c3eb832113ea1f6c52b8a0e834309fc8ac4175823a15242a6817514c206822dbce410ca6390a0d0c175148602d4a61811d0d0617f430286070d2217d41c181e9034216dc1fa82b126e916de08e831302e9068652181e9298606dc0d0912d07ea1fa448345b58bea181c16141758bea02d430382c3016a16d2098c6152a8902d608e80b502624e1ca3885b682630114a61811d0d0617f430286910bea38dc5218285062645641c18847029e558a05ac6830cf605d43829471016a0f2c33d8134816b0474341867b02ea1c0c38286530b9a51c402294c30d220f2c1ad8131016905d602294c3023a17f42fa8aeb0cb24e1c15a817495d70114a6186830bfa17d433d85cd0b9e1bdca36865b011a385452147678ece0e0a2dac6070bea49a22a0caed15d60474341867b0b22150438286d1298617f42a385f50a961964521816f1a2e34d466f842f0b69337e022828519bd16d62fe85f50b22047432c86430a9215342da8a6184fe0c4c13245b5a7921644a4e8a430d061a441c18a610b6934d62a4854b09d21112530c0fb14c1345e34185910a8219ec57585210e09211e2a4854d10ba290ca6186830d2219ec9c382b5056e0d6c087955b2a4a345c83d45b584f6526c42381631a6a013c69d8df701da15c42da4d3b8aa208a472880ed29d134d66f585511c112bb657586830cf616442a087050a4215042a38aeb023a1a0c33d85910e0a17f42fa8659148605bc18c8aec95d704742c88aea95db0c6c9174aeb8bfa17d43a286549093530c341869106260c6415d9159120e0e0a05ad1c10bea) (ReplayFast.packedGroup 6 0x367c07f94009a6b2bc4092890695e33614578816109823782578caf101de374c15d8dd695e337940928dcf04ea117457880530a9615340238099006a03fc3b18d8495e3151c2a580511bbe118421741259bca04946ea86830cf613046f087050da62bc426687d095e317f42fa8af10cb217a2092cde508ba151c2a582871a3a522c19c834d1b0a00ec2608de102c234d415b842f1ba61184a5c80ef04f2377c02881249a6b00ec22e86070bea355416380e9276a175471f8dd0831b014c3478691044a06340f38120948b1524a3d8bb28c0b079caad45c98a8e152c217439b8bfa151c2fa85490ba20e6c32d41058192041452280c90a9215ec30280bb0a8e152c0dc842f0476021404485c89a2b05549cc418d831a0892656c139049529162a4857b08fe377a082c0c90a920414522857b1bbd06360c68e36948b03240da81b90f5e364c07185470a96357c048842f08ce39740b081a31b864d249d1477d82aa59422ccc7bf0ef9041e2289456820b10c402580c90d061a3c2a3854901c6113c68a84c11bc2345c6f284cd020a36146cf84fb02c2135cb288c8b0b323232082cd15019210c468b8de50982378434185470a9219ec0828cad14ba0db46ea87050da632ba082c0c9086234542668d850982345c6f28de11a9e038c02586830a9219ec0828cb514ba165465e836d0e0904160b0803b089e1a7441d8a4510fe09d4a83806d0026041c082880108725614a9f4d178a8e152c4b94d15819202ec07186070a8e17d42a581b9037610bc044823b058e48840e381eb1ac60244057939b2a15337e13a876296af1ccc29c481f8c2a1a748ed47af8a9215ea3a1c7431ce91e4626b881a8c0b11fc72f430b8d3a1854185415382d654ca04dc055022e026a091c4631a6903260648d911caa181426a81231ca6054c2788e5108a206a40da81bf1b82376c6ae8165294a1db4926853d0a191d9e3b3835e8c0b03246c886052ab6054e6d480c91b2206a40da8dc11bb6054c3c846059caa03246c880430c0a181c3d7805502d2043ca7a8201238202ac0de8e3a8f5f36a440f87af1b81207e72a80c91b22010c34186910222063c0fe925323811ebe0648d911cd6071c6ed879182ae04240648d91037e3574a5287910ed9054e0648d910392073c6e081531ae91d9e2a385491a29165e087859686b704e4a5e415380a6345a091c0c9098a3642064c153019238ac091827704e6387c3e88df482a70324715815f02a636a408087671aba1ebc094835b01de290c70f47af819238ac19f8df5057e38ea3b3c1531b5204040648e2b02be151c074835b02520ce419f8df506c24e3a1adc101009a0324715815f007615242a587810f0e1e34902844b089e394422284d50281054e0648e2b02be00ec5ab87670f0e054c40f8d7500961d743d7835b1bea0cfca578128813715342a5804101350d6e0a98b57019238ac0af881f1aea1d9c3c381230d2219ec66f833906b604a408181af1b81337e06481230fa2387c0258e2b02be00ec2a3836128e23824a328e56903f054c3b3878716ae01540648e2b02be00ec2a38cdf1c3e207c6fa804526423704081812906720d84a388e3b1c12395c15f85d51aba48f42ce481f8ece1e1c0a98b57019238ac0af803b067e04a40028011103d337e0648e2b02461f446fa94f31b8207cc99593a882a70324715815f01b603bc07180e901da387c6ba8d5d1bb6054c04c81e71c120b9c06847678ece337a723c27f1c7f0b9c8ac4cdf96ae0324715815f00761a0c2fe85f50cf64814028804f009639447048d7519be022c231846522b2394c72b870505ce1b4c70f86590c8a17a266fc03b16ae0324715815f240a014472885490a96110a5abc44b08b6113c80c8e5293ef21ac36a47b985d654122cec0e7294508f63c1809e8193048c01d868f0d2215342a580c91c12013c3b389f71c3e09ac66f8ddb02ba0fec72387b9059a0b446ba8053047a167402080f1013200d45ab80d08b3b08f466f80c91c1227dc70f826b009e167401d9520847b27dc70f80c91c1200ec027823d0ece09ac66f8ddb02ba0fec72387b905a235d402982cd0f0615342a59505014201e401a80ff2a791ee63dc859d0e751ee63dc8e5899bf08f43b3923d1c7e528c66f4bc3812202ba4fbc9f71aea2f0c6ae8091047a1d9c9f749f793ee2f0e15d8e3a93ef00ec0648e090ece2f0c6fa82690b3a013c4fb8e3b035e54825e1c053047a48f40228d1d056e0ce46ae93b5294605546e093211b5127de0dd8e3a8ecf03a40768e4c819316741409159019203bc0718e1f05ce35d22cec44b13ed0326064836d1b520554140915906ce391c2ce803b0bfa181c90287930ecd03261409159059a0d9c723836d1b52398c3c9877b1cb6387c1738d7503b659940648d5d08fe0adc7288df5178609d472b4e5b8a8e09c46fa8e5b06c11d9e3b394b705f607440eb8e551bb637040799478847b1e3c11e8e6386da0d9c6d48e47296e07440eb8ddb19bf068c6e049f78a8e152422d949d1ca61bf4a8847b98a8e152432186451cae1be42e847ad83ce089211ece090f5a08f472a425583e64a8211ec3691c8e1ee434786910d12151c2a4854b047a019c0ae81611bb6394c25981eb29d6394401482551cae1bf4235951084ab143c2b88d7504aa03cc9ff423d86d2391c3dc803b13ee))) (q (q (ReplayFast.packedGroup 6 0x294649d86ad0086011c36a86d70a020e3426986931a751e9e46087e914be27445348a6d0d2e347403e807f141e11c492f887f10f220f48f687a70d5229042ed8527279e19ac9cf8a509a3b01ec03c8045008e01f403f85910b4a15ac91747a79182274453486970086011c29384a10cd61e9a51ac045008e1aa430d856c93a32304023804329b627d4507872b1276268c912882d11064c1c53649af8a864942460c8c11a9d260e28286b50db123163f48a34918323041f983ff118a274452c84851335231646289af140e12144c148c5808e010ca6d88c512ee25f44c884a30c2250e2462c6190e3a21e48f6922513ba12444f548c19a3a2314023804329b6230435288d51a3a01140238d6f10764b6c4664d6f9a3a21e48f69225116d3586308871c9abf18649444d5d83aa3efa68ecd1d1a9f21b43f4874a9a3b011c02194db038e2ece29a957e961f3fcc9a98fb894c31a8c96d47b98d2e51123d7c09101ba4fc4b3247a7a56e134a3c8c6ad065257da3b5c05700aa1a4c342838a8c17015c029860b0c020bfa3b3c4612c6d1b4ea09939d29e517261ec83d1161d16de25c84cb0d290bae07780e31ae505d600584210b6d04160ff82eb01a10326206843680170324260800a8137039404f8089a68e5502033c10303965362031c44f2409004e22992048017032468b8105042215242a6809b0016099c0318e69002609e41378d1d1c4238341a682b704ca172498b94c50e96518a031cd4f0016026c0648a61020a151c2a5808904f209d4031842f08c2019c1b3836d02ea347415b834d299e38720bacd871be6368c6fb853d020207443c840679c020adc9404063801602241378d4f01360414031853d00cd018e0828d4f0016022413a809b04ce09e40ba806306da14f436941758c0e17d46f681751a391b4e2a4854d04ca0b341b381051c8e17246c38d571be6368c6b781d12cca453ca5b45c9856a531498b876680cf172403380631b1238046ac92811b4a347419c93b50ed61e9c6dd821f039e07446b881251c0d17261b68e0106da4a0415a8e048113353c005809b020a52246cc80891a3a0d34720412581ea1ee2044c06700c60414940836706da392c6d881d12a4d004e73482751bf1002e06484cd0da6365408294ab013604941ac80ed14c2290c6e2800b035a3582005c6d3020a032453094ab1b2a03b404d812506b2290c6e2803b1cd239749ed87a90016011c9ec821f1b5a015499083691af2074c724400b8da6032453081050a9252143d78d610016461c27884cd1b5a4f64a41400b81360e343d785c90da6358453083591cba0414064948501da151c2a5842f099a0224a5594830eba01b49ec8a43247a20043b18dad298e002c00994f501621354241953e8f5f041406480ed013629842a3854b099a52aca41842f08c20d6452181ad298d1b4e082853d01360324530812506b204140b2838d0a8e152c21784cd01121b4c3d785c90ec213cc3d484d51aba52046cb94f51b06087c0e68bb29abb0d640b2838d0b924634368875d0f0604b419c947c8f5f032453081250da6133404d8359020a06b40e187af1b192ece1b48d8e8f5f05945218dbe8da703b408245c9807600f401c8bb31aa10d664b9836d1b5504963d780c88137032453081050a8e152c2e483591aba1b4c7348d65291203b42668d99085e00ec2308e6100a213cc3ae81250f06026c04f8dc88da703241ac8d5d020a172453085470a9613343698e2f1ab6362c29e80ed007610bc2308e2d00a213cc3ae84d70f06369c04f809b1b791b4e06484cd06b23574341867b0e0a04142e48a611abe1b4c6ca8d6101da06b43b181031b89357e06485470a9619ec21784610d061c1408280511cba1b4e29e86d29487040c3b143598d06181c34885470bea15242a68267148609e413d827504de385c6f78e0304960ad43e880571c8e0d648ba4a4384ce151c2a68e3304ee09b41398e231c2237ec02b8e4704960ad43e88a4306b306a41ac4d5d9aba041407280390d0619ec38285c9019229842a4854d1abe38cc266835f1b320fe4a0883931c9604b442e87872cc638426afc0c91abe38bc6ae810501ca00e42e48a610f5e38b402893db0f52087c0e384f309aa14d47184d5f9aba1a0c33d87050192357c36984cd1b29357e6ae81050d0619ec38285c9019229843d78d5f0da71b4c1af4d5f9abe39726aec1050b9203245308549290a52246a794831aba38bc13d8d5f1cba461c27893d91b59357e13d810501ca00e402893db2885357629e81049a9f13340644d35801a09425dec28f240d2ece6ab948b1ab5291626b850c92e701440278e0a8b9305940b18e2e8b27099c8ac9280831b072c92593dc824b39a4a688e60820b049406484c1020a25cc0dc81b50b9202240458461031908ee2a48bb3148a164c2d28bbc831b29840798053008e15342a5818d044a00d40f381ef019e36ac49a91591c1e358c7338daf1cde365c137803901d2058493d4105824a041406481b90b920214044823b044a07ac6bd481b8212206a4b9cd170191049606481051ad6151c2a5897302492bc61e98bda824b13346f2845d1b0a2bc46aa80e91a6a04940af81611baa59846f04125824a373c7238dd10452013c6f28275007a011c3ae87831a9e4e8c6db4d4f9c8e374407a80530a9a152c0509321006a) (ReplayFast.packedGroup 6 0x1f403f86470032243c53683550b220074917883b10f218748ab94f9114625c21aac2b114d20d5452089bd0f4e00721aac2b114da0e4c34f8749121e20ec43f88790c3a20f48ab86d729f21ad44b889f506aa0ab418088d907aa17c21aac041008a1c1a00fc3e7289a0cc41778384803b0114023856880330114023801f0ad2191c03e807b07521e2400c801f06aa00743a48265120a28dc30a87c112ce20fe1e795448f831b241f38e6486ab1d24482863900fe15244de86c50b0e28dc41d887922ae53e44b3861d22e20f9ca268331083213c41c2401f8c8e1d2403e807b07521e2400c89050082011451a8a37107621e430e915729f2259c15087170ca60b1200cc69f0c8601f403f8393003e153c30a883b110221fc4428dff0f9a20f43ac83550b22175c36b95570aae1b74335866d0d6a08dc22b834302c21f04329883f080610241e687c9003214c44d4943913b500663a4807b00f200dc00c80d1044a3be4077804b05a61cea41fc161006e20fc02080371d6a03ac29e889d09e520fe07294c90006001405793472a791f0641d88850eb2010401b8ec5259634fc1e6840327b253247ef8051113613c487043558726007c41d887f107a4a6443c91570f9a1a7c3a4807b00f2010c02080370032011402387c101a20894932835520e63b0c86e8f831e321b7411b804b1de90d561c98043008200dc02385ad0b560d547bf8ec11e2a0574072804b012249621aac5ab0b5a0e4c02180450aa229ac7ae8f031cf60c940ae83548f831d2439588fd29f246c44ad401f808a011c3e085690f820e4c31c874900f6007400f807d00fe285441f872b04ca28c4aed84450a4a2784282908f21c520fe50a874911f601ec03c8225119a0f5410c903508061f9c89d94f907ce25623e0c07b00f201f403f87c1146a285a3e0c7490f8228d447d47c18d3e16443e08a3513c24da48dc47c1872618e4aed86430e9201ec03c80410032011c06882250f4e26f44668219206e3a8c77c80c1247d1e9e03e807f146a175a3c4c789146a28f23c4c64714ca0e4c34d87491216291c4b683cf29f21f6c41e91570fca18e494c84031446293410c88d50e5616448dc95db13e11cae3628639003e01fc2c395db0881191e323806f0562268a323c64700df1cfc30e806e8c8f0ac4515848313ad183e3ec85bd0d861cfc1ff83670e010ac630782b10e9201e4022807d0c8e0c743e090708c8f1e241588a59060e2182307c7890562296443083070f821e241588a5910c21d2403c8043008a011c03e883f063a0f5c7bc872b126e0cfc20087a70fd628f4426860f2d16191a41fc7c1107e1e24532807b00fa5604459896d078a24dc1d48393215d20fe158874900f201f418e47c185621c843a3479186424e2a158c8610f1222dc3e08a652b02187418082b10f220a8449b811d12d91f0645b87892b02187403782b10ca61f04150896c8f831e243e08861052e0f743198789064253e49c587dd0d5e1adc8c8883f149922de43086330f1222dc53283d7118a1cac49b87d711c3487c8bd48c58f1249ba45bc61d10c21e2402080450d6222cc4b682a1078a0b1449b83d72be60c041c9912291671ac4430878927160c841e5893690c31d243c4890a90a70f7468e478990a61d24021804710c222cc43c912111ca2fe44be94db132a1ac43c483e107ba22dc7c8894091672184429961310761a7c023898b25ba245a430c8610922214a43dc88b0eaa1c72430c8530c4a1c84021804710c221eca6d89dd118227ea430c74911ee214c35886972cda584a429c85310c217a434b8d3b24be21e48908cd7138521863a48853120218cc69d8043008e536c4f588c1140d214e021804511d21ab443088e9008e4b7430e8d3b0c321d2442988e112b218cc1eb869d256a1ac4395896690a734ec30c874911660f2c02392dd0e920ac4462829310a623ea474c8ef11d234ec30c871910f2291c52f48ef8d3a1a7c53048e99ade1d2451a88fb107621e489088e90e92010c02386b10d722414a6d88ee9adf0f4c30e874907ae228c4704d4f8d724b1a69dc991146a262c3a488e5107621e4890967c8d7f18dc35f4d1d852e214a530ca35125526f630d89bc91d346d431888e894bf44843a488b3263929461e58790948f187445149e787ba1f5a4dec045008e59124dcd1ab2c25266e8ab912107be4dfa462c043008a56041ab8301071a17c23f4d12323d5191e31286468f4f01140238a608e931d2451187e914b212444cd47499372011c3a4804329b61a9446286110f4e1c724dcc749008e010ca6d883b0f4f1e9c43c9121242226f44dc49d1853a485a4dec01f2a9126e63d389e70fd22fe4523498d849a1f62462c045008e4b6c462477d809a1df22b4c61b0ad1230623891be8e9301f403f89b90a9e1d243f485da8e931d244dc87a7279e26349088a5113351d264dc89d10e9216542c889bd0b2a16443d3912b10f2448466b88c08e9326e42a787a70e4201f403f87e90bb61d2402080471daa11e48894a519116283e3aa883a93a30d7c3f48995092217a24dcc045008e26e44e88a369373011402389b913a31aa496d49b98f4e262c51e912b10f2448466b89b8937b4f3c52648c1a79e26f23d3c8c11346230450787a711821fa452f89d114d229b434b8d1d08e2497c43f8879107a47b4528866b0a4d)) (q (ReplayFast.packedGroup 6 0x20f43aa883b24be584c6298c5518b234dc8dc410b8d2e1ac425a84bb097a128436c810b0e4621e49b546d9a30a325a085c80f0d2e1ac428284dd09b64b0426c87230e4e14fc2ee85e503a2055c22780ed0e321d9443f810b107a1b9409e91b90db23e543c9827b29950f865348ac507c24cf45944a6983225594af98b2894cb12849684a6187964c3a05ac3cb0e8a391405a84370a6643f252fcfe32b423e3a451c3d3236a44f494340098a320d7a002c28b050e0b02001c009000e001400188a32755296601c80e724092946026951308a249da522c15b08a22912526c1d90f5d291e07686d90daa23349694a41943a1c9c8f5882d266928f630f94b4946f139451ac1eb2ab524ce06e924b126528c62718532943b22449a08a1d1106458439391eb0cc2177438c8cbc943b224497588831462458439391eb0cc2177438c8a1d197528c644891eb1122220c2ee8a31265e1c9a518c8912c5528763e1962292770f3c50e485981ca53623ebc6672c2511f61e7847c8b83053c367966884fb09f4ad3425b84b61704af84753880a48cc3eb4669809e1d4c49d43c5878a5544150832b22ca187c124957a88fb19a414b870b0c2218a4183871d110221e44429191109a21648ab875905ba0b6cabb95951242101420080e308fa09bcacc4a2b8e1e593a23dc61908f5078e01e803f0c2a078a511d085210615c48344a198d7a1c0a50bc5c70b0928561e991b5111644ec503c7550e36199c81149fb807200f401f9081056e3b3a4fac8772352461233cc4ab229111ee01c803f08e211ea2adc615107619e401e803f03c71a742ad40198032078a4f8c0191a91088600c82208fdf00643f749eb80324532408c0191021278600c961493bb0064ac849db803255ca197c019065d275e00c94b29387006497c49bd80324ef24dac019259926a600c90c48963006425849a38032435a4cac01920f5264600c8ddc90b7006442d498b803247824c3c019238125f600c916e92ef00648b64035803200d2046c019011902a60548474832700640c94971acf6584a4b6d21503b6074c7e148a380765a42031c05100c51e7e0bb88a2820f014408346718e1619c21dbc6b9076d0f6e1ed879e92cf00f4a4c45738d3215ca4adc70f26ed247634e891c92b31a7c2a9494182aa5022155c6410555032622680c8820b03d4082493b84d245da49bc0df27b924ce06e9664826b1ab409a492f8d5a4b52495c6ad284d2496356943292430f6cad6491d8e164bb248bc70f2605244e30d95c4901b1ab4406490f8e1656d2485c69f2bd1241638795b290e71ac443949018d9a482247ec0572981007600c846b051a48da007c47927fa1db40588003001e0072031c0ed00c5155e23c855691f7418c88481d31e5523de82483f921a923be3aa913b06424f442f183ae91d30fbc320931491cb0064aa883c50d5a04e40ca9155047e478246ec6b92c41226e364814f0a3214c48f442ab86660fc4152825d11360bfa0cbc0190d4a065c8f38191272e0aac8f048d98c0e0f0a08dc38b0706046caaf48d580b201543608519237523360b281630db123160398071044922de10c805900a63bfc23f905886eb0dd434a48b384521b4a457c20302a10d76356835c914751fc112489d82da537c9d7489baafe1b24100838a912f0064ac891dc886f0ca421b48618946340221bc6cf2645019e06f8066831b037c0c640c58ef61ff4062800f086d1f0613882cf22ed1e9e206844d084d1e2622a803f01da058c3ae44eb83d613aa3a4c03901ba1d42395c393025913d636784f509f6053c29c4707886a4e02323c085010617622b4c38126360e122abc0e52a810d5622a845d221d0c9e1f7968285631b0435291a2827f187416382c10c0608cc576407f80fe41441fb903c80ff0ff486d407d807a4d2a03dc15b027d01e6248848517d101be2f0871c808f47b48ab915c808b00640469229051a1c02021c61b0b8e52d2020c01900aa49b200ec03f08f21154952401994a200744bb8019132212244c34037ac024f4a00fcf2d22160b5c852401d803a00644e184911369007600c84850906286200dc5912b05006600c82b11276007c00c8937008600740208653060200643a488dd148e244c1e789370d2e006c44b82b1127600dca7b888110fe21e44428dff107a455c3ac8a612c86100420295570aae19b41938397072a08e4af086d50f6a22bc22b82150ebd010600c874911ba291c48983cf126e1a5c00d8897006e01041818305008a53dc440887f10f237fc41e91572c8619b419386d70daa0e5c53095570aae08e422b936e808b006402189368083006449b8041008718545304041948e00643a488dd12260f3c49b86970036225c0218041006e011402394f72cf2220443f8879110a37fc41e91570eb2590c20084050cda0c9c1cb83950daa01bc7b98f5b1d0a115c11c80e526dd01be00d8019126e1b4caab8a60803b006449b801d1256593400c893700de24cc00e892b0d3a006c158893b0c721d2446e807b00f224948dc891d2bb622bc11283d504324184827406f80320ac4037893a80370ac400c893b0036007e03789328037006449b8591003a24ac158893b0c721d2446e807b00fa1b442ca83a9125e1b142f6872b115e20ec43c91570036244c8928920803701ec00d801e80330ac43a4807b00f2) (q (ReplayFast.packedGroup 6 0x12d434286930cfa0c8c6428d111a5e3514912882f243e0cf437f85bd1a961224660433d8e8e16f43e1870526fa2d64a7c9333185d0c8e35d82d5021612d425d84ab095a1a1434984a10cfa0c8c37f8591067a34142de8d0b006e55245a0433d8dfe1aec19e85bd182231e219ecc1118fe184419dd43918810c8e35d86610e8e15941918c1118f231cc3e1883b163621e48f691570a5253e40bf914517c50c8e62f8d0524be16f43ec88790e0a4df4adf915729f24ccc60642d5821612d4255832305aa333c5d286b50d76343c4198d04864733ac5e786b50d7635344198d4485ab12ac25a810b18222dfc62886b50d76320c4198c7883c71a9c1cf85911019042e25582d50eca078c08586b916e230445c7410b83c60b543b2810b097612ac250867d06460cec5c78b73067a2e6c34e883b064a21e45cf912124221c8c5ce86330fb2098c57e433d8c3215945cf887b17f10cee33e84a1095612ec08582d50eca078c19192c90d3a0cec25092bd10f212ec5bb85651ac22de219dc4a105aa4af443c933886472e5c5d08b7b10a2230443a869d0c5617a45db840f177d078e16a810b1ed612ac34984a10d3e078c407885118b6186492f930510fe21e41e691210e461794319924f167a0c849858c0883c70b547b584b5097612ac34284a10cfa078c19186b70d720cec6088c490db2311a19dccc70db23312191c69f25920c8c192833d24be21fc43c912124221c8c2f28633249e0c8419d834119f2460c59d43418aca16f49e78b36867b31542b28c58864b26e45fc43238d3e4b246218cc524be159443c8cc9224247f20f1ca6505aa20ec43c912103c62fe425583230922310a191c4a109560b5441d887923da44840f18bf90c4a486c5208981079a4a9c3948aa5032e2f4a0f1c2d514ca20ec43c9157224247b443f87cd0d3e1d9425a84bb095612b425e86850d26128433e81e30cda1ae419183250b7a1c141c68341067a0f8490d8a4107a60f245e943e1a79e0f245948bf507ae590a19ec233067a4f3c9be8b2907ae1fb219ec83b10f244848f6921b14820f341e9914317a50c9635c86b7198e486c62443239992486c62541e3907621e4890887f102a153c34f92c9123a0c840f18705071a0c9490883230e461884319833b0b0e1624218836109be0cf429b81c70dca3e247c685511ebd0cf683b833d1f150c8e41d88792242484430a869f260a247419092c910fe20543e681c3037606bc19183451a9e1884319833b0b0e10c426f86e5038e075c0e885371fe90cee59c933d17b50c961f08bf486470c9430a869f067a0cec2a88f531d0e0c8c7a3433b9d163d247ab832381ca4e4c0e6930483c724741928321064620ec4408dff03c61644b2a830b067a0cec53481c3037606bc3b483c9180d1da62de955914d63e647468f591e96014420680e52946024c3b44a6b8df23d3c29e8f8094d33e3c37c8f7a94cb1d9416a810b096a12ec2558685094219f4532835e8db315942dd86d894cb3dac5358a690aca1d1c37f85910b7629b456d8b99175229945ba4adb8d3e1c6caeb887f19e233bcac2803706422cd499e8c0094db2e4466a8cd30c4a00dc35b8a1514d929ae5358c45198647346444a6d96564cf45fb4a6b907621e4890869d0d722474af995d7166a2e6499e8321180129a65d38cd119da33cc6304a658c562302419c6a7263216f43a3476585aa042c3b284bd1065203e33086b910a2332a3b2c4bb0956128496e880f0eca1a74428d2c928923044626476589764b743b2480f9996316c67d86b90c321a7498283d907a62b64aa98c088ecb33ec63791cd195d1376ad88a4a85ab12ac08582d518ba313c26e8765105a596461f47fb864226ba26ec4ab05aa313c62e8c7d0c4a46fc2398c3e85ab1284255810b09ba0b543fd921b105a22444078bf9230a32ea407c49119c91fee2488d088db31d1c37f42d58cfa12843498685095612d47b5810b09ba12ec25e8765105a1e8490d8ccd1a1a1ae42b28cfd0a86185c36c888f111a222c3fd880f1a0618ac42882d510670f2c93e42d599fa3dac5d189af0642302c99e8b3f0c3a4ccc8a283c9079a0f940bf81a3226a2b6c29b83610432077416a901e901f150c2de87d90f861c1459f83672c624ccc60547fb821612843b2882d243611bc64f4765895622443b286d98d724aec36c4765912248446748ce1143a16f41eb8b308db3484435c87230c661b646868d030f862cfa36cc6b90e4e1c8c90888551052205436c918519791b661e686330c421a4c36c8eb126162bc236cc3cd0d721a1434984a10d7e56c421884df02761b644da92fe8db30f3499d83d3161913761af8cd919ea319c238880f105a22448df92110c4a18cc6908d270f862d1a207c5b922a1042e08584a109561b6435884b5097a1d94446888b1122205441e91c70eae203c282853f09ba1fec2078c9f243626644cf88330d321a6c638881116f920ce28291b90b36291a3fdd6592d01103e35886d1101e141426c84db089e327c42a840f08721fec3a287830a263e6a407ccf52436319a3b2d1851952461464f86b10e46179c39385050da24af4293883310d220a429f881509b6074489387452b423e6a36cc6b1199a313c90d882d112259ac649410b9ed612ac532810b188644ac43c912119ae321a085c4bb0cfa042c34b888d1116) (ReplayFast.packedGroup 6 0x3666499848909224e52674c27b19d1031e3c087870eea1dbc6cc80c69b6736cc0e581c91dad36ce79881d51db536c60b1827b08b2003a6d2d1731e9e3cc47408f571ea605646d24b4396762d0c0e981d11dc136b60b081551d3136ae7fc8fff1f4a539c7fe4da988ba113c88c4da78a2604b40b08fd69b4b09ec0074da3850a0a2c1ab4d9f8f021e1c3ba876f2a62366624284e69b2b126424a848d1869364e07680e91d4136360768d8c9b1f12442448aa29b1b03a40718e7896b32d647b64d5d9fee3c040ea8fc29a2740bc7d98cdf88ba1df25acc3f91ee12bf6080845d19bd2bc60b181571e6d1dc638981511af61b248c5468b8b36344a31ecb590b4a58b22ddcf791fb23afc57e80911e21157630886971b6513ae857903107f2430a033cf1120623de403390008487331c1cf824288873aac7ac8afd1f85094623484130ece16ec22142438ee212bc34786850d261a2c6638d8d04a204e43568643016a35740bb81bb2cba21b431e85d10c8e1574121916923260fc460284eb071518f625586850c7a4b2c57885349abb1dc425d82510c86357496e85d09abb1dc46638d8d04a2190c1e580b51a7e18f43428693027259746c78d5d0aba59dc1b3858e9abb1a3c345809d2bfd1dc61948771198e363412884c11b251dc612881390c864bcc3b883291ab9364e0bd846b0a4a190c9e693df0d5a512c2fb856d069a39126c8cf851fbe3b1468e8f1a843b444488b8f2b1da6103410e4d8f997208fc4c54d8d8c86094466386f90e9534060ae8d009b0f3b647a081cf1e5d35d6154910d05f135ce321874a8fdb190c9f087ed162d32be37b874a84a30c0409c8d751ae21d946b9864506723b546578f9e844f089c12842d58d5a4bcc16a86949b07190c69e4d7b8e26506c397940e9af314f44194d758c8a331c0d786431ade43fa6b9cd710386191487f4d71998e190c6b7c39f0e9530960fd8c249a13015c6844d61827235761e5965c9a9b04b44a081611fd5352e3568e77275d0506080814080cb09c4032877c9a9305748c4812c81ab574406a4d4585a61eba69ec6fb0e9534ee7f681cf1e5934de22f877c9a3b024457e4d09865e00d4115965c9a0305840aa8fbc99f3055c0b28f3c99e708c405b898a802701440094ceb9d1e3a9c674c4590ef9338632189250e8d29863498a6089a313440a847898f061e22657c0e7195d332e194930e998f0ca453048dd81262bf21bec1e90d5a10dc1be88dc995f528c081876d0f0a04aa617cf570efa3f0260dc86726ae144a274c46309d2301e0b7852497f30c3ca43414588aa051225bc455096d2fb604984b68eff1ccc3a240c988fe1bc43bf80c8979f2f3c5f6827904d642425f6cbcf210e09bc8564bcf84da09ec13b908a976f424c13590ae975309bc13d901a974f4084136903a843b1154048821c96ef09ecadc4b598bd212442448c3c96873ea47f981cf1ddd2cee59d81d9039a075c7714b3b961e072c0e48ee686eb13841ba4851967221440e48ee896733fd44288efe9663055c0aa8f4c961b07b49ad4afdab3e02ba526c2d714992bd60af876295e31cd40f8873695db09cc13b907095bb11540074adb89464a44b2c4a6d8e7e51a2535c6ad0a921b34a184a69ac7221da532c69f239d284e14e89b98a8e187c306491d879e487cb2149178d721c9a472c45b1035210e014814b01a1200601d94948ee703cc0f7956b0881158e0b2924688731134206847f2a0610e4400877285d308ac17484690ac6210c15748dda81e511a460c70b2c0521ee190869f11b91d4e1e7875290eb291c29f485183963572419c45b0a29203e07a808c8ff7015402b83808507015c141808c8fdb2d0c2428b208fb301e45f68c1280f301e43b4cbd709122f423b2d0010c8a4032394c5fb0be6384a391cfad039e3bc236cc55108b24db233ec4712c6518862f086650a4d179650e882d2435177e2c885298d62308a26fd3e5250d0f868ff8f08867b0c841d7433ba24e1b5c22f827909e50b56210800a854f449c96b928684a710ac29084d283c721e438e410b8c7e0a9c1f18263268647dc05082fe802b005412940b5867a078c085833b190a489441482d5097602d41f092dd179d0f8641e8d2f09be159429440b5867a078c085833b190a489441483e1185e0b547b584a11a7a02d43fd8bce816b042c25e83cb24fa02d219dc1e307c20cf416a810b097612842ef834118e61854085833d03c612841a0833a8bbf4b741a08be316fe1a7c19085e483c7042c7b582d5067a34441f08c0d19ee317c30c871d10fe21e48ab85df174a12d425d84bd0d264b7467f81e30e8a343c28283cb21f5177e41e869309421a7c19094f9123a177cac28b4119fe0f34682955d2306343a2f2c9170e3514a62488d4a87c30cf408583e11a5e31a467b8619244a20b4441871d1a5d0f8608584ab0d2617941f089a7136a47942948ab08bcb042c2558693142626d48f2852915b90f8619e810b244a20b444183e1267229ba1f0c33d244a20a441e82d5021612ac34983e111ca2f3c26f819715ea14a629b8219228a0f240d19044832f0f940cb44df983635321f0c33d06834894416888326710cf6255810b199e314467584a106474ce443c91ed24350b5616a84ab021631446678c1119d50b5608586b505aa343c6418c111a990b5635d82d50216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda48cd42d5872a0fe431e90c3009e0de4846425381e605ac3d640af8486031c09c80af04a6068c0dc8f791fb23afc80080e911b9094e05780c70002090c09c833904a6364c86690311ef23f6422d853d020253846a484d5038e14d48674253815e031c000824302720ce40d690cd20623de4800853d01da0bb43ca40af8c861d1c321874b027202bc0dd927c815f190c3a586bd0da21c4c03380c70002090c09c833904a60b540578d93068e369c3c3878b0ede208c68082e2868f3d347a181c91e690b8e17183472a821244419902b03923f5a1a3cea103923a4a171cffd1af23fba16ac7130d7a04e405783390486031c00081390da2019c1298d9306fa369c3c588230f0e1dbc0e283570df20d341a38dab05aa12ec171954108822cc41d242e39b260df46d682e286af1b446c9837d1b4e1e2c41187870ede0dec17183572a820e962488d49106640aa1becf750c123d321abcffd0d163fba171cd931d420b8c6a4425380a604e40e180f101320d5c1d383a5011a094c25684af1a1233ca129c1390d5a0b54129832e86af04e4356930f06ae05f43828693048a481c97940678b1a10ac03381a30372031c000824302720ce48668e271ef2389478890011d7e05840968d9f03b20df4861458d8856019c0d180c704861634788900103aa3f622c6c42b00ce06e40638001048604e419c8f791e223afc6cf8da6888311e47ea442b80ce190c3a581bb283910568188f11039e3f62176d03103923f6215ec1cf0dc9019e00081390486031c03386431ade0af2171c68b09223dd47fe809b1d750af63568001027216c412180c7000204e415e806780ce06bc85e4067a19a40c429e8066857b108400584bb19c10abe4b68f2120a2073c7f240f58b5243fa063ccc70516000409c8643018e068c07d817727060c7407a8053101e079c06782e70462262c979842b006a0cbc09040f58c86331c14580c701f60c749c1800102721ab407a84d30d0a02d46b793a081eb190c663828b018e03ec18e82cd2706071c0d181b9084212ec0058d6f055e1ab419480f4855f4e0c3568681124a4ebca9184370a66083a07ac6951ad21ebc6bf40c7998e0a2c00081390c8635c4063805301ea0c741e5881105ce08c415e81c50142262c9798643051603d418e82ed05ce29843b393fb0842002c11880530142262c35683391bba0d241718681055e105405442e38dfe1a546f48d691b3a39dc6d480ed000605742cf42bd85ce014c09c868d057a33cc17192f2818f35c4663828b000204e43218329018e11049ea83cb22ca4c642ed4441818e0ca46f08d71198e000409c86ad0672190c1668441174e0a2c35684bb1a2e11a434a86e714d61762220cde91ad236740ae8dbf1afd031e6f08d71198e0a2c00081390d5a190c5d4834d038a031c26984ad095602d4436831d27aa08fc038898b031e110429a821c818f331c5d4834d065237846b881390c86108425d800b018e4f541248767085e00b4018927d0bfe0dc41b68d4b0b1a16a22ffcda9097e04e493e81c51b1a0ce42ff836b259e066c0e38a5e8bff000409c833905aa17fc7368d9d1cee161c6d0859f8b3e18f2304ccf90d15031e210800b0976331c3568609059a108400584bb1bc204e46638d7100021ab419c80c7124a548c21b853322363cac76988fb1f3a418c0b08d9897530ca46b04ba789a621b405a460986d24ebc1b685ff0c120bfa063cd9d1ad235fc0638d4c94c311a43b392fa93f736cc6c3468d83860adcb2e468b8a7a49246bc45a78c861fb43ec8491091258b42d38c3e85c71a4434695d505c518f601d94968b63298426945a98c8618f4345835e86f7057c0ae81551f6904ae5d48ba6815f06bc93e408f9d6a3a1475e8eb919d23a4a000c4b50486190c1bd8d3d015e3714057864306f634f404781a303721304121813906723de475f8765020604ac3c3876f0fea0002057c64306f634f404781a3037206ec0bc84c1096a04e407d92211b461fbc0e392dd279a36a42d486e51e9602bc74645a9865259743218da301f60c740e383390b520dc452f45a987da0ca416681c71bda1ebc2d881e706da275c2d445b187160b9c77545a99afe0d4a1bdc08f0376332a057cf9717da3e62047c1390486190c26092dd198e4f3469e808f1ef20ce4818815d025a1e0c01d84b50d5a02bc7138e250b520ca41bd45a9a1a2370484640af81da40c2047c64309824b7466393cd1a7a0f2c25a81390d5a368c6f081c5065249f4b2e8def01da023c7468d9d1b363e7c7cb8a6b275e11742cf8f3f02ae003a047c6431a7a03b4356833902ba04b43c3876f0b52015408b83711bda02bc059808f18d6261c9d745a982ba03b419c812d0f0e1dbc3218d3d13f64f346f2845d1bb6118c9ea911f0b3e004c3be8fe88b3f16c42d4859f1a61376e3218d3d02f6203c29286cf1bb537be8b98eab1eb237a482a8de720ca03a49d784291f8616a43be4ddb9bb637b66b48d6706a5379676a94bb2225378609c83cb056e3776194965c9bb752ec05780911e45110e7808eab0122110a407c053101d372606d8d8d00a602326e2d3df1c4e29aa000d0d12192117423c80012a01155e8008ebf0aae43226d8cf771d0a3db46d88f729b87015c0464dbd9b2640a48b990251e9a45fc6de8ea09b8311742ea4dbf818e04b26dec15f001d) (ReplayFast.packedGroup 6 0x12d4ac18377278d052e0a5820129fe05bc02a871304fe0a4404682d5817203f2148c05500ce0a441bb84b50d2a26540e1848e84ff052c10081c71ec615aca7f816f00aa019c180827f011a03e44ca84b50d2a0c441bb805a84ff0c040e38f630ad6019c13f830f00b508be3a987ec841705bcaaa85250116119c1ab822f005e506c105422f9eaa1aa4125420b845e1b241c1400f80c205bc3218355195e003c09983752835003e321837500ce003c321806106aa082c1ab95830e5e05bc389941b005e03fc2578119088255fc3a586a50a4213447aa82d5220225cc700808310860baa220c3f106a90baea4e82eb1b2e2bd471843758a321d2a1aac643001e1f241ba84c506a90dd637b842a86ab1f24007806102de015438980670c8613041ab874b0a32148437096670c0217f422383830d26107c4ee80b709a2109cb3385f324ea019c0e395d1032e1fb4183805a818f031c5ac400f8c86003c3a5420b8842002c263816f0e261cbc1ba8d7a801f01840b786a50dee146437084c1092e599c2fe8771098a003a02dc3a700f21fb43a98441079e01440279098801f148428c87c9088e0d5402a816f0d4a1c4cb3385fd032e071c32086010ad6019c6ca83a70fda01e425a8695083e0ddc4ee818f04160264065808d04ce0a44180875309320144027805b1d66003c84e4499874e3d8c220c0790fda36543098441194d125e37b84c10a321a94030816f00ce35eca0d812302665274a0d81171b2a0e9c51c8db906f225cc9408d97092b0574521448fa93e0e9a220c0790fda50d42d3816316ee55f2215c46b2405109e01d803f00723a1a1a3cf5527720d1a1bdc37b1e6205647a7440b9b1e2aa21d3c6432bf21224b12412b856604aa0fcc1f901420bc406c43a581de364a1cac463244d0d56227835484872d0c121437d8d9215a2090c121130d03c607594d881ab03c404c80d527210d5eb1a836085c72b0455d8abf1512295c55c4243961e2cec77681db1f41031e1fe83fb1ef902be0ae8af0811f040ca6c40618c861d2c03386a50dee1bec03084c1011e0acc05780ef0486031a159c27904e209dc15942438df61bdc171845504850b8e12182e307fa19147ee42e382ae003c1fe86451d85090e1fe864521b9031e26086f722e61bdc37d80af0982023c077806104860b8c06386451f81031e8bf800f02b2031a171c6451d51090e3229052811f131426080af00c21bec37b86a500ce364c0478f6d21523f44856837b0a26116402687870efa01f4171906a811f018405784c100ce1a9437b86fb0256090c6c98dbd011e36c40b1835682570b8c09543578efa003c7ea40af837e02ba1a3c54d0d290b8ea2e8bce8487115422e90c6825709cc13d906e815f130403086e10df61bdc3528067015e031c09580ed06f6090c3228fdd21ba013408084550ec609c4159cbcf28ba41ca121c0ed0e263f4485482431c2e01340808455096a1d8c34a8267045e3d52057c2b3015e0ff40e18f6e815f070c05742b3a2fe45cc17182b301de070c81342e39e9a19147ab42bd82024f9a159cc2f0c8a344a121cfd120d642b40268afc82573db43228f82818f4094322903a815f031c076864508ba09ec05740c7ab1242ea057c77d1fa501b638984c1096a0b52030c5230dc21bec29085190dee1a94368871300ce131425a84c105aa0184057806d04ce0af4407812b0486144c15982751e06031c75642b39e323b0c063c1cf1b3d01b60768f630566031c22a806d1e6e3a541bd800e80db11540768157001e01b2159c0ed1ec615ac033816305661154007806d1cfe3a4474d833f0aa224b431e406d809a1df43af806d1d163a0c41887e30aa216cc21387a70ade102c2228e88856715ac159848f092e1174633830b18c10ace0b180ed00ce0acc79d8e971f8e0cfc31e94030922249a159c0ed0efa3a1c3748f47035e3e22057c0670e2612d426082d5098a190c0e181ad01f20acc07c812d01da3d8c05780c708aa0b8c79b8fcb1f4e0dec0278a4285c701340ab877d0ebe3e0c7ae83471ed1031e7bf90dd19be3f6a057c0f9025a3d8c05780c717f2203a063c45502c603b4063835705c63ccc5218fa286af013c0258ee485c748143c393f31e71031e0b180ed009a1df4902875113f61eac3ba821f09123b74a848f44815f03e409680ed074a02bc79d8fcd1f8e22cc7d540af8efa3e22030c56b22e602bc03082e3207609d48074061a2e6031c030835706f9031e8b98c2f1b4a0dec675877d072902be0e180f9018e04b47a8837b015d0e9622e90f28567099c8cf808d056619041f788fc872b003c7dd437d9d3e4054074800e86af03a424c84951d523a9c2a88c60868f1ed4a7842e384e609ec80b42d5a70e0a14afe8f54825b015c13f808c815f02bc819833f202102be01d812d0f0602bc3be8c2f0baa3ec215ec2bd1f0609d47ae42bd84e609ec7b242439fba09d47e2412b84e609ec7e482bd1e0d031e1338dc3025502be0338499092a2dd2033c139048600040638067015e35c417180b525e6108400582530d5a0ce41a390cd1c4e3de4818845b02c203b429e835f05aa4ebc857434786721b448668f79206205846bc925d02590b8e057806704a600040578d7126321c4c3568139018e090c19c90cd1ef23894818845b02c203b429e8d4906be071c16a90af113a)) (q (ReplayFast.packedGroup 6 0x13aa044c0e9011103561eb83d3160902be0cb90ab21b20fec81c408f86220c3c0464045848e28f2000c4c5001e21b4321808f041e190c00780012596011404780d50e86088c1bb408f808a05bc00780010e261af497e926b283617f40974045811e02bc0d683bd0446003c0008373043a011411180af001e00041b992cb045e14041464045801e000404786bd24e202bc32187b127aa1a9402240af877a023c0578291001e00049658643035a107c06ac4c101a90a4611182b2851b34b41be40d58856174426192da815f0004007808f0d7a03541de8291036e0a340d580ae8523023c0d683bd001e000404786bd01aa3bdc965822f25fa0f3493882230c86070c6968a7715820c24825838d27be54e414843bd8446023c1d2c0f72a69032e07180ef1e2102be37e904a811f02bc00786430196023a1b9c7b324ce437a047c223001e0dcc047886d108109fe0d7904a811f088c13f8373015e003c00092cb0c860bf49fc83a5083e0c2404743a590da4a821b9c223001e00041b986c90e6a17f41bbc4c306ed0dce0078001259602bc32193f906e50df65608abf1a8e2aea1b9c00f04fe088c14682b284ff02bc11192e4811f0e94205820b011e1d9210ec851201502be000800f015e088c9389285259608bc260821c815f1c4c000800f24d617f435e86a5096a1a54260852104460ddc1de81c525fa49ac2f992710d7a4b2c321836306e61c041be80af0fda0c1c13f43bd8002003c93582230c0617cc0dd852324420b1a1bec2b50ada4832111c001001e4fd2055d6992091022ea4582c880f31aa430f80a6800314d403c8001011602aca7f800f03fa34fc030822285db3f640e890c2851b102c69d8645082903f606f80e51cf901e605581ad0a6a1af403c80ab001e07f469f93a10dfa53fc14680ab00f207f429181fb03ca1bf423594ff01fa0a0c1c0428d851a0df203cc535001e1af4352870101564e840c88001071a1fb403c953b074d0a463b2840b0f2a082a13fc2ed211903e633d86910d1e268a07ac2290cd102ae07c8643001e032c07a80f905fa54d400080610156003c82540f581f202ac26083f1001e190c69f93f901e903e629a85210c86131405580f9038a148c35e84c3001e4e8402283f1001e4e843f683bd04fe01e207cc5350d7a02ac00781f127420ef41088001052103d6007963501e9011607c919f00ea011220fc40b0eca07240a586451fd904ae0958ff71f86075c82840ab898a02aa111c86d06f904ae095900703a23eba095c1cd2559031e03b80730a4902ae06380ab001e190c065c86d041d031e05580010376070c06585350116003c32181c7040a34fc9fc840b0eca0e948cc807f018e088c75f40cb837602ac0e180010986022c17e812b083e032a105c4271ef1032e007808b23320e94065412b837602ac0e183a50002003c26084c3087205bc10195550eca102c0b785250896003caaa808b233212fc105812b092a031a21cc1bb0156070c1d28001001e022c8cc80ca884f19147cf41b79aba06dc77981cf1f5d0b7618382dc883f003ca75816f06ee545c235874285db013c2138ebf219242bc800826d0289088e081809b092253620dbc1cb03923baa0a5c2ed2001032e06585ba815702ac29a40cb88860ff46c840ab81560fc400786bd0e6e180c2f991b12742148c29086a501965844046804507421c04144922c8197000429185210d4a08440db843902962512055c6a50d7a088c05c84b509820fc4038800f0e261cdc69f86030c0217f4117841f0d2a02ac06589dc8883171404640abac2202aa21cc08d008a270c16282890e01102e8b5903087ef0fdc81341218d221a3c090432f865e45e2159cd8f0816121455b412b82560acc835827521590dde0b783768117022c9fb406182f60182164c5f50c0e0b221bdc5f50c0e0b1a1bbc71302a21b24a074375924a51fa1abc5f925d10d562f9960885d71a6c42f89f6815f02bc1bd422f88c6111a107c7b127aa14920f4c00b14ba35ac6ef84391aa9078636d86610db9029605280d8832f065c1fb83fd2099065e86083f92059003e00785191ae505e6a8b9515033504b63549406801f003c0bc819703d204b43898067098612d426081b92c6a52f46b986e1044a488434a808327720b020a5c14b074d04b6007817903c21cc439982230422019c32191b10e96148414881ef262a0a7409694a083cf17e4ad741e183d235cc00781e70dc207841f8873d0be6180c10782c683cf35cc370800f060246c4ae8821100ce190c0f3420f833e035410741e98376003a0f3c3a7045e1f620f0c1e1001e05e438980670c8606ec3a58519297e13420f0c00f03d607a43e481e703c201543898d730d4a146429086e12cce180c30085fd088e12d426081b90d2a107c055c0ab13b90a4632183a70fb2052e3f6806d860e1d4a030d47d0a49003e6c1800e80b700d44c5841e801f01840b78067001e1ccc39684e50982065c0a5835700b653ac08c838280b7019c030800f09ca052c10586a502de065ca7f872d09821ccc1ab806d2b06071c100945b00b509fe183958680b7019c898816f032e0d5c290844705ea1fb432187d9060e0f3c02d803f217d052e030816f001e13940a581978dee55520a5c4c500c2003c39684e509821ccc6b985350a421a94272816f00aa1c4c0cb814b088e) (ReplayFast.packedGroup 6 0xd361a685a90016108432d8603028a536c29085230fa2527c348835d0a8e16343a38001173e2f1c5da8b9515d62de239ece291bad15060d68120888f002c21085470a9215042234701927a292232dc34d0df616a2301c34d0b52051437d8d408b53051472141a182ba055c6c04145838205141a686830bfa15242a6854b0cf6196c38085192662280c3e88a390b52000439f81c303421cf44ca885d01da1e2494086028343196c1a686830cf605143808a030d2216a439f85fd0c0e1ccc47e85210a46023c0d09384932b1a441ae89948c07002c210949d0da200fc3ae923d161e355c3018d648b530d3428c81af038614cc2d44a038d0619ec0a2865b0e02151c0d781c314064fa420f85a90d221ccc9c24a038bea17f432d86590d0619ec0a293888f1305740b18d8a8cb705141a686f70cb606bc3c4465b8bfa151c2fa85490fa20a2432d92128f1305141a686f7140615242a58519266228e40058de71bfa366c6e58e3504e61e24a794a03828a0d3437b8a02828b06bc0a243479bce366c24a8dca828b0d3437e83470df615242a5851926620d640e1890715ba4a04005803f1bce366c6e58d6702ba051251ccaf11c8e25ca1a6c175069a0d6e0df835a932b28e44ca408b837e022a1a6c1c102e90d1e00584210d061a3c34485470cf60a1c1a68346966303b46e980e71aa92c3ea5d800a95fb03b40778dd295eb37c44b38e0495e301440258d7695df0f2ca384add8d061a2402b8e4706da03e255bc75d0fe21e9a539d181284a0e0436695ee94c3117ca7d45b38bfa17d42d94a5f80ee01d450f4a5d8406556a06ac0d516360f3c5f149fb8c7227ea521cae907a62a7a51ec6c92301236623f88d8942714f488347438e8627da328c64b0ca116ce27285b28ea71d4c5db47b186aa0b041ab91af04950296052860c8b6716cc60343858f620e12062d05f01890996a7f826493f719749a2865a93ef0acc57149e18d9e0e1a4d1c2c12c320b1a169c2d31345031682b8f591e023f0c95580c520b523ee1378012904f0ac42de86c10956536c28c882684c30984365423bac1e350c11d47c58f761f12428c5fb1ad9211e360851910a11b2e2c0884685a70b3c1694647a12a42c41688f1c8a3f23ec87c42838506160432344278d96109a28ec51f0a3a0232220c5c308810b4e1698f0a91cb14f44724995932a57e24e1c6fb2331268ea298f0e932b0e9c5c3498789062d6a4b8cc590906326a4b6c6b107260c841e9943f27c5256e03a807307521fea496d13b0679249e4938c310922323a493c489269d23ee29e90448f7346e43dc886b0bc2591a475d689237123862c884310bda2f6a46ec3dd11c2590a460c8c10a7d2366227849e918320f45234867a6862cba222c033088921463528704909f18b421a8807243a12045778b44901f10d4440880f10fd1716352898b272d15862a2856084b309642e2957485bb0a5c1e782dc87635a748af83b09087335c8d583be90831f7426842eb86420baa419d157079e56f442744c78a86131a275c63f09d5203e90e8815101d20c63549150901f50bc5a247ed8d0e1c0a1dac3b50a591f8e239919d2cb11f2634f8d5e8f6355c41c543b786420eda1dac711076904be1f683130a2604ba3d7c20526e51eb631b85bf282d1e5634f88c084cb15a4132919906520e2a3b8c69728820efa1d8c3d3076247aa3b2c8f721e10f0e1e1869111b11d4e136827721191d4607e80dd1e010f0e352939706620f0a141c46529de0a0a1e1c9b507851d26209950e8e87363c24b4735800a0b041a883a88e63284c14e93ac8e5f23ac83147238ed62642386c093012a39f2374c6a524691b9e19491788dc3184498046dd8de61b9c34a46db86aa505a1fbd03f07ee40ca36cc6e30dde05b4a96468d96a242f2345c6eb0dbe1a52340c263070119a635694308c8b0ccc1c346218d2e4c92309c6b1283e1b5a304c6990dad180e13a86d8853f0a7c01a4601a39251222ffd225105a28722f9c82d0a59176e5f8848317c1169e2d39286873717f42fa839b0ca9175635883d3064258bc89345d1951e2b9c56f8a5715c1172e60983d31a5117260bd920a8b773fa47f685711f9d079e88b911d0ae2428a02dc1e7058a0a8c02d412f853a48c431d812e8b6711ac32c45b1801611642268e608b53002c6b18de31b2e371c23c809a8b4f1f6c3e6943c862f18acb424315862a0c5c046459f879e242a2c6c31906360232106c0bb042208322b6c3d307ae29ca2b5c71d0c421c6a2b0c70d0d6e4a8c90845138c7613ae066931480df5a5c1e98a412d3a222c293875500dd13461e79642898f20ec30a895b110112be8e4914b0e3512b6315965a8933222c52044979556120c55e448f9ab6354c6a88d5711663562223c93d146510e61c98a8e843b10e410e8489188110e6248821c885710ac21c81d703b23baa21ccef303b63eba215cf211fca0754803442793b653f21bbc3770e462ce220fc3cb06c1031643380c50f25102e19c8d14877b144c3c0878d02810df60748adc83db18944b8411b8d26046a00cc1ed00310dde0bf885086e71c3c91c400381ca000a187c04b0e910bde0f98c26828305540a042918dfa1582146c269274901162e58044848f1a7c8e842238d96278210eccab090a31a2107c3d50b91065e16687ae825f0a0c17b407f80fe))) (q (q (ReplayFast.packedGroup 6 0x2a9419890e507822c4c0bf8c430eb64c7a234c3e720a10cde1d5811d97a6313c08e8c471626185434e88530d06314208ecc4f16262f4c3348c4d066e11a408e8b7088d3313462785850b2211a462485b9189618a42ae44698b0a4b7423485910652313462789810c5e157462592830d560e742c64337989e2f4c3348c4d16260c041838c4b066e16442dc8c490d661a141c683932b962dc2342c697079e260436b886b227623bc2688b71063e1aaa19bc3cf0b0a2dc41c98337046604b2334cb130d461a1433483071896516c2c28a6d16e231443c886b718924acc35f46698d0a0f3c334838d073e50d45b846858b22171c625928b10ae44ec3aa87d709a119a6351829712ba19a462888530c221614625868513ce2dc2342c6330fba487c8c8889323b20b6c4c68c488cd329b40008c4a8a1314248d88bd28a1325fc62786971862310c622866908e62dc432883bf06420e4c33584a910fe1f3441e943d0686449c36b81610a1209d424587628d0730c436483cf0e26310c23986510942242c2a48b708cd30d1c61884a108e61942052c0a50cd20ffc33dc9271889029605283ff00ce312a052c67b038e311410c903f014a0e341088c4d0cf6313c34b88368cd319ec0e386690432311233dc3d107aa2f4c8728b128cd340fc6268b7107261e7c86940a59256511c51e40a38146029232fc6c10d4a196e25582bc8caf18dc8ea96750cad194692a85268c1b184432f460792e2180e2488489186517f669f8203259517d60c19138853f0a8c14f45b58c3216d217cc85105f11726aad81c48b8b10d456d427d84fa0e1a2dbc61d0591158e07285628b63186c2d842dd8c32185462a404b88fa012c16e45b5906621e22d9d569035e4ca22d8c293058916a60c19166800f001c32840a5800e02922cac0070b89164e00386dc8a9b001c36c454b800e1a2a2a4c0070cd1151e00394508a83001ca964079800e01e21bac00706e9144e0038d7485d3001c17444ff800e227221bc007086d13be00393ae89d7001c2db448f800e546223bc00713d5029e00380a6888f001c8f84423800e3d8220fc0072a950bce00382f28737001c497409d800e027208fc007023d0d4e00383528733001ca91437b800e13ba1adc007281d0d660039454869b001c9934347800e2492188c007272d044e00381128593001c8b842c5800e183215ec0070d290a2e0038bc4851318ecb1d42658c36196212cc17306a2482a11dcad5021629ea0f1c04703c508c66848230825706dc3d9812a83d3001ca9741a18cfe1fb20cbc0070de622720bac63311b9056e18884ea828b02b43a841258626144a045c1590115046e342811a824718fc12c4121a36e30448fe40f982b6294207ac15d0e55022e1368398807b00f407a40198d762182005d5bb0845001e003800b00321a0c348808b0e66494a045c145000e1d1400cc14514be016402b85470032019c4a98446803301dc0a2839b14be016402b85490e01002e0a28a5f00b20154341868f0a8e152427f80c7126a27bc4f289e90b2a39ba003c00703820d6a003c00b000e022c0dd81a305924e0c56e80192962275a005c00b0c0e17d4163808b8372001a005c1bb000f048400380f90592022c07c8121000e15340e28e71069a0514341854905160a243a295f502ea21741b4812502f60c6c3f781e90342002c6cb8e5f1b5e0af400584791ac5001e07c8121056a048c0d7834d01160514005803f084238f41448313110e164c247800704ca03b43c4823a824703e40a283cb032d048634881ad01f2153415b81c3069a59740a286070a9221240908175024616c416288890b920d1c6db8d851b9e37544598dd0868f527c076878915e90b160458289828a1d2c73840f98bea17f414480f90cb20d62144c1450a8e152416282890bae11ac0ba42c5858a3504348965d028a51da162c6070bea070c57782c484cb002c6c28dd502be0df207cce710117022c0dd81b9036a0d1c0d1854b27060b22045c08b01f20514721877f0e79022e1a380f901160514721877f0e960a2c34185490a9a0dec15b81c5262e09940ba437b828a1a44b2e81978b9205d207cc34701f2070415a81c3069a1a440a28683032e1d2c3bf8887070508ee92b823a832f1a441ae81450bfa17d40cb434d828a11dc0ba40f9835e070c1a381c107962b7414581450d0617f434886890bea51dcae380f907161dfc32a948e868f0d1c1a686070bea06fc163434d83820d1e1a3860303760d1e0ba8145069a0d1c2d9837b016e15021a3c34706b305143a54347869a350420f834d02ea519c2d883590b6a0dec05b81ad29522bf47008346883f0d340ba81450a8e152423595111a810d361a68175083e05142fe85f50cb21d2a20fc1c3166206bca3385b10a8e241c20f8e0112e60d1a1a6c14502ea11ac50f828927d108ee587848e800f013c0038e031bd636243698dba832f195411d41458b5219ec0a286fb298505161a68691028a196c0dc81b50fa216a433d807100a601d40a285fd0bea1bf49c18655038e0c746b381971af919ee1a681450b521a440da81b90cb619ec3e8d179297919ee0a2852110b5196e0a2860383720dea2d4c67b028a002c210868f2469152e341868903de07ac07c434d8376051632d94c3069a04e40a294bd069a15342a58133016e00d2164c7d10591) (ReplayFast.packedGroup 6 0x13542728c1b1fb1034685e81c301a101fe03f853481a33afc0d79001038214f406840d98af24faa068cf79020600d442c407f81b207d491e813d219a06247ec80f52062071c03f90010aae0344472407f80fe085c78840d9827a433407a90310a7a01fc78881891fb2433c10280f5206203640a441f58f1e03d481881891fb201fc78881c7088a089a09ec0f5206206247ec815700fe3c440e390cf03f6400408481f50f1e04f20fac1f5037e07d491e807f1e2203d481890cf03f613242ab41f58f0601fc78880f52062433c0fd83592001062603f827f1e2101fe07a903100fe40040c481f51fb2037c0d481ad1ef2347475f418981ea40c403f9001035e1a3203fc0f500fe07e40bf80bb041206241f88532831303d40fc8fd92062135406f92450312131429e90cc83f301fc0c48e27099e12f40f4407f83f205fc05d80f5218601fc103418983f202540e38f79020608f47ec84950f021e5c867818904062b9211ecf7901ea40c4270823d0f1d138607a9031038e1112265c785013d125607a8359206107e685e80f5206224dc3bb923d038607e2222c15726f5105623286cb0b0211121acc09f1ef10bb607a903084ff08048674227a002085e0fd90ce83f3529475f415185820d541ab873080ff0b5c846836d00fd052e3b694a282933de408080ed006a536207ac1bb217903660de868c81a3135426b92b3219500d61088035029606a40e38211006a052c20a8fd9219e034405084e1009a3de40809649006a3f647bc8101043203d475f80d9042210540a581c701421384176815121a254f43c3878b2762208c23c90c902921d2426090cb148a43320a4d07104d205220a8c26f02930d9c84640f5806a0844a02841481b300d47ec90cf042210540e3814b20960bb40d38f790202034405084e1009a59240fc875281a3116c2278455219a432c864809989c64aca01ad0cf0432071c34190cd006a135427890cb013240040688f79007603d422880510996036427940f581ca037c75f857f1e2103660e3803509da036471380f5215e1d4c13d8aed21a253b40a4835881eb00d427681c71c4e05b427f836d06ca1ab4846826f21a2164ca8e40d18422069c33440998d0600d427890cb09da135471381cd21860da404c80d11ef2133c0f440d1a19a114402880d1042e1252068d0cd08a2538a04cc3790ea50206902878701ea463201ac1c701b205440b68035005a026404080d2806b071c06c8151010200d486181cd03a640049398f10806b1a0c866845b01da071c06c815102da556c7bc803b010201542658379211a1d4c027875f0ec21efc3b6803501333c440e59001042209fa01ac0350132028475f94a3200100d60688035059a089a06cc1172002072c788810f1ef203fc0148683219a071c06c853d08b619ec26a94e08d07071c86794ff29d61394800802903963c4406c867b90da14ea270c0db01a5132e713816502c6055c0ae90cd215e3f647bc955b06e20d9426584e1057919a682583690d190e260808389067e5232326c28f12ed02a615083c9225a06449df8539079244b405490fc85930524367851b09f102a615083c9277e065430e864d0e8a0b242ca8033015118be29e8f9a8b97316c0378c808b5f0f54b3745a18c821cda2b1c7750f6e34d4061455d9c2a1502293d613110221e4442919122ae1d64490451d919a0e5c2014433886616849b244b180aa3d9a1f4c3cf10890ec613880eb061a4eec04f408f852e24ec3318667120a2102004c53107622ec419b8d2f0d3e32ac67b8a29145e28b41af83e90e8e34a4308847d232a2d24250800905623c1427a846507420e8c4c88221011e033416a43e987560fa4af38b492a8a186463443e9995633dc2398a2f07da1f0c092962923a6348c12e82570176033c316851d096213d4218857b090215944028a0f1a350ec62988337029e32ac67b8a29145a0d7ca1083ed169234bc23e84c71a52285c68d433787d20cdc29386b1076232a45c283212c410ec6293833707d21b4429887450aba158c69986d10e8a335c44587552276223441e86310d6213540e385cb19ea2ebc693814f08e60ec41e99127184616bc40d83ed1fc9172e1d59613258e172c5d585e30679158e5a384af16691576358879110862eba293c33707d214c46558d2f176233dc23986d109aa071c3a2814f0aba1b947f183bf10fe21e441e91ed0a4e19ac0dd81c3224e3f0c74e845b0ac515761c983210f960d0c5a487cd10fe584c6998d288a13053c1e08436866f1b4429884d5038e053c21b87451b6a0ce419b43e98da214c426a81c70d2e1a6c5d7814f086e1d141e0cdb5066f345409c8d9c823b1a5c35895ec814b029408e8337189e310c6288aa507b201bc520875b2b562f4a19bc0a518a2047455283c116264c7c44591c7066e2f4c6279551188605fc8e1411d878202946288c4f07d2554c08e43e98a120fa45e9450980de310a052cc450aba0294284811c814b157455283c1023a0f2c1f780a48abb0f0433d8c4f0c720f14aa8861d1886311c0bf82c9107611b497143c1988a0f046288c6516e2313c5e9811d0a122a9410c83d111de1f9c1f7840307261572284c3f30a12157662683ff124d0f065b88c4f0d3e31141e08bd3023a0c841e9952b0d6e1ac46248c4d0f86312c2448c308783313c1e482a12366)) (q (ReplayFast.packedGroup 6 0x15403b86bb09460afc50d861128421c8c1a689290f2a255a15fc4350d76012452a965915b620ac41685070a064874441887710761224245826f11424db211ec23d13fd0aee007872d0e661c4c3fd807300ea0ea43b5854884ff008c010819a84bf097c4ec4175864205d2113ca2709122752111ca27133e120c4ea42178412292a007c217001e088c46282270b662522113c05500a622fc1bb802300420eac0cd4223801e275410b8d1f1356559c4a489b3044605fca37882f105a487c4418227034655b2113c3cd10f9003e00789ff044e08f62448a08844f085c00789ff044e1cfc6024227919201cc0388225116d003e10b805900a609fc1138821001e349402c8055047a27b2113c21704fe089c02c80550a0213dc15ac483014909fe1138489044e09fc241899284ff0164029873f1a4a20842828483132d089e5138d1f13be26249218485044e0d7a11ec6c729f9089e39f8a1a84470fc4a274217842e088c11e82270c0209fa113c217044e09fe517825f8906269a113c223047a085c11391cd014908f610b823d044e27ca11ecc2114dd089e46a8744844727fc10b84831309085e4db8059113227544ec8049004600840128055042e190c4d982231356235421384b129fa27344df85010d5e1a5c90892c1111a46dc4604223a892456c34e869f139a26ec50b891a842f27544ec89c70e82019c46a891b13561a7c192420980b2015c31b93708313190c0388075059a0c1c0c4420588e6199c339865083f30e4c34b86b511de1f9c435851d0802100c8948c23224e03ac22f95c2837b18241c6880c834f0a7418993172722488a0bcc3990e05053611793eb0dfd05065e58ba116f605041a08b9682832dec30c814116d605340f18a92829b05345e68b8916f618640a08b6b25ee023c580414d828201bc5b54141879205048728b00828305045e683d717962e845f58b7a828305048d88a9282830d7c0a0821907aa11a40e382cd028205342f48307234e00d20a6c717028305345b583c923de2dec0bc8141179505e65e6814d18ca2daa0a0c14d16d62e848db8140829b2f2c5d0814d152605260c19163029105365c4814d16021d143a58639174205e4aed8b9682f311cc25196590ca220bc333891c829b1d145d092f7172e0d045bd414588e605120a4d15d105a4cb20a2c183008e0f4443c887d2c261f7c33285f282832a4c98f92111602042c5df401588a615c400a843a823b0864ae940fd98120e4c5b040f994264142065c3d507a22c2a063c36509f1022e0458a9f01962ba407c8a7d15ce031c42940f981962ba44fb8ae701162a7c554861901f22b7c34e8a43103e1c64570887f0f864f3c41e835f0b221ac4611952b0c122a3c18f838d0272203207ccae7155218644fb80cb15d203e41af80fd0f862b8207ec6b70a8a022c54f96970f2a50ac54740f9955218640458a9f0d2e1ac48e2831715c1032e57389f701962b7c30a808b153e2aa407c8a7d079e586c34e8713086e2b1c91d8ad081f32b9c4fb80cb07de0ffc1af832706260a748e985d127220f2cb0240cb81162a7c3548a6d06be1a5c0658a8f08720efc43f88790f9a20f48ab943d29f208cc53e8087238a1644acd8ae08197232c40840c78c322aa2054c6cf242e098c88f863f04be0aa421f822313ba053499d408b879202a4571808b228502a689688cb05420f2405481ad2c09022e573808b079a031c1f38ae8818f57b408e86b906be0a2c563408b8d3e019c547406386f613f201fc0551dd63c7c031803f1e02022c76f81bd034e3bcc0db84450e1a04243cc408b807e018c78f8055019606dc15783b9128900fe01f8f1b00e245a40e3808a80c73c7c0dd806281173c7c02a8eeb03661b9476f40639e3e00fc78d80591e4a015c78680551dd612fc7808157011603e40658edf069e06f40d38e7d1de6031c222803900c61e4c7848269240903e607e80eb057600d2065c0550dca3baa045c055075601cc038807500ee071c0bc81b680c7254c2a780551dd6055c03184cd1e45018e02c8f25018e00e425f87a70fe21fcc3ae876d00be06a4779403f80aa3bac01f80630116052476f40c7889a114479184c91e51022e09c8063007e015402c891f0d9e12ac26284fa80c7018c784808b057e3c7a045c339004a018c784803f00ae0154786826d1dd6056402c8f25097e39f401c808b1dbe05043c98f1f056a00d40738a590026113479694731e45022e73e803900ae0154786826d00b23c9477584c5036a06a4794814501f23bca031c33f1dbe070478f403f80c60ce402a8eeb00b23c9426b8f2909aa0e3401280c70da21b0c2aa803f1e461324a3983e080c7015477580591e4a135c79484d500e601dc29280591e4a015402b838d07023bac7958f0d04da056436886c301160e1c3e98329112a018a01fc05500ae0e341c08eeb00b23c947958f0d04da056401f80cb01161f4c031c0631e0207d60f888c4819701541c68057070e0ca402c8f25081a00fc22780571e1a09b402a8eeb02b201d425f8f1f03ea3c249dc82b5057e153c0658e7d0eba11e495441f580aa3bac02c8f2509ae3ca419f84c51dbd062618e803482934d640a0413d807e01442a88275156d03d6027928c81a3133c0e24035806a0bb203fc487240900d601a80d1098a433201ad0cf1ef201fc06890cd006a) (q (ReplayFast.packedGroup 6 0x7e1e6801f008e1dac1a3895a808f0f3435e82ba803f32e402c805300ea01dc02380490da2176400f890311fe166c01f911908fe23b200fc075197201dc02486d10bb2014c02b801f007e0b5c10b4057879e258a024c049008e0f3402b80bf02560f44456412b91da32e447f95e511e623e415f88f4817f011c02483cf00af0f3465c88e317b625241ea88b52bca255c4a782bf1299007e65c801f0b3626fa00fc3cd00ae014c00f4049808e0124471818912c5012602383cf1219011e1e687130c161ca4320829d0589002e0078047017e002c02489d907ae23b43058729088e0f4c4a4400b801e011c00580498d9247e2005c0bf13b2011c007800b009204e47c9404980160ce4023800f00b244142278053007e038c02b909b00aa3f9409580bf0c8601cc038804900ea01dc01d815512821e1c3ff88fb240a126c885826b04d22fac30c80352caa1884325815926222802005c047001e0164882844f00a600fc0718057213601547f2812b017e190c024800b287606947c9803b02aa078424d88d9101609ac134923d006a41fc27382b71d9907865f58a0514ca248a0d2c047001e0164882844f00a600fc02a8fe5017e190c0d281e7099a440a0d2c0e3093620244058775247a54242739007034a3b32005c02700ee254c83f800b085e440a005c057213609a402c9105089e014c01f80e300aa3f9420681e11f26079c005849a83cf11e40df8ecc83c3113c071877c8257275405fc04703c21ca43058447001e014c01f805900fe04ac0ed80bf11ae25bcaf083d314dd078602c800f008e014c01f807f042e0b5c05f890c8257014c01f805900aa079a05fc047001e01640298055007e01fc05f81db03cd02fe05f821700a600fc02c807f05ae0784456886d02550786af0805303c102fe10b8053007e016403f82d7276e02fc095c07300e201d403b88db115a182c394844707a622d205fd3b7042e014c01f805900fe0b5c699891111ea01bc15688e280ff11fc8824047808e275405f804714de003caf0822311ad011e05f800f00a600fc039807100ea01dc03f804704122762023c07f0256003c029803f079a18e435e9311008e085c0f88223119e185434e823d0be20e3443683cd00ae01544568387063e587a11ec05700a60c0416882f91159088e0398071044a073a0f8cd3300a600fc38b8d2a808f003c02387171291011e45f800f0c724c444dd883b10f2011c4d9407f801e578409580bf13b20fb4007821700a6016469681f1255603b40fe86bf14a622940e3804900aa244412782231fd240240ab844529ca01fc3c9422380a611fc01f421780a600fc02c805708fe4282104c8db018234cc488412b817e04ac12f8a2e83c301642998d2c825701d40078077197227ec03981e110c6488409581cf0116120c45c41cf80a60164955803f00aa073c0f3c47f1fd104ae0399221001e014c01f8055136e22fc10c812b035a06a4071844283c3003c65c86390e261c2c010802708ea07844f789ab014a27a434b846f0c32497c44094dd0526187416241e19972014c01f805903c2265c4bd8985131e1ad4696843503ce22e40f88989255614f456d41e7818221b447341e18042009c23a81e11366120c4ff41e18c7232e43899243247648944e68a4b0cc61a74415862d121e16c451d41599416265c8db92110e4e1abc26e40bf83ce003c029803f079a088c8b0888f1116487405f81e1042e056451f820905da293a0acc3cd00ea01dc0ac823d0412175a11ec75500b2015c2c5883b1465056690e800f00a600fc02c80570092015403a80770ade10cc93f85d70b760564176889f047a11fc0718b770ebe1db43da800f00a600fc02c80e300ae428432e828d14460adc5e18ed085db11fcb43421783ce02fc1e6916111161d54533883b147507861e6916111261d64446883d0c620784533821714761a7430a8053007e0f3402c805700aa01d403b856f0d6e175c32e85bb06025a14203896b039e0f9446941e1879a1ac40f086970c26164432e83010fd1078602c8057147e182494c85910b16293a05fc3cd22c2223441e81e7001e02fc533831d05da1a6c49c805900a600fc18b8a672876293c1e6836b065a01540f089f50a0219e44f9431d871a0e4cae58938817f003ca1d81e7017e292c34b82ed071a0e4cae5893085db18c4029803f00e6016430983170b2219742c2920a817f18c40f3800f00a600fc35b80bf1a66242406088d307ca28544b540bf879a079c0078053007e01cc02c80751a660bb42c8858507520c5c05f839311bd0c5e23f90e0817f014c01f80bf0182016402a80570b2216ec2d183cd086634b40248159072622c444a81f107ca481495589450f26111489c42ed801e014c01f823d88fe4d92111c3cd139a4d04445875513aa273434b925f12f5079e1e6800f00b2015c02986bf047a34b411189bf1116079c3aa85c7137620ec4ea423d8e4208f2111d21122c226fa007c00f044608f43a242bb8662494a11ec8d50a65088e00782bb0446235429a42238576003c11187330e7e14c43fd86ef0e5a32e4038805500ee08f44e389b3137e26ac30894210e460d342a286bb0946246c3ca8948847b0aec00782230e661cfc29887fb0dde1cb411e8cb900aa0bb452489e90c1a508434f893085db0bb44f6848913bd0bb62a286d100e2) (ReplayFast.packedGroup 6 0x130c0f4405d80fa391427486a500ba1b0c352816f00fa39141ad88af0ec9017623187d509dd00a603e90491c8a00a487b805d0bde0da480290f1010202fc78f80bd02ba123c7c740bd831a0b5c0874081a09201f402e85ef200a02f41b490f1016243ec0b2821f0f4a1dd40408f1f012a5434087408184024e442e4405d805243dc03e9049016243540b180c521f6116c07d820125664e44aad90f51d92020402e837c81f7031487d845b209201f405884bf010229743b240c5a09243540b1802921ee01f40b794ff200a02fc78f818d059a08bca948031281622bc8f185fd2bce43c205fc46304024f04a754029a0920314a7f9005017e435407d81c703960734a758f1f21e200a4082810987fa00d207dc0c529fe401406f8f8f0206412405894d8817f0314a7f900501be3e3c0819049016202fa06fc07d1c8a2974878848f11ed031603e904921f6059406281692ab62974a7a820121e2401478f818d05ae425c1b688f6818b43ec228904900a201f40588f8f010217bc8028103017f536405ec1cd06d243c2040cf8f010243ea013d0d504e6009a040d049007643540b2808121aa09b484b83790ec901f682480b109aa139427890fb21ee0594028845100fa3e3c01d80bd21aa427c279850d103a0e3ca494027804e41e205ec0bd017e06b480240bf817e01f47c784e521f613c487b845109aa538a05fc4e5213d02f6272909f2092139487d807d1d9205940e28369022e02f4878836d1e3e0bfc84b40bda286309203ece4500fa053c26784fe8163039406f8ec90afe3c7a03ec4ed1c8a23dc26781e921e1017e084804d039203b42be4027a1aa3914136827704f6425c85e82e921fd005602892b321ed004e764817701f61fd400990ff0c9a02fc02f90f680271fd43fe877b0f7a3b240748027002641e413a80c500fa43ec7c794e71fc60da40ce90f1200a024c05890f508c243dc05e8f1f0c0a13541b68015212d02c63b7950080273b2401380b10fea3b2401390f70026119c02fd0f508f21fe2009d0f70b22009c0098f8f04b21b0c4544013a1f63b24074803902c2004c088876f00be3b22088c1a3200902c63fa876f01d2118c23090fb21ea11e441c80b080fb1fd407480270896031487d816129ce01f47f1804f021f0db484b40c58896118c23390f721ea103423c8424803b03fca7682851c8a03ec00e90fb08ae043c7c780c521aa05dc1b3864d21e243dc1b7811f06b640147f184d703ae102c288410f803a43ec07d94ed050a39140b8810f0222045463d8fe3200a50b487b82e705ca135c78f842b019103161c6802900620a1406282b71d9208ac125854f0851022604493a2862b12e4277430984f203ac3be42ff83a60b5c49942f9890632ea024c3e700924502038c63f04c6447c0fe82ff087e033c03842ed94d64f3c88f81fd0836551a16cd2d910a90b4634d83d3072621ca165cc23253a44aa15fc313053a581a15dc313053a0fb4b0383612c510a561e7961e802f005ca5342658b8e099213fc27f05760a54436871317d2300415f835f0e7e1f6215fcbf70c321a5c92f919510fe19ac41e82bf224e10dc5b142bf8d2e18648ca84a90ce62fdc22d94e1086e2d8c1c98246857721b43ec873f0576120c5f742bb857e0b2c389912b110a1d64441875710f247b443f883d0c320864241853f128e2f9c2498c11243619cc25482bb086e2d72165c2bf25ee120c54c42bf852a120c5f242bb8726308c204824704f2541a14ac29509060d045f3429fa486300214ac34118010a360338b6284ff176c60b426987de0ffa12fcb09160a120c58340b7896a4c62029c4a30ac100b60168029016e014a127c3d1080508f6089811f038908de9e786f90d01089e1fa8a7284471b3c2a44221812e0a5c14a879c842f4bbc98680c1091a0a54a7482d8803708cc1b0801b2aad082634c86b107a60c841c9896d0baa1e44a1f81e702ca1f9443482370802308c07585ab0e7507f60a7959683eb08641e8840311de1f9a0f8d64d2251079e19083d3175a154a0f0c6970f71073e9129295225102a625091fa8003000405441b780020a7a0d2c0010881064e0008594831300041e1415980020c5202dc00100b504ae000858c818b000419740bf80022ef2046c001112d01fe0008192803b000400e4077800227c203ac001044101ce000847680e300044ee40598002244a02bc0011021015600082ca80a700044de4049800226d2023c001135100fe0008990804f000442d40258002262a011c00122f90086000808c803f3fac29e8fc2801f18e4162400b8d6254aa000c00b0002007c4ec8a2f0912003a00fc00b0002003c113800b0002003c00f802112f5007e0058001001e472c00f8984804312444db401f80160004242800f94b6298c0118021004a009c61484af14110006005800f007e011c00f8049138e26dc18480550002014a02ac531117d00060398071044a14c4000805900aa07d47f2910524c2441a029c001136e01d445f805300aa081c1f9805680eb1cbc039805900a6015403a807704fe06b40d481fd1b92284c0624049808e01cc038805300aa071c112827f036d00fe007800b003e012402c8053007e073c69681f500fd0126007800b003e0164029803f00fe0124244808b03120fcc47c4057831223b2024c3f111a1011e36483e70575))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c09980850dce02542eb418d847e1b241a395a50e2618e41e581790c3a1ab409c80a7814e07120bcc6390e26187404e802482ef0e7c663413382661b241f8955b036206cc160803502f20d5c389817720fa32b20bcc3332b5105de12089b9054606dc3548025085a4b9491a4171a6b63c4a0b7c25d0c8905ae0ca9144816f1b0c05b854882d3129c01e855882c701c408841618a0a1ad440b887111d61362063c641018d057e85b83fb2085055629b906281c70fdc07183f907fa42c20a9c0f517ad05462aa88a9007d052e5ef85cb190503164c38b5c80f701ec06241298e8a1b1cafa410f8d9247e4af087130d5a0d1c194839f2632183c08784b904fa0d72093c6cf0cb5047e0c1811987a2137a08ac2090b4a0b4204ac367012a106c2c7411187a60f5c12f410f8d860da42ae884b03d1041e35d85c4820b1b0c0bc41018796004207fc3c9002103ee1ef8183076d03de35a84a30bd6463a07ac27f04bd03ce389843681db0b4c32340e9971632f459295cf17e1038e1fb90d307f6429a070c2791845037e37c951c81bb1d2c69f40d98d4a151c361854b0e090126008804901b21d12024c6c906561ab438a80490579036e3a282ae81b30e7c970407180e207f488f82a505520cd44ed40c78552144c17982fa818b083cae68aa0817f1a4c06340bd87761ec2058c29d058e17dc0a8400f8e26003a055c6b909464af443c871d0bba17848df4099aab64cdc0e240558c6a015204ac58f2a8e1622044c61908e216a200dc54f003501c61f6807081030ca4176407d8d32338a016c3cb005901ee1ec856c80d712ac164405f8d76203a02ec71105d5015638787e2806b05cc39a40318a42148c010402796fa2f843c88b18803b1464389865f0e7e0ffc1b181a0802b055c02f40138d823b2a008c011003a43f400a8f1f03de004a00ac0e30021004e9c8805d002300447f180551f1e04040aa812700fa43ec0088fe3004e135c87b84d508b601547c78155007601347228787240a004c86a838904da09dc13d9079212e42f487f822b0b021b2c06c82b908920b84162401380223f8c02680551f1e00ec0aa807d21f6116c3c392050f021e3401384d721ee135400a90fd213e004c01a827921fe0264a5b402780fa43ec00a909f004e3c7c0088fe300aa3e3c08080810f021e3404a807a804f43f403e90fb08b6005403e909f03de068c079900503723b24035803100aa3e3c0088fe30efa099c0138177004101ae0799362806300447f180551f1e055487a84790111005600a80111fc601541de8f8e802b01f487d80111fc601547c7810102aa013426a84d721ee049c3c3801529ae00c200ac0111fc601547c7810102aa049c3c5882300fa43ec26b90f721fa1354722806b0a2a1b4400a90490dca02ac86a95fb04ee09b423290bd212e106420a828305c2001a055c1c7013243fc13c80b0813300447f184650ee63c7c04ac1d5022100560088fe300aa3e3c08094d9042200447f181c7015607240e8900521e20054942408180223f8c02a964080fb43f404081a3010201f400880bd038e4a14055408180223f8c02a8f8f200a020404a90488103401403e80bd00223f8c0ea81d71e3e2c34878407d859a01547c780111fc60204824807d200a02560e486e480fb0b3404a807d010241240088fe303f6026405e407d810201f205ec0551f1e00443728fe2810302040088fe300aa3e3c08081552a863c7c05e81c703ca40149e294d4817b01547c780111fc654d407b8d1d1d9102660e8801521e1025604080111fc601547c7810102aa01343b1844f08aa43dc04c90f4810303b482480db01c654d40f78f1e802706e4009407d80223f8c02a8f8f01561b9200ac7b305e2005401a4055836a06fc028c4c5213e06a4764904901ca00447f194e5200900c695990f48053071417b90e504a900760769048802b09ac84b4011a1fa391401481eb02d6537c00890d5002a28dca758f8f006203fc08c815f096643dc028844f003a160c1d28ec8803b4354136827704f609cc0139097217a43fc83c801d21e9005600a805500bb03a47644055837200a200ad0fb0052005476481b100aa40147c78103002243540b3805d21ee0144228876304ee09cc85e82b720f1017602a9005020600a407b801121aa059c0b5837f08b612fc3b1826704f625dc87f40158022435487d816700aa4014014816b03d6017487b84f108b60bbc51a80ff1f1e022423c90f5002a009c3b1405d8022017402a807d2009017602a900501260044013805c80fb43ec01c90d5020e052a02ac1a3005100461b6909706d243c403e8f1f002240140ec809505ae00a40f580bd01861de43dd8081097e391427f8a4d1d9206c47c7810300aa43fc2b1878127ae143c87d90f70dea13a205ec0e101634e0c85e40559f1e0a3c02a90fb01c6541a040c02903d6391427f86ad02d609bc87f81972a39004603e8f1f097e00a40f58e4509fe1ab40b5815329fe06740cf84f106da43ec7c78ec921ee425c0b084510022099c13783a90de643fa008c0dd061e1d8c3db8011282901f6129802880bb12dc87a40298052427ca7f805d0b2e08049c881c480bb53fc802904901623c7c0e5805d21ee037c7c7803b02ba040c03e844f0de21de43c2812906720a441b690ff01ea425a03ec16f1c8a23dc878820329be) (ReplayFast.packedGroup 6 0x9941a580651f0d02ce19c83511f0e25043c3876f1d8e03ac0598cb308ba113c877874921d100360ab804d1d8e38e407586ad067200341a8834904723e1c13c826b128243bc84a878706de1dbc15e80b31966105ca87400d9d8e41d4138800c800740fc7638e3901d60ce4071826104ba41d413680031f0e0574875816512ce09620aec6ad0629000e075833902ba000c006426d86520996b2e845508b6439c26490ea84bb038c81f8261050e0d4412e82390896010496782d505ee0712130c26b04b10976027825986da425211cc0eb06720d447c3815d0c79003601c8339012a1d7c400800d0f6a3e1c11c835120e9095601a80e2849318644199694848b042c0458483155d043e244808a821709140878ac10e3621e4198810b2b462b0a122c10f15821a7434f8ab9078a2a22087c245021e2afc5598ac1156a490c551410f84922b0c54c88bd11762b0412a8a7708fa0f3c55e8a6d0e7e2ae408786152a8a2a2212ac24915862ecc122c24915861c4c5608a99048a0f341e78a77086e2a2455a869f0642064c38d921f110221e48f692f5075a095400e8abd0c22096455d85450c4628ac551425990da098ca8d823684ab2b0454c824504922b0c1e78a77156a064c3e781a110d61c4c21b8a890d3e21b455f874b287a08cc12a86510cd6308c2c893cf27860b8a12aca9904922b0c3898245079e29dc436874b08da107a122c24915862a64389824504a62ad456088ef0fce2afc1c984010602064c48587cf14ee50f4474886d053a08cc9c896070e95094e00e8742813f0c841c992870806027c1a1424995822a640378ab4848b10dc544410ba242455c908967d2cfe2aec53b810b153108ee908967d047509060d0806f1116341a11fc23f0f862b5c2578abc847f1c8403d8231153a075453d423183421262117ca7902162b2a113cc23224e0e4c2c8845f080610049e1821504f208cc3b18344844b2214449913e832720bc442856a82d70c6c9154045a1ca0cc4022816b0482064a107c29f17ed082607a80e083fb1aa493a84bb057907be265876c83d713c49e082ee83d319dc33f838a83cb1beca1483750e89075631981d5142a21e4330871a83c316d489541d991de222c9bf9219227d0116150861f008a4684aa741d786be0ad464841d5852e0f743198724839712242f441c9867a100c14c821b002d06e637784fe800f17ec2fc85f7279e001ca0641b58d3e1a745b240e181c22f520d9c6b110fe223495f94f68343471c0d041b1911606863aa856a81c303845f18be1095e2f42070c0e117a106769078835238e1d5416c40e1833a2f7c07080a517ae2f840d08bd48357578c0d1c86d04bd06765eb819d152e08645f0876917ba1cfc1ff8a6d0d4a0f345ec883b110622143ab8759241e14049a68a1881c303845ef8769003a2f72070c19d152e2f5c10c84ab01c2097c1ea834717c21a5c5ad8393106d03861668bd50ed22f5c0ce8a9709562f441a3821917c21a5c49f894316b60e4c38d887f10f2220c442883d23da1d5c3ac91fb241e1024335850b08b6122c070873a833b2f545f0819d014a128c5e88bd723f620b444181a117be1da45ee8a6d10762f620d0c4a323f620a440a81e127021c1c470419d8a62067431c95dc833b1da45ee404380862e940bc804302022e92021c19d0086067e35280b506210676021818b879204ca021c0431a1633dc2448ca080873034021829716820a4c30e8313033e062c0ce81aa8317067c6068043052e2d042f182930642344434f871911de4ac444088351bfe06841c687c31a0a062c0d181b119fd062e688869f0086178c38c887f033e303414c829b064228345088f6b0a02146467b8ccf2b0a0434252874f0f36483c0c541b18d4a0c4c30e895d0b22555c11981ab82a20afa0d1c6a30b8e25720d0cd110d3e010c2f1871910fe1f3460688ef0fce0c849588643052e1004201895907620d0a0cfcc0d00860a5c5a08d0f1a22178ca7b887f0f9a50f411982bf06260a4c30e815183860b0a021cc0d1a2205443ee888129f20cf45a080431a1e44ac62f40439a224f4c685819d008620ec67f419d879a58a4189863b067209941b041978d3e54da0a8cc0d1a221a7c0a89537067905464268c0d079a0f3c5a0829d032e342c0a88d050a8a06720a8cd110c22054490b419d9a22188c650890f18bd065e5a08d112c5256fc6508c5f0a8a18b44874195832a064a0c6c6c1029e1a9c194839f237627842e691ad04c105e60bb874482a3189c65041338e8a0042093c69f2891046e361815081b711ac0bd802081a3349c17c8c7c805f09fc5ee402b805600bc11840a7848606acb4d409996422fa46548527194902560739258810b03440938098809305dc04283cb012a14ec3a2863b00920fd403d9108812b0f2c02483cb010a08fc0bb8745012a1b9caad8d33044d025604a808502ee1d1411f861d06720d4469983f500f6029c7c98e4f06e23f94ab093830846036cad040a786521ab41fa807b2ae20e14727811b09dd025604281770e8a0f2c30e8095073a029c09585bf0ca9029e0bb87452ac1025636683290dce556cb469180810b0f2c1a380850d92569431c8713047e1ab409a854123020d440bc861d0d5a029c11f861d244200b401240858c720d1c364823f049209140bb83cb026a05e40c69221044a)) (q (ReplayFast.packedGroup 6 0x18ec01440df8c7200a206dc61d0051034e30d802881a3173c01440c78b9a00a2061c31b005102fe1898028817b0c6401440b38cb200a2050c65d0051025634b869f028102261cb83910281018e28c818c80c30f4404440518e26031a022c687017d00ee0e38c1a805f458c1d985e305bd005e01d801680530114030802900a2018c1ea8095185600bc12f409580a20f540148c65267a2d4a031c0610052018c5b48c651791018e030802900c630ac3a380fe80c7034434f8095110a1d64441875700c2014403184d5014208649078403080a0e441c7839301de116c632895f12c24cfa050c06118ca304a04ac71b01a1018e63280d10d3e0144050895f12c2304c5fd81a1043206741a092f10fce100c20285030a0e21e41c780ef23da596424f406180a202840a480d0808b04e41e5801124fa1d2a014c051014203441ec8beb00a200a4050852f01c100a6014888b0eaa034405091b710760f240088c6d008a1d2a014c0510e420f640cf802880a301840318051012714c444d8c0480a302540308063014203440288bc9016646dc5bc405181a20284030806300a217a404a814f055a1a5c3a084d5017a30ac19092f110fe21e43e69157287a024c1c9823300e20d0c63a8c1b14ae3f7c69c947d252e04b205ec0d1014217a434b86b1226606c4059c0a1055a2904908816318e9025603084ab067201443a0806309aa053c1e0822280a3018404a85190d4a3abc2559235037e07043a38050812b018403185190d821d1c158814f04a246ea031c497011501860308acd01a202841a08aaa80c302cc04a80630bd2025403082b5191d0186050806101a202841a08b6701a21a7c0bb8b7880c7018c28280a101a2490c35a869716ce06844e289c1106a21ac43a40638da21d2c36483f100c502ce05080d10166339c037823117f60f5c0c88866816702840688341014203440558c7e812b02846318cd50946486c416888301a2025438e40b1a9f20f441c9943d013e093c20082710f0e08543e3830c8143181c67840958dc20342049c74701a200440378b5329f20f2c5e44091a79e08dc2e18123028e056c010405d8d36128c38786b510be0174409859125724e02042c4a30d6a0e2c1c1813b071a136c40c898280d3128c947406588e211cc620406399ca00442d08b2f1992064c90f83cb07922e54a7c8bfa80c332ec1a08c3a809f305c2448bf0809b18440f14047982e0f4c6974039849a15da01acb7318aa316c0f88c5280534bac9a085e880471b0c9e786812b1a38540d2400d837604ca002c00d004600a4002800301c63a948138fb71ea2039c00886f90df6411c0af82791a6d008e0148005001a000c07186c31bb23a948138fb70072039c00886f90df61bbc823815f022609e453080350eda4114011859d1df630947f84035877606540c44029a286000c071803502e600140068fb71ea200443a580290dc900d68a18003001a409c008874b0c863a9407380e3006a51f4a3f83a912fa099c143901d20220b3c3e087c5061900d6001800d00221d2c01480051f6e0ce4ad081391ea100a61ea83d1262e097a011c1db1a89001601481c500060034813801100461d2c07180051d4a045c6a28efb06ae0d540f980a10b6e066a014c2550047038c001800d204e00140088ea51bb21bbc0118d451df607cc0e284bd09dd008e0068003204e004407186f9208e376437786e3000a05b42a6836d06ca40740318047010a0b3c820958f05ee15c417a8a80800b00446ec81c7000a06e48224005838e41146ec816d09fe1ab400283a8801b000c07183fb0022003401181c7039a074c01a8ffb1e1e1bbc050947f01a5008e00183fb0022038c0118e1b06ca00a42a390b9037207dc25e81c48053038c011837106ca000c1fd800d002205b406f90bb06da42241378eb701ca00e470d947d07520a1c8098229009a00a4275815f02ca53a485c90b5040207aa014c00307f63adc00680e300460db4008816d01be42ec844826f07520a1c8098229009a51fc014404d87f642240728f0f01da0244a0a85990185008e006800307f63adc072801101c63f4c0ab804f043e1e943c680652176013437781e928fa51fc140802300c1019606f817300c352dc7b7404d82ae000c1fd8eb701ca0034027821f0f561ea401c8e1b00d200440718591009a057c53094e704de41b4844836104560d5c1aa80b11372516cab881b708261b342c3404d82ae087c3d2878d0f52013437d91990e96099c12d855f27b6050c22c90b509aa461c859404f82ae039401c801107f6038c29e90b70df60a440309199025242ec143828109c6404c844965f2169003600180e30d5a00d41cf800c806b0fec70d81c703a242e427f8fd2801b000c19c83fb1d6e03940068d4902723dba006c003001a14f40af400d8436000c008874507f63adc0728e1b01c605ec00690bb08ba42e41ca872d098242d4859813d20da12d41a94003a07e038c00190b11c723b1c0088039009e001405e89c321d6059401a86e30df21bbc877823d04f2117c04a80930122400c78e8c2521d900d600289c321d60b04763874b28fa51fc01a861d2c0a01047c3822d1fc24a7c2a7806521de268c21490e680cb117c184404f809e013484a836d1fc1003614781e501b5000e8588339207e038c0758ec700063f8400680b320ea) (ReplayFast.packedGroup 6 0x49e00e80a10026086400e804f0e26049c1048013043230b45f882cd0182035c5b684370a6a2ff42828f2725ca0bf482e40d7802603041ea82cd06720e4c09681650f3e51fc06b8efc82cb05c481a412d802603041668b57025a3c5c9ad9038825b1e7ca3f905c824f1b245f88c2d01be1c4c009812d10da14d412f80c1086e2db406d839301463c6c3cf8f00809f3194027804d1ae6319430894f7110a1d64093828d043216bc0d141278c2253dc43f883d0d2e31941c9959d17b634fc1e681aa806f2e640a28b84803b0594093801d0c22319400983a727a622044429191100e1d640bc83d5060e551401b966f0432084c5f48951042e30020bccc6504120e9c9e9887922ae004ca1b86032c3a314a0b5caff15f2120c57b416580ce0072093c01d0217042c61f84911951042e244848518cd01361af8c65009a12245f7404d824e004c085804d03963272093c12702ca32720b1c48318b5049e0858c65024e4bdc0b1816589120d7a093c10b18ca35cc093886d02c5049e308812682c727245f789cb08fa2c8a0aad673068230f2093d67303ad043e012834682173204248835e8203025438d40d9817e4dca05ec745221100c61e482a1006206b40e84031817a0284150816b0062036419880a101da1c5405a854681b31c5405080eb284656dc06c40a185420f249df818a801758340058b46813f082c050408f97ce2c7c4d689b108f900b6070897512f211f45884013805a004c0c58c650025022e13f80e08027004c0458a9900b3120c070402d856600b400ec165003a14d2016c059005a004c159808f04890166159871500b2034c09183310d8607f202cc02d048a0164145809f15222b4c0938ac8813f091434e883b10f24484908967d04765124117402d848a004c550828b159e00b4021405980fe01640798013048a2a8454e84af0215023e54e823f04810166009824500fe2a6c54e804586820382016c3411561004e01680130116042c2418ab08027004c0168179008900b602c802d01161244553402d848a016400980ed15b21a5c0168a7b154e0924085402d811e0d1c06d8713017e05b4016841d08e9023e1228059002603b456c8a8d011e29ec0ce8ad504021acc2c882cb154d023e2cf824480b3004c04582450342064c43587cf243e016404f810b08e6081404788ab14e21a7c978865110f219ac25484a723da4bd40c3810f01b603b45418393287a449c61183430466142c2c880170ace08d453f408f82160164122808f0cca0254a1c861103e5023e00982450116042c2398059034221ac328866b021e03b410085910216120c5438c23155901660098245011e064c90f873306520f2c1a381350942537ca108d7300b2042c080820509a10406122810b034e50e430a8a7e811f004c122957f011e0ca41a384a1013e042ca1c86150c22016453f409f848a064c90f809e811f09140c9921f011e027e26882050215023e009808b02161224122957f14e21a7c45580df01da174c54183cd013d004e009824500220f2c0808739079a023c0aa8a8d1186231c56281f915b10556047801302021ce41e6886d048a05540b18a79114e22ac0fc8a8282c70f340b14155811e0404122801107962a2c0a09243150d023e00981010e720f3400883cb10da1b240aa81d914e206dc1228611011e042a0ecc0130d9221b412280110796040439c83cd02aa1a7c0b18a79036e584c43c91ed244a29d20dbc5350259058e485824482ab09145468a7b2a8a18543088ad301be06da080c01300220f2c12980130116042c4368713048a02546c780db02c6037c05183cd097e04041028193013e487c2688a8282030914546890b14f5027e1228473040a4b9c0d081930ca2061c0c287e70f9e487c25383af09a20a644538a710e9a1e0404f40138022022c0d781c3038206ec0098d9d1b9a37a40808d68802700440dd81c1038606bc04580130a6e05548058ed31f3a040610d8103274e5292009c245002204040e1808b008a2a54558801325e2186432f887f107e1f341148a84808b09141e9806f03b22a32009c67f048a004408081c301162a5455892f10c3221fc41f87cd150a08a400985190a720112114ca9515e650f41198d8f03d1002e190869f07a6002a039c3d303b1001e1318007223e4f3c480843f01d619fc2898072844f1a5c4c142238a7239ca0b4c6a102d100a61138028843f4f0c0144007800e00a20d3c1a70051072e32181ca82d705ac014406380c600a2024c04900510266321809884030a24014400f801e00a206ec64301b9007600e802883e709a401441ebac0e00a20f4c2bf0051079615d802883c7195c01441db906200a20e9c82700510746b028028839b1bb401441c58f5a00a2097c12f005105660ac8028824b0494014412b825600a20dcca69005106de98880288363096c01441a5881e00a209fc13f005106761938028810f021c014407780ee00a20cdcd3300510656918802883234c5c014418dac5200a20c4d54d0051016602c802882f747140144173abc200a20b6c41f005105969d9802882c74edc014415f8f8600a20aec5650051055e8fc8028828f1c7c0144143893a00a209ed1d3005104b68d28028825316e401441238b8e00a208bc6430e8d044e2de802881db1cfc01440eb8ca600a2073c64f00510396324802881c7))) (q (q (ReplayFast.packedGroup 6 0x52462f402d805a00540998019079e242c01a402d802a006458d802d18d1011602b8c72806b0f2c5bf402d802a1d1400c8c410912066a00ac07f002a0d7c1df8015000e024c0528c53186a21e48f69658802b001c01680df002a00d404c807f005a011461e9659105a220c02b8100808b068443588350d2e0efc35a8505258621e48f69659008900d600a800700fe00b406f8c3318b60fc404980a5006a21c4435913b0eaa53dc2f080a100ae03845b994f9162a05ec14e884f18ad00d604980a52252016200ac00700fe005416e8c5518b653dc34e83f1012621fc0528815107a00d435a850513060d1c1c684a12bb228f200ac00700fe00546378c37077e11cc0498879014a47b442a4015800e01fc01680df002a02948ef92f70146038200ac83b11061d5c43c91ed10fe205430a855b02aa51bc35a8505002a0122051c83b11061d5c43c915710fe20f440a86150ab6001c03f80a3187a2c44b3c83cf1216590c0498b6f063e19b40528139037a141400ad2c30b5616b400a920081471a74003802d01be2d9c04cd5db014901fe016803181da05cc003402d800e31940708611006200b497b83f3014a30cc251871d034221fc43c885723da21542f3807f00ce2dba03fc6110e161a7c190958513a230e2018c0310132584c43c915718ca0384033807f29f2122458b409998ca038434f806700ff2bdc48c891508f900c630880310cca1a7c033943916e500c697b80a52c2621e48f684892cb2314a00cc01900fe0f2489680310021021e1ec801280ff0064390811701fd016602b8b72803303841e980e10032089490f967f140e222a00cc10b0032004c02c80e10a5e317202cc0590662006400983d918ce086498f88910f4245140bf81dd018230fa00cc019004f46cc07040198132029435c872100fe0eac1e98087004e052c0af8c7718ba006461f409980fe2df439082ad01c2021c0a580990d6e31dc0af817516310266156809901c201fc5be879104022c6204cc721010e052c07083d300fe2df42c8811318ee1adc60a8791049a2c64044c3ed0319021e03f8b7d01c20c841e9899d13321ac434d8393022a50fc0f38c7110d21aa411985df010d01fe04484d518ba01fc070872102ee1d1419c852f0a12004a044c17700fe038419480a50796319c64083d32682223441e8057261e31c41c686991305016699e8b18809f0a2c05040338f5e0632015c033005501262828770808b25d44bc8a4680830f64118402f822e0042014c39316bd0076255839a8037128c90d88252585001e0038713086e0ca4033813907960124b2e40078026006c1e88711003a01041af800719ea2ebc6548a251442060ca1b832107261a6c23985a70fb61f7c8ab883d105a1f9407b852d0cd6046420082a71846147410a82712c7d001e00d8041003a004c1e88095005e0c84003802903064aba014cc97166a0924629400780260074020835f00360f4404a802f11de1f9c1c9840304260854200886b0052037c3898045030627e44fe886d07de55fc29a84d50956001c67786b30675011600e804106be004c00d83d1005e23bc3f3839308020c0401485a7046607a49c888e8805f0f445cc8183005d010600d8013003a013c022804117462cfc08e8d0c808308640208b0307b62e2a020c18304320f44a1b87df0f4207740208cbd01822d52027c013003600a40278059003a0224045cb8b09062df2044c219023e0e4c03cccbd0906320202cc0130432037c1e8801d193e2e8c68683ef0726100c06d80bf033a06343f580b31a06093490e85910c5a15d2027c01300360074022c149008a00dc1c9804d82c63272022c013029207d401bcb8309062dca014c01b003a004c6b9804d005221b41d58037091203a2020c393023d00de04a852702d60e4c0fa4029875600a434d95cf10da02645a38145166900a601b8bae80370074093801b0052010404a83e707de097c02287e70eaa497c0704045802608641f383cd080603f41e68013043210141828303080602241f381a1020220d443c853f23da116c062839312d225945f79659267d010601483e70052049c00d8013043200743898045086e010402c8be6808306841df883510f24b0c8f6804117c901161e6871318122fbc1f784370326068412f81d70f46201441a80c1261a14fc26b81de80530074009804f0052037c38984370a6a174a020c0a9068d00a6093801b0026007402780290082004c10c80df0e26028406d825f01460f540228b6117ce0e4c06081650f3e3bf2022c01307aa08640c9875908060e4c06240418052006c0098219003a013c06f87130142036c5f7825f0196028c0608efd03763c72014c01d0142022a00dc12700260074027835f0e260284600804107de006c21b804517ed006e0098be904be18d41e68c0112aa1a5c5b183930036303c07083bf0c32357c43f8885232a06043e6883d0eb219ac01488cd0805006e06d8b6307260f345f48c0108e620ec52b85f10ce222045ed8301052637fc00d815103d501060508041059a054a020c35f01421c4c36495f50a6a10dc5b183930956055c5f48013180211cc06f825f07aa18d406080d70422036c0518f1328fe51f40208c0f0d5201e4277824280830e4c41d8a570be219c44408bdb06020a4c6ff81b1003607ac02080a6824f007409380a1182d) (ReplayFast.packedGroup 6 0xa691d80028037005c00a86d10142305c654801b0272015c1e580031a3200ac2a18617021e000406d801719ea037c389809d03222d1c14b80548037005c67a801508e61b440508c170946071c35a8baf0d360e4c19083b5030a00bc00d8b470f9650d407895d280370054000801719ea128c38786b5033a063401c8d20802b005400d801719b2330c0168b908037005400b801b00322fda00dc017002a006c34d802f1912008459580150036005c000871301b602fc0b6819d00a2334c3598a57000655e466882cb0b22076a00dc017002a336200bc019000e000406f95db002e000c00d802589062fc200dc01b002e000c07a8059000e071c30c9339110221fc401883d00520d0423d894b03ae1a5c5f28025287100a6604822717e9006e02c8017000e000c02e80fd0126013430c83410052006a026cc2d16da073c5fe40259abe12a425382210cdd006e0eb967317dd005e003801700360094016c34709420c8c001402580b200b402683f3002e00041558347004a033c09e404d809a006c00b803702721a5c38c887f10f220f48ab806709a20c7c1e59179071a260c64381e10005019e00d8697002e00dc38c887f107a2ca44c1805d871a331a01bc619000500b60798017802a005a010c2490005005e00d8017000600842418b8080430d042418b82802f005c00d80010062025401080030682497c43f883d2252120c64e4021800200c400d81d70042295c00e8c8c8043000400d803103ae000c92f888110fe21e43e6883d23da50f411980210906321a010c01b0642000401881d70726186412387c91822486c0c28c23224e129c2c8850b043e33744f18c8b005a0dca00bc06d00ce006c01b801716522e3c66283cf0261005e01b8069000e019c00d8001006202541df887f10f21f3441e91ed22ae01741c98321287a53e41a192f5004223c45968103030e47ec11a866b094e449c285801680bb2e0457d84c7172500de03486c5003600040188095006e068402e403780ce01a401b85050d6a006c0f8912710d6471c89d875529f215ac59b406980ce006c0008031012a05040eb832100da01a40c98b67243e53e4591406999f62cf430a829480cf1b1400086a900c9006e000803100f2006c033801d00d101b6000819c80d300040ce8b2480cf019c00d86c5002a00041e7801d193e128c03486ad00ca32c434c806d00b9019e00a80668037000c00d8505002a120c649401b802a006c00e8c93193e32d459284a3079e01a4038807d00ae32c2038cc9f10d601b68e39225000501a635a8b8b22521a6c19095de8037006c033c01d1925006e00e86b500ce001c1f982ab000601a40e7801b02762e2c1088347004a063c067820680cf001c1f9800101be333464f8d030d6a15cc21a8cfd01a60a74007846d109e205c43884d9224e12841a38ba280cb04a40d292b30399017628286b5102621ac9c086d5086216440e64059800200c2017c3f1000d009e88884791da50006013810b0002004c1ec81ed004e042c0018121090a00ba025c52f182d01265d7833d182d01161c68846805b0a6414d8016804f0004003821c803331940cf80a08003042c013802d0032010c3128611005e584c6a78881190e21341568be7011e0f4c1f6800123b63262017c69f00ce2e0a011d1b30221006600c8023005a00ba01ad1b304bd00be01783c917d1008e033802d004601bc5c64023805a4f4c190887922ae1344011806f164d008e0168117005e0a749e9887f107a1a7c1f6803500de008c65f91290726567464a8071196d008e1f68023053a0fb401a806f008a32dc9e9887900ca47b4308870b24f20eb42954045a7a621e48ab9287092206ec0e181c120a23b3404d8f92806b4f4c440884d0d3e1844655862507a6485c8ed8ca2805b1c2c63280670032009c64b8b8517d21a7c9e9832110fe21e48ab84d116420fcc97b8c8909465614651886d01220372013c4850005008e9e7815b0b8600fc011402181262c7200ec483000500662488002802b024c0034003803200546428007003200546428003014a14c400e80df2bb9007600c8015190a000c05285312ace038497b8b19060e18a40338b7d064201b410683e88007005408580150032321400380150032321400191b101c1000e00a8019190a31746338c3f004e03b464085050006041c63b4003802a006464284d5000631c406981290bda4acc93a40038032005464286c518ce009c0768c810a0a317461f84a301be1c4c2a18699003a05845be9191065202041f881b1010a2c6412683cf052e18d416d83010796071409a8075004202e40014027802a00640b98c84803b0c8402e4015803a00540138012802b005400c802d01c20f5499e8b1a803b005400c8c69008a22143ac88830eae21e48f68c5f005a03844d089a5004e004c9078219080a100c13b816701de116c01a80a5003a2dfc1c9933e806b44bca374027805a009a00ec015005a03841e381330d820072016c02d002a006462f804510f247b40328854805b005400c8035002600b405286c1008a220443c880723da053c02483ed00e2310463c862d18be02d403286a50a3246ec29584310af605fc240923522a5012602288812322029401a8013005a0eac00c80151342035458d804b1216018c5bf4045802a0064978883b008a2dfa01ac0150032)) (q (ReplayFast.packedGroup 6 0x1e8400c8241002e097c01e8013005208642b4813b03be03045f8403d80020934908888f243a00f418f819917fa06e45f8403d8d42484444686b7007626bc02984a1007e2ff2019c0010b224844447921d10de222c89d8dff111a1adc09183d3006600f494394f90642061c0c28b4b2a3e05a44d7403d96062ee433e8002806700042c880092422223c90e886f049a063400a86b70c561be406380d10dee03ac07287e1002601d401980cd03fe147c03b81c102f900ae00c802b07a6302c5ed81b505ba12b2015c019005633f46818ba3181618ac35b8c1523b24d9435083210f22228c33a938d1116547c208810d0fee44ec2ac83af012e00f2015c0510056476440f85e311162e6c4968c0280a32e740398bda809b465c009402b8d6e18ac95a881f26bd0036015800c8047008c00ec01d0011012634e869f001d009e1e5813924fa002a008c6f90022009c00640118df200341d08001018e01d437c81430d4a011c27783110dfa04141d180770092134c0d48207019a004407c404980021be40a180470d4a13bc37e81230d861d9c8dd802a802300040248003009600440a781c103a5012e00380170086064c1918341243e19cc01b84d100610036006800927da1cba003c0072481010e00380428093001c03d4047800e02d201fc00709e900ee0038f6a8073001c3a24037800e2ffa01ac007192900c60038b32805f001c593402d800e2fca014c00707e9009e00385388047001c6604021800e2e3200fc007183d006e0038b4c801f001c5dd400d800e002c361800f0002050c00680830b821a9405a80b709820af40ae8333066a4ee405c86a501b6030c02d81470299003600580010a460032007d3ed001d003603b811a8017001c00187450036007c0568009001a002a00fc0070e8a006c7698007004d006e0038029000e007c010801b0e8a0024011853309aa00ec3178f588047001c00f80210036071c3a2853309aa008c60d8f588047001c00d853309aa007c3a2851b007636740118f85086e482ca8e809e8047146c28b80010256042200fc007003e1d140118f3f00530704099401f8046001c00f8027838604ca00fc0070e8a006c00f80211f86009c7d78e9d03de001c00f874500423f0c00d8027294a3eba013c1f703f63baa00fc007003e06bc099401f804e001c010801b0e8a00241018faf0052007a015c0070a6500a60038203038e14cc51884d51fd203242608fe6804f008405d801b040e008e003801b029e14ca010c0070019006e00d80070a72001c3a293ec8037001c3a28539001f004c384800880171cbc26080268013002c3688009001d005607180d880130004004800b000a0054003800907da002c00080bf024a063401f82570a6601d4057401580160004063820100110016003815f07da1464255814f09ea15eca6d86e9038204dc0d481bf040e0014067815905ce10f4046400b800e0024000874506be002c00a91971832006c25583370d9e053c03584f90a2e04ba00dc00706be002c66d80031a5e490c67b40158006001c009800b1a5e002467b8061267a3062005c0a1000e0d7c00d800b002a004c96288930eb2222c89d888d0f9a1d141118020802b001c1af8009232e305c023833707da02f2005c35f001200548cb80030c3244ac70c88790c6244848ab800a802b001c1af81b3107a04cc3a280090002004c00c819507961644294801480430d7c0008c17086e2ebc34d80b080370d7c00d802100260f64962888b238e001c66c8cf50a6e02f401184731951008e0098009231e0f8c60b4021800e006c0049197008e0fb429980bc80370d7c001912b10f2448400d92c50025006e1af80030012465c895887922ae4484b3f820e801759fc5f44009800e0004004874506be0064af3800b1a5e305c5a386b10c664d5414b888f111a222c8c8883d2276036c02483cb00ae04e43738d19071a4d843048d210b221b340f1400b800e0064af380090266002c5a48c190796242c5d8400b800e0024099835f0032579c3588697079600dc95a863304be002c57f40178046021a004c00700360eacaf380170da2003c0048b470da2003c0038d2f0002018c0ba8bae8013008400485c0804357ac0ea8b35004247aa00dc6d1001e00d400d8c01000e305c60c967d004346dc001401b802e1b44156800e802f005c00d801917ee30040558c168037005c00d81d5165602ac59a401b99b22d1c35c87910041005e0038d2f19b633dc0bb8bb10d3e00a2007c35f001e00640098017003633d466c8c1701f600860bb8bae8037005c009801b198630048fa887b11162e643aa883b00ae33b200dc5f501562fda00bc007002634bc67b81491831003e003801306be0a2c0bb800f183234bc67b8bb1032e50da007c01305160054007804b19e900565cc852f16c5003e009828b001e14bc2578be8801f01cc60040078002005c003803106bd001e0038015002e1c4c00d86970d9200bc007834706521284016802b006e325ca7b802100be2cd40408cee805b003c1f5801509aa005c00d820f0005003e00a801b0d2e003c014801700323002007c01b0002071c00b8015005627e44fe8b9903f20f3c59a800f19da295c0ce8cee801f000400b8c9701be005426a802f0d92006c06986a900ca0a74677800f000611b4895884f110100ae00a801b0d2e) (q (ReplayFast.packedGroup 4 0x56605800d0082002400683d9143a20b400193090049001e000800b0072003c100800d002a000c00c8009000e120c64985ff193d005600c8003267221e4890801b002a012a00dc003267221e4890801b001a245c8b08c868037002c01c800f001a00461188011002d0056000800d001600e41e9815f1a0d00469e78028801b0004006800b00720a2c28c8023003a00b400780430d4e052401080130006001430c883f005d0036011800b0072006400780430326487c0068011105a220c99c80028023000423991fb10aa19cc01b84d1040200c2006c023006a0d04001400b8012003400582b100223c12007c17700020054091802b001e008c02180490e3621e48ab8019003e0524a7c8013003600040c481c303c900ae00080230dd61bdc075859106161084015813700ee000401580b9038204fa015c04709a500560bb8014805308c40208241009a005a00ac0010b2203ac091811301ce00ac00c8241002a2f045ed81750a5e2d3c009829d00520d840a881e880530004044401580020024089859101ca03ac37b81230dbe00ac00c82410df2034401d9211111e224490e87a110de09340198b6d183a00a40c6801507da004a00ac001031a0f3400a80bb038e08640ef813b02de092c9c881e880530024908888f243a21bc43284311122) (ReplayFast.packedGroup 3 0x7009e009c006801707a60044004808b001200340008a1d105a00440038017001600e40078321108e0e3400185e523ae290433284a9094e061c446888b11261f3489d87590906273c4e981c906850006000800d0022005c0058039002a004c0038ba302ea001459f40178012176c008c011001a0f4c037801717064584112888b243e281a00bc00d00e60046000800d001600e4007801116c22f9c3188019111648448f58bdb02be005a00cc75525e1005600a8009001a001c0058039001e0f6410c82250eb201142014015800e0034005803900120f6400a899b0fca003c42382192699)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32815 : (runProg 6 (evenMask 217) (s32815,get4 s32815 0) p32815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h40 h47 h64 h78 h86 h91 h96 h103 h106 h110
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32815 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7342 u64 64),(R u1 Z4 1)⟩,⟨Z749,(R Z4626 u109 109),Z749,Z749⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5559 u109 109) u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u117 Z2744 117),Z6402,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3877,(R Z7545 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),Z4932,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),(R (R Z5705 u102 102) u126 126),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2935 121),Z6733,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4238,Z7771,(R u1 Z389 1)⟩,⟨Z1182,Z5205,Z1182,Z1182⟩,⟨Z2242,(R Z5828 u109 109),Z2242,Z2242⟩,⟨Z3100,(R Z6945 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z612,(R Z4480 u102 102),Z612,Z612⟩,⟨(R u91 Z1388 91),(R Z5364 u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2649,Z6102,Z2649,Z2649⟩,⟨Z3412,Z7123,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3729,Z7421,(R u65 Z24 65)⟩,⟨(R u78 Z785 78),(R (R Z4665 u112 112) u126 126),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨Z2806,Z6474,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z212 65),Z3958,(R Z7617 u64 64),(R u65 Z212 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4978,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2083,(R (R Z5731 u103 103) u109 109),Z2083,Z2083⟩,⟨(R u57 Z2955 57),Z6781,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,(R Z4282 u109 109),Z436,Z436⟩,⟨(R u57 Z1242 57),(R (R Z5261 u103 103) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2282 106),(R (R Z5845 u112 112) u126 126),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3211,(R Z7008 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z681 78),(R Z4509 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1429 91),(R Z5394 u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2674,Z6176,Z2674,Z2674⟩,⟨Z3465,Z7173,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R Z7446 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z897 86),Z4690,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1813 u103 103),(R (R Z5662 u102 102) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2847 117),(R Z6562 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z301,Z4086,(R Z7657 u47 47),Z301⟩,⟨(R u86 Z1123 86),(R (R Z5010 u103 103) u126 126),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z5752 u103 103) u126 126),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z3028 121),Z6831,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4374 u102 102),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1310 u30 30),(R Z5291 u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2507,Z5865,Z2507,Z2507⟩,⟨(R (R Z3311 u112 112) u126 126),Z7053,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4537 u103 103),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1498,(R Z5410 u126 126),Z1498,Z1498⟩,⟨Z2699,Z6262,Z2699,Z2699⟩,⟨Z3539,Z7200,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,(R Z7486 u47 47),(R u4 Z152 4)⟩,⟨(R u91 Z958 91),Z4719,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1848 68),(R (R Z5687 u102 102) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),Z6646,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4198,(R Z7717 u64 64),(R u4 Z340 4)⟩,⟨Z1156,(R Z5037 u112 112),Z1156,Z1156⟩,⟨Z2219,(R Z5809 u126 126),Z2219,Z2219⟩,⟨Z3084,Z6901,Z3084,Z3084⟩⟩,⟨⟨(R u4 Z561 4),Z4407,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,(R Z5332 u109 109),Z1340,Z1340⟩,⟨Z2601,Z6010,Z2601,Z2601⟩,⟨Z3353,Z7086,Z3353,Z3353⟩⟩,⟨⟨Z732,Z4598,Z732,Z732⟩,⟨Z1573,(R (R Z5530 u102 102) u126 126),Z1573,Z1573⟩,⟨(R u53 Z2724 53),Z6330,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3596,(R Z7248 u30 30),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3689,(R Z7382 u64 64),(R u1 Z11 1)⟩,⟨Z753,(R Z4636 u109 109),Z753,Z753⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5563 u109 109),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u117 Z2750 117),Z6418,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3881,(R Z7568 u30 30),(R u68 Z172 68)⟩,⟨(R u68 Z1012 68),(R Z4941 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u40 Z2038 40),(R (R Z5718 u103 103) u112 112),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u121 Z2939 121),Z6741,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4244,(R (R Z7795 u47 47) u64 64),(R u1 Z398 1)⟩,⟨(R u32 Z1200 32),(R Z5228 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2259,(R (R Z5833 u109 109) u126 126),Z2259,Z2259⟩,⟨Z3105,(R Z6958 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4488 u102 102) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1392 91),(R Z5370 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2661,Z6118,Z2661,Z2661⟩,⟨Z3418,(R Z7129 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,Z7426,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4669 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u42 42),Z5581,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2810 53),(R Z6494 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4054,Z7635,(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),(R (R Z4995 u102 102) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2102 57),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6791,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4288 u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5277 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5849 u112 112),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7030 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4518 u103 103),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1446 u96 96),(R Z5398 u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2679,Z6202,Z2679,Z2679⟩,⟨Z3471,Z7179,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R (R Z7452 u30 30) u64 64),Z88⟩,⟨(R u86 Z908 86),Z4696,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1817 u103 103),(R Z5675 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2890,Z6582,Z2890,Z2890⟩⟩,⟨⟨Z306,(R Z4092 u109 109),(R Z7666 u64 64),Z306⟩,⟨(R u86 Z1127 86),Z5023,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u106 Z2177 106),(R Z5792 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6847 u30 30) u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4380 u103 103),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1316,(R Z5297 u112 112),Z1316,Z1316⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5870,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3315 u96 96) u112 112),Z7066,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z706,(R Z4541 u103 103),Z706,Z706⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5414,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2706,Z6286,Z2706,Z2706⟩,⟨Z3550,Z7213,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3858,(R Z7500 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z973 4),Z4726,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R (R Z5692 u102 102) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2920 57),Z6682,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4210 u103 103),(R Z7734 u30 30),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1162,(R Z5041 u112 112),Z1162,Z1162⟩,⟨Z2224,(R Z5814 u126 126),Z2224,Z2224⟩,⟨Z3088,(R Z6914 u47 47),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z574 68),Z4411,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1373 91),Z5336,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2609,(R Z6028 u64 64),Z2609,Z2609⟩,⟨Z3372,Z7096,Z3372,Z3372⟩⟩,⟨⟨Z737,Z4604,Z737,Z737⟩,⟨Z1593,(R (R Z5535 u103 103) u112 112),Z1593,Z1593⟩,⟨(R u53 Z2729 53),(R Z6348 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3616,(R Z7277 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R Z7401 u30 30),(R u1 Z15 1)⟩,⟨Z758,(R Z4647 u109 109),Z758,Z758⟩,⟨(R u1 Z1674 1),(R Z5567 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2755 53),Z6442,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3885,Z7586,(R u1 Z176 1)⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨(R u40 Z2044 40),(R Z5722 u103 103),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2943 121),Z6750,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4252,(R (R Z7816 u47 47) u64 64),(R u65 Z418 65)⟩,⟨(R u86 Z1211 86),(R (R Z5247 u102 102) u103 103),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2266 u42 42),(R (R Z5837 u109 109) u126 126),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4498 u102 102),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1406 32),(R Z5383 u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2666,Z6138,Z2666,Z2666⟩,⟨Z3425,Z7137,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7433 u64 64),(R u65 Z32 65)⟩,⟨Z859,Z4674,Z859,Z859⟩,⟨Z1765,(R (R Z5654 u102 102) u103 103),Z1765,Z1765⟩,⟨(R u53 Z2820 53),(R Z6522 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4060,(R Z7643 u30 30),(R Z250 u14 14)⟩,⟨(R u86 Z1104 86),(R Z5001 u102 102),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u121 Z2123 121),(R (R Z5741 u103 103) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),(R Z6805 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4296,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5283 u126 126),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2446,Z5854,Z2446,Z2446⟩,⟨Z3245,Z7038,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4523 u103 103) u109 109),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1470 u30 30),(R Z5402 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2684,Z6226,Z2684,Z2684⟩,⟨Z3491,Z7189,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,(R Z7460 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z938 u27 27),Z4706,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1827 4),(R Z5679 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2898,Z6602,Z2898,Z2898⟩⟩,⟨⟨Z328,Z4108,(R Z7687 u64 64),Z328⟩,⟨Z1135,(R (R Z5029 u109 109) u112 112),Z1135,Z1135⟩,⟨(R u106 Z2182 106),(R Z5796 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3052,(R Z6868 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z541,(R Z4393 u112 112),Z541,Z541⟩,⟨Z1328,Z5307,Z1328,Z1328⟩,⟨Z2576,Z5958,Z2576,Z2576⟩,⟨Z3323,(R Z7072 u30 30),Z3323,Z3323⟩⟩,⟨⟨Z711,(R (R Z4546 u103 103) u126 126),Z711,Z711⟩,⟨(R u32 Z1556 32),(R (R Z5521 u102 102) u103 103),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2713,Z6298,Z2713,Z2713⟩,⟨Z3581,Z7227,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3862,(R Z7511 u64 64),(R u68 Z160 68)⟩,⟨(R u4 Z982 4),Z4921,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),(R (R Z5696 u102 102) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2927 57),(R (R Z6706 u47 47) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4219,(R (R Z7740 u30 30) u64 64),(R u68 Z361 68)⟩,⟨Z1172,Z5053,Z1172,Z1172⟩,⟨Z2233,(R (R Z5819 u109 109) u112 112),Z2233,Z2233⟩,⟨Z3092,(R Z6929 u47 47),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z583 68),Z4418,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1377 91),(R Z5354 u102 102),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2623,Z6050,Z2623,Z2623⟩,⟨Z3378,Z7109,Z3378,Z3378⟩⟩,⟨⟨Z741,(R Z4614 u126 126),Z741,Z741⟩,⟨(R u91 Z1598 91),(R (R Z5540 u103 103) u126 126),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2736 53),(R Z6362 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3633,(R Z7297 u30 30),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7410 u64 64),(R u65 Z20 65)⟩,⟨(R u32 Z768 32),(R Z4658 u112 112),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1698 65),(R Z5571 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2761 53),(R Z6454 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3930 u103 103),Z7598,(R u65 Z202 65)⟩,⟨(R u53 Z1041 53),(R Z4968 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u40 Z2050 40),(R (R Z5727 u103 103) u109 109),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u57 Z2948 57),Z6759,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4267 u102 102),(R Z7832 u64 64),(R u65 Z427 65)⟩,⟨(R u86 Z1221 86),(R (R Z5256 u102 102) u126 126),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2271 106),(R (R Z5841 u112 112) u126 126),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6990,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z639,(R (R Z4505 u102 102) u126 126),Z639,Z639⟩,⟨(R Z1418 u27 27),(R (R Z5390 u109 109) u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2670,Z6162,Z2670,Z2670⟩,⟨Z3443,(R Z7157 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R Z7441 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z885 u22 22),Z4683,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1788,(R (R Z5658 u102 102) u103 103),Z1788,Z1788⟩,⟨(R u117 Z2834 117),(R Z6536 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4076 u102 102),(R (R Z7649 u30 30) u47 47),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1115 86),(R Z5006 u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u106 Z2166 106),(R Z5747 u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3011 57),Z6821,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4308 u126 126),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1288,(R Z5287 u109 109),Z1288,Z1288⟩,⟨(R (R (R Z2451 u103 103) u109 109) u112 112),Z5859,(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112)⟩,⟨Z3260,(R Z7043 u30 30),Z3260,Z3260⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4530 u103 103),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1476,(R Z5406 u126 126),Z1476,Z1476⟩,⟨Z2693,Z6238,Z2693,Z2693⟩,⟨Z3500,Z7193,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R Z7471 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z950,(R Z4714 u126 126),Z950,Z950⟩,⟨(R u4 Z1834 4),(R (R Z5683 u102 102) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2908 u104 104),(R Z6626 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z333 u103 103),Z4118,(R Z7702 u47 47),(R Z333 u103 103)⟩,⟨Z1150,(R Z5033 u109 109),Z1150,Z1150⟩,⟨(R Z2210 u47 47),(R (R Z5800 u112 112) u126 126),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3075 u64 64),Z6885,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4398,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,(R Z5312 u126 126),Z1336,Z1336⟩,⟨Z2582,Z5978,Z2582,Z2582⟩,⟨Z3339,(R Z7081 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z719,(R Z4552 u103 103),Z719,Z719⟩,⟨(R u32 Z1563 32),(R Z5526 u102 102),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2717,(R Z6312 u30 30),Z2717,Z2717⟩,⟨Z3591,(R Z7237 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R (R Z7530 u30 30) u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z989 4),Z4928,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u40 Z1937 40),(R Z5701 u102 102),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2931 121),Z6716,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4228 u112 112),(R (R Z7760 u30 30) u47 47),(R u68 Z372 68)⟩,⟨Z1178,(R Z5197 u103 103),Z1178,Z1178⟩,⟨Z2238,(R Z5824 u109 109),Z2238,Z2238⟩,⟨Z3096,Z6935,Z3096,Z3096⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4471 u102 102) u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1384 91),(R Z5359 u102 102),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2645,Z6082,Z2645,Z2645⟩,⟨Z3385,(R Z7117 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z745,(R (R Z4621 u109 109) u112 112),Z745,Z745⟩,⟨(R u32 Z1612 32),Z5554,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2740 117),Z6382,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3642,Z7308,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R Z7353 u30 30),(R u1 Z8 1)⟩,⟨Z750,(R Z4628 u109 109),Z750,Z750⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5560 u109 109),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u117 Z2745 117),Z6406,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3878,(R Z7551 u64 64),(R u68 Z169 68)⟩,⟨(R u68 Z1006 68),Z4934,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u40 Z2032 40),(R Z5706 u102 102),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u121 Z2936 121),Z6734,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4240,(R Z7775 u64 64),(R u1 Z392 1)⟩,⟨(R u32 Z1187 32),(R Z5206 u126 126),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2247,(R (R Z5830 u109 109) u126 126),Z2247,Z2247⟩,⟨Z3101,Z6948,Z3101,Z3101⟩⟩,⟨⟨Z615,(R (R Z4482 u102 102) u109 109),Z615,Z615⟩,⟨(R u91 Z1389 91),(R (R Z5365 u103 103) u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2658,Z6106,Z2658,Z2658⟩,⟨Z3413,Z7126,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3732,(R Z7422 u64 64),(R u65 Z25 65)⟩,⟨(R u78 Z786 78),(R (R Z4666 u112 112) u126 126),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1734 u42 42),Z5578,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2807 53),Z6486,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3967 u126 126),(R (R Z7631 u47 47) u64 64),(R u65 Z213 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4991 u102 102) u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u57 Z2095 57),(R (R Z5733 u103 103) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2974 121),Z6782,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z440,(R Z4284 u109 109),Z440,Z440⟩,⟨(R u57 Z1244 57),(R Z5265 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2284 106),(R Z5846 u112 112),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7015 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4510 u102 102),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u91 Z1430 91),(R (R Z5395 u109 109) u126 126),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2675,Z6178,Z2675,Z2675⟩,⟨Z3467,Z7174,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,(R Z7448 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨Z899,Z4691,Z899,Z899⟩,⟨(R Z1814 u103 103),(R (R Z5672 u102 102) u109 109),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2859,(R (R Z6566 u30 30) u64 64),Z2859,Z2859⟩⟩,⟨⟨Z302,(R Z4089 u109 109),(R Z7659 u64 64),Z302⟩,⟨(R u86 Z1124 86),(R Z5011 u103 103),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R (R Z5789 u109 109) u112 112),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6837,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4375 u102 102),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1311 u30 30),(R Z5294 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5867,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3312 u96 96) u126 126),Z7056,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4538 u103 103),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1499,Z5411,Z1499,Z1499⟩,⟨Z2700,Z6266,Z2700,Z2700⟩,⟨Z3540,(R Z7201 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3840,(R (R Z7487 u47 47) u64 64),(R u4 Z153 4)⟩,⟨(R u91 Z961 91),Z4720,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1853 68),(R (R Z5689 u102 102) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2916 57),(R Z6650 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z4200,Z7725,(R u40 (R u4 Z341 4) 40)⟩,⟨Z1158,(R Z5038 u112 112),Z1158,Z1158⟩,⟨Z2220,Z5811,Z2220,Z2220⟩,⟨Z3085,Z6902,Z3085,Z3085⟩⟩,⟨⟨(R u4 Z563 4),Z4408,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1368 91),(R Z5333 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2602,(R Z6018 u47 47),Z2602,Z2602⟩,⟨Z3355,Z7087,Z3355,Z3355⟩⟩,⟨⟨Z734,Z4599,Z734,Z734⟩,⟨(R u91 Z1590 91),(R Z5531 u102 102),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2725 53),(R Z6338 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3613,(R (R Z7256 u30 30) u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R (R Z7396 u47 47) u64 64),(R u1 Z12 1)⟩,⟨Z755,(R Z4640 u109 109),Z755,Z755⟩,⟨Z1659,(R (R Z5564 u109 109) u126 126),Z1659,Z1659⟩,⟨(R u117 Z2751 117),Z6422,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3882,Z7576,(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),Z4943,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u40 Z2039 40),(R Z5719 u103 103),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u121 Z2940 121),Z6746,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4246 u126 126),(R Z7796 u64 64),(R u1 Z401 1)⟩,⟨(R u32 Z1202 32),Z5232,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2261,(R Z5834 u109 109),Z2261,Z2261⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6961 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4490 u102 102),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1393 91),(R (R Z5371 u103 103) u126 126),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2662,Z6126,Z2662,Z2662⟩,⟨Z3420,(R (R Z7134 u30 30) u47 47),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,Z7429,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z4670 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1740 106),Z5583,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2817 53),Z6502,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,Z4055,(R Z7640 u47 47),Z225⟩,⟨(R u117 Z1067 117),(R Z4998 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5737 u103 103) u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2981 121),(R Z6792 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4290,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1268 121),(R Z5278 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5850 u112 112) u126 126),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3237 u47 47),(R (R Z7035 u47 47) u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4520 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1447,(R Z5399 u112 112),Z1447,Z1447⟩,⟨Z2680,Z6206,Z2680,Z2680⟩,⟨Z3472,Z7180,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3795,Z7453,(R u4 (R u1 Z89 1) 4)⟩,⟨Z914,Z4700,Z914,Z914⟩,⟨Z1818,(R Z5676 u102 102),Z1818,Z1818⟩,⟨Z2892,Z6594,Z2892,Z2892⟩⟩,⟨⟨Z309,(R Z4096 u112 112),(R Z7672 u64 64),Z309⟩,⟨(R u86 Z1128 86),Z5024,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u106 Z2178 106),(R Z5793 u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3039 121),Z6848,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4387,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1317,(R Z5301 u126 126),Z1317,Z1317⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5871 u126 126),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z7067 u64 64),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z707,(R Z4543 u103 103),Z707,Z707⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5415 u126 126),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2707,(R Z6290 u64 64),Z2707,Z2707⟩,⟨Z3563,Z7216,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3859,Z7501,(R u4 Z157 4)⟩,⟨(R u4 Z976 4),Z4727,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R Z5693 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2921 57),(R Z6686 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4211 u103 103),(R Z7736 u30 30),(R u4 Z351 4)⟩,⟨Z1163,Z5046,Z1163,Z1163⟩,⟨Z2225,(R Z5816 u126 126),Z2225,Z2225⟩,⟨Z3089,(R Z6916 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u68 Z577 68),Z4412,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1374 91),Z5337,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2610,Z6042,Z2610,Z2610⟩,⟨Z3373,(R Z7106 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z738,Z4606,Z738,Z738⟩,⟨Z1595,(R Z5537 u103 103),Z1595,Z1595⟩,⟨(R u53 Z2731 53),Z6350,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3617,(R Z7286 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,Z7402,(R u1 Z16 1)⟩,⟨(R u32 Z764 32),(R Z4648 u109 109),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u65 Z1689 65),(R Z5568 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2756 53),(R Z6446 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3886,(R Z7587 u64 64),(R u1 Z180 1)⟩,⟨Z1023,Z4949,Z1023,Z1023⟩,⟨(R u40 Z2045 40),(R (R Z5723 u103 103) u126 126),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u121 Z2944 121),Z6752,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4258,(R Z7817 u64 64),(R u65 Z421 65)⟩,⟨(R u86 Z1212 86),(R Z5249 u102 102),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2267,(R Z5838 u112 112),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6983,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4500 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1407 32),Z5384,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2667,Z6142,Z2667,Z2667⟩,⟨Z3427,(R Z7144 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R Z7434 u30 30),(R u65 Z33 65)⟩,⟨Z864,Z4676,Z864,Z864⟩,⟨Z1771,(R (R (R Z5655 u102 102) u103 103) u109 109),Z1771,Z1771⟩,⟨(R u53 Z2821 53),Z6526,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4066,(R Z7644 u30 30),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1105 86),(R Z5003 u103 103),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 Z2125 121),(R Z5743 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),Z6811,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4302,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5284,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u112 112),(R Z5855 u126 126),(R (R (R Z2448 u103 103) u109 109) u112 112),(R (R (R Z2448 u103 103) u109 109) u112 112)⟩,⟨Z3247,Z7039,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4524 u103 103) u109 109),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1471 u30 30),Z5403,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2690,(R Z6230 u64 64),Z2690,Z2690⟩,⟨Z3493,Z7190,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,Z7466,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z941 u27 27),Z4708,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1828 4),(R (R (R Z5680 u102 102) u109 109) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2903,Z6610,Z2903,Z2903⟩⟩,⟨⟨(R Z329 u103 103),Z4112,(R Z7688 u30 30),(R Z329 u103 103)⟩,⟨Z1137,(R Z5030 u109 109),Z1137,Z1137⟩,⟨(R u106 Z2186 106),(R Z5797 u112 112),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3072,(R (R Z6882 u47 47) u64 64),Z3072,Z3072⟩⟩,⟨⟨Z546,(R Z4394 u112 112),Z546,Z546⟩,⟨Z1329,Z5309,Z1329,Z1329⟩,⟨Z2579,Z5966,Z2579,Z2579⟩,⟨Z3325,Z7074,Z3325,Z3325⟩⟩,⟨⟨Z713,(R (R Z4547 u103 103) u126 126),Z713,Z713⟩,⟨(R u32 Z1557 32),(R Z5523 u102 102),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2714,Z6302,Z2714,Z2714⟩,⟨Z3585,(R Z7228 u30 30),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3863,Z7520,(R u68 Z161 68)⟩,⟨(R u4 Z984 4),Z4923,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),(R Z5697 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2928 57),(R (R Z6708 u47 47) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4220,(R Z7746 u30 30),(R u68 Z365 68)⟩,⟨Z1174,Z5055,Z1174,Z1174⟩,⟨Z2235,(R (R Z5820 u109 109) u112 112),Z2235,Z2235⟩,⟨Z3093,(R Z6931 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z586 68),Z4420,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1378 91),(R (R Z5355 u102 102) u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2634,Z6054,Z2634,Z2634⟩,⟨Z3380,Z7110,Z3380,Z3380⟩⟩,⟨⟨Z742,(R Z4616 u126 126),Z742,Z742⟩,⟨Z1599,(R Z5541 u103 103),Z1599,Z1599⟩,⟨(R u117 Z2737 117),Z6366,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3635,Z7298,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,Z7412,(R u65 Z21 65)⟩,⟨(R u32 Z777 32),(R Z4660 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1700 65),Z5572,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2780 117),(R Z6456 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3939,(R Z7604 u64 64),(R u65 Z206 65)⟩,⟨(R u53 Z1043 53),Z4970,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u40 Z2053 40),(R (R Z5728 u103 103) u109 109),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2950 57),Z6762,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4272 u103 103),(R (R Z7847 u47 47) u64 64),(R u65 Z428 65)⟩,⟨(R u86 Z1224 86),(R Z5257 u102 102),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u106 Z2272 106),(R Z5842 u112 112),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6991 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4506 u102 102) u126 126),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u91 Z1422 91),(R Z5391 u109 109),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2671,(R Z6166 u64 64),Z2671,Z2671⟩,⟨Z3445,(R Z7166 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,Z7442,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z887 u22 22),Z4684,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1789,(R (R Z5659 u102 102) u103 103),Z1789,Z1789⟩,⟨(R u117 Z2836 117),(R Z6538 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z281,(R Z4077 u103 103),(R Z7650 u30 30),Z281⟩,⟨(R u86 Z1116 86),(R Z5007 u103 103),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z5748 u103 103) u126 126),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u57 Z3013 57),Z6824,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z493,Z4310,Z493,Z493⟩,⟨Z1290,(R Z5288 u109 109),Z1290,Z1290⟩,⟨(R (R Z2452 u103 103) u112 112),Z5861,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3261,Z7045,Z3261,Z3261⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4532 u103 103),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1495,Z5407,Z1495,Z1495⟩,⟨Z2694,Z6242,Z2694,Z2694⟩,⟨Z3501,Z7194,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,(R Z7473 u64 64),(R u4 Z145 4)⟩,⟨(R u91 Z952 91),(R Z4716 u126 126),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R (R Z5684 u102 102) u109 109),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R Z2909 u104 104),(R Z6628 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z334,Z4120,(R Z7704 u64 64),Z334⟩,⟨Z1151,(R (R Z5034 u109 109) u126 126),Z1151,Z1151⟩,⟨(R Z2212 u47 47),(R Z5801 u112 112),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3077 u64 64),Z6886,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4402,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,(R Z5328 u102 102),Z1337,Z1337⟩,⟨Z2585,Z5986,Z2585,Z2585⟩,⟨Z3341,Z7083,Z3341,Z3341⟩⟩,⟨⟨Z722,(R Z4590 u109 109),Z722,Z722⟩,⟨Z1567,(R Z5527 u102 102),Z1567,Z1567⟩,⟨Z2718,Z6318,Z2718,Z2718⟩,⟨Z3593,Z7240,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,Z7531,(R u68 Z165 68)⟩,⟨(R u4 Z990 4),(R Z4929 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1949 u46 46),(R Z5702 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2932 121),Z6717,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4230,(R (R Z7762 u30 30) u64 64),(R u68 Z377 68)⟩,⟨Z1179,Z5199,Z1179,Z1179⟩,⟨Z2239,(R Z5825 u109 109),Z2239,Z2239⟩,⟨Z3097,(R Z6936 u30 30),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4472 u102 102) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1385 91),(R Z5360 u102 102),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2646,(R Z6090 u47 47),Z2646,Z2646⟩,⟨Z3386,(R Z7118 u30 30),Z3386,Z3386⟩⟩,⟨⟨Z746,(R (R Z4622 u109 109) u112 112),Z746,Z746⟩,⟨(R u32 Z1614 32),Z5555,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2741 117),Z6394,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3644,(R Z7333 u30 30),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R (R Z7361 u30 30) u64 64),(R u1 Z9 1)⟩,⟨Z751,(R Z4632 u109 109),Z751,Z751⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5561 u109 109),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u117 Z2747 117),(R Z6410 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3879,(R Z7566 u64 64),(R u68 Z170 68)⟩,⟨(R u68 Z1008 68),Z4936,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u40 Z2033 40),(R (R Z5707 u102 102) u126 126),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u121 Z2937 121),Z6736,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4242,(R Z7781 u64 64),(R u1 Z395 1)⟩,⟨(R u32 Z1190 32),(R Z5223 u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2248,(R Z5831 u109 109),Z2248,Z2248⟩,⟨Z3102,Z6951,Z3102,Z3102⟩⟩,⟨⟨Z618,(R (R Z4484 u102 102) u109 109),Z618,Z618⟩,⟨(R u91 Z1390 91),(R (R Z5366 u103 103) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2659,Z6110,Z2659,Z2659⟩,⟨Z3415,(R Z7127 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,Z7423,(R u65 Z26 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4667 u112 112) u126 126),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1735,(R Z5579 u126 126),Z1735,Z1735⟩,⟨(R u53 Z2808 53),(R Z6490 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3970,(R Z7632 u64 64),(R u65 Z214 65)⟩,⟨(R u117 Z1062 117),(R Z4993 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2097 57),(R (R Z5734 u103 103) u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6783 u30 30),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4286 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1245 57),(R (R Z5266 u103 103) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2293 u112 112),(R Z5847 u112 112),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3233 u64 64),(R Z7021 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4511 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1435,(R Z5396 u109 109),Z1435,Z1435⟩,⟨Z2677,Z6182,Z2677,Z2677⟩,⟨Z3469,Z7176,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R (R Z7450 u30 30) u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z901 86),Z4692,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1815,(R (R Z5673 u102 102) u112 112),Z1815,Z1815⟩,⟨(R u40 Z2878 40),(R (R Z6568 u30 30) u64 64),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z303,(R Z4090 u109 109),Z7660,Z303⟩,⟨(R u86 Z1125 86),(R Z5021 u109 109),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5790 u109 109),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u121 Z3036 121),(R Z6838 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z523,(R Z4376 u102 102),Z523,Z523⟩,⟨(R Z1314 u30 30),(R Z5295 u112 112),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5868 u126 126),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z7058 u30 30),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4539 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u86 Z1531 86),Z5412,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2701,Z6274,Z2701,Z2701⟩,⟨Z3547,Z7204,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3841,(R Z7488 u64 64),(R u4 Z154 4)⟩,⟨Z966,(R Z4722 u126 126),Z966,Z966⟩,⟨(R u68 Z1854 68),(R (R Z5690 u102 102) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2917 57),(R Z6652 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4206 u102 102),(R (R Z7731 u47 47) u64 64),(R u4 Z345 4)⟩,⟨Z1160,(R Z5039 u112 112),Z1160,Z1160⟩,⟨Z2222,(R Z5812 u126 126),Z2222,Z2222⟩,⟨Z3086,Z6904,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z564 4),Z4409,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1370 91),Z5334,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2607,Z6022,Z2607,Z2607⟩,⟨Z3357,Z7093,Z3357,Z3357⟩⟩,⟨⟨Z735,Z4600,Z735,Z735⟩,⟨(R u91 Z1591 91),(R Z5533 u103 103),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u53 Z2726 53),Z6342,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3614,(R Z7264 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R Z7397 u64 64),(R u1 Z13 1)⟩,⟨Z756,(R Z4645 u109 109),Z756,Z756⟩,⟨(R u1 Z1663 1),(R Z5565 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2752 117),Z6430,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3883,(R Z7577 u64 64),(R u68 Z174 68)⟩,⟨(R u68 Z1015 68),(R Z4944 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u40 Z2040 40),(R Z5720 u103 103),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u121 Z2941 121),(R Z6747 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4248 u126 126),(R Z7800 u47 47),(R u1 Z405 1)⟩,⟨(R Z1205 u22 22),(R Z5233 u126 126),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2264 u42 42),(R (R Z5835 u109 109) u126 126),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4494 u102 102),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1394,(R Z5372 u103 103),Z1394,Z1394⟩,⟨Z2663,(R Z6130 u30 30),Z2663,Z2663⟩,⟨Z3422,(R Z7135 u30 30),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7431 u47 47),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z4671 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),(R Z5584 u126 126),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2818 53),Z6506,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,Z4056,Z7641,Z228⟩,⟨(R u117 Z1069 117),(R Z4999 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5738 u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6795,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4291,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1270 121),Z5279,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2320 u46 46),(R Z5851 u112 112),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3243,(R Z7036 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4521 u103 103) u109 109),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1461,(R Z5400 u112 112),Z1461,Z1461⟩,⟨Z2681,Z6214,Z2681,Z2681⟩,⟨Z3488,(R Z7185 u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3799,(R Z7458 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,(R Z4702 u126 126),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5677 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2894,(R Z6598 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z315,Z4098,(R Z7681 u64 64),Z315⟩,⟨Z1129,Z5025,Z1129,Z1129⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z5794 u109 109) u126 126),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6855 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4388,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1325,Z5302,Z1325,Z1325⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5872 u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3317,Z7070,Z3317,Z3317⟩⟩,⟨⟨Z708,(R Z4544 u103 103),Z708,Z708⟩,⟨Z1553,Z5416,Z1553,Z1553⟩,⟨Z2709,(R Z6292 u64 64),Z2709,Z2709⟩,⟨Z3566,Z7219,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,(R Z7502 u30 30),(R u4 Z158 4)⟩,⟨(R u4 Z978 4),(R Z4730 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R Z5694 u102 102),Z1871,Z1871⟩,⟨(R u57 Z2922 57),(R Z6688 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R Z4212 u103 103),(R (R Z7738 u30 30) u47 47),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1165,Z5050,Z1165,Z1165⟩,⟨Z2228,(R (R Z5817 u109 109) u112 112),Z2228,Z2228⟩,⟨Z3090,Z6917,Z3090,Z3090⟩⟩,⟨⟨(R u68 Z580 68),(R Z4414 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),(R Z5338 u126 126),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2611,Z6043,Z2611,Z2611⟩,⟨Z3375,Z7107,Z3375,Z3375⟩⟩,⟨⟨Z739,Z4608,Z739,Z739⟩,⟨(R u91 Z1596 91),(R Z5538 u103 103),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2732 53),Z6354,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3619,(R Z7292 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,Z7403,(R u1 Z17 1)⟩,⟨(R u32 Z766 32),(R Z4650 u112 112),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1692 65),(R Z5569 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2758 53),(R Z6448 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3910,(R Z7588 u30 30),(R u1 Z186 1)⟩,⟨(R u53 Z1036 53),Z4951,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u40 Z2046 40),(R Z5724 u103 103),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u121 Z2945 121),Z6753,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4265 u102 102),(R Z7824 u47 47),(R u65 Z422 65)⟩,⟨Z1215,(R (R Z5250 u102 102) u109 109),Z1215,Z1215⟩,⟨(R Z2268 u42 42),(R Z5839 u112 112),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6984,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4502 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1412 32),Z5386,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2668,Z6150,Z2668,Z2668⟩,⟨Z3430,Z7147,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7435,(R u65 Z34 65)⟩,⟨Z873,Z4678,Z873,Z873⟩,⟨Z1782,(R (R (R Z5656 u102 102) u103 103) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2822 53),(R Z6530 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u86 Z257 86),Z4068,(R Z7645 u30 30),(R u86 Z257 86)⟩,⟨(R u86 Z1113 86),(R (R Z5004 u103 103) u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R (R Z5745 u103 103) u126 126),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z3002 57),Z6818,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4303,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5285 u109 109) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2449 u103 103) u109 109) u112 112),Z5856,(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112)⟩,⟨Z3258,Z7041,Z3258,Z3258⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4526 u103 103) u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1472 u30 30),Z5404,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2691,(R Z6232 u64 64),Z2691,Z2691⟩,⟨Z3495,Z7191,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R Z7467 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z942 u27 27),Z4710,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R (R Z5681 u102 102) u109 109),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R Z2906 u104 104),(R Z6618 u47 47),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4114 u126 126),(R (R Z7696 u30 30) u64 64),(R Z330 u103 103)⟩,⟨Z1141,(R Z5031 u109 109),Z1141,Z1141⟩,⟨Z2189,(R Z5798 u112 112),Z2189,Z2189⟩,⟨(R Z3073 u64 64),(R Z6883 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4395 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1334,(R Z5310 u126 126),Z1334,Z1334⟩,⟨Z2580,Z5970,Z2580,Z2580⟩,⟨Z3331,(R Z7079 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z716,(R (R Z4548 u103 103) u126 126),Z716,Z716⟩,⟨(R u32 Z1561 32),(R (R Z5524 u102 102) u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2715,Z6306,Z2715,Z2715⟩,⟨Z3586,Z7230,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R Z7522 u30 30),(R u68 Z162 68)⟩,⟨(R u4 Z986 4),(R Z4925 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z5698 u102 102),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨(R u57 Z2929 57),(R Z6710 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4224 u109 109),(R (R Z7747 u30 30) u64 64),(R u68 Z366 68)⟩,⟨Z1176,(R Z5056 u126 126),Z1176,Z1176⟩,⟨Z2236,(R (R (R Z5821 u109 109) u112 112) u126 126),Z2236,Z2236⟩,⟨Z3094,Z6932,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4469 u102 102) u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1379 91),(R (R Z5356 u102 102) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2635,Z6070,Z2635,Z2635⟩,⟨Z3382,Z7113,Z3382,Z3382⟩⟩,⟨⟨Z743,Z4618,Z743,Z743⟩,⟨(R Z1603 u96 96),(R Z5551 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2738 117),Z6370,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3637,(R Z7304 u47 47),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R Z7413 u30 30),(R u65 Z22 65)⟩,⟨(R u32 Z778 32),(R Z4662 u112 112),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1703 65),(R Z5575 u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6458,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3947 u112 112),Z7605,(R u65 Z207 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4971 u109 109),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u40 Z2055 40),(R (R Z5729 u103 103) u109 109),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z2951 57),(R Z6763 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4278,(R (R Z7852 u47 47) u64 64),(R u65 Z430 65)⟩,⟨(R Z1233 u96 96),(R Z5259 u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2276,(R Z5843 u112 112),Z2276,Z2276⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6992 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4507 u102 102) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1423 91),(R Z5392 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2672,(R Z6168 u64 64),Z2672,Z2672⟩,⟨Z3446,(R (R Z7171 u47 47) u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3778,(R Z7443 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z888,(R Z4686 u126 126),Z888,Z888⟩,⟨Z1793,(R (R Z5660 u102 102) u103 103),Z1793,Z1793⟩,⟨(R u117 Z2843 117),(R Z6550 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z289,(R Z4079 u103 103),(R (R Z7651 u30 30) u64 64),Z289⟩,⟨(R u86 Z1118 86),(R Z5008 u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R Z5750 u103 103) u126 126),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u121 Z3026 121),Z6827,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4312,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1296,(R Z5289 u109 109),Z1296,Z1296⟩,⟨(R u40 Z2472 40),(R Z5862 u126 126),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3263,Z7048,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z695 78),(R Z4534 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1496,Z5408,Z1496,Z1496⟩,⟨Z2697,Z6250,Z2697,Z2697⟩,⟨Z3503,Z7197,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3833,(R Z7480 u47 47),(R u4 Z146 4)⟩,⟨(R u91 Z954 91),Z4717,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u40 (R u4 Z1837 4) 40),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R Z2910 u104 104),Z6634,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z335 4),Z4190,Z7710,(R u4 Z335 4)⟩,⟨Z1153,(R Z5035 u109 109),Z1153,Z1153⟩,⟨Z2213,Z5802,Z2213,Z2213⟩,⟨(R Z3078 u64 64),(R Z6891 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4404,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,(R Z5329 u103 103),Z1338,Z1338⟩,⟨Z2599,Z5998,Z2599,Z2599⟩,⟨Z3351,Z7084,Z3351,Z3351⟩⟩,⟨⟨(R Z729 u47 47),(R Z4594 u112 112),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1568,(R Z5528 u102 102),Z1568,Z1568⟩,⟨(R u53 Z2721 53),Z6319,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3594,Z7246,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,Z7534,(R u68 Z166 68)⟩,⟨(R u68 Z999 68),(R Z4930 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u40 Z1981 40),(R (R Z5703 u102 102) u126 126),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u121 Z2933 121),(R Z6730 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z384 u104 104),Z4234,(R (R (R Z7767 u30 30) u47 47) u64 64),(R Z384 u104 104)⟩,⟨Z1180,(R Z5200 u109 109),Z1180,Z1180⟩,⟨Z2240,(R (R Z5826 u109 109) u126 126),Z2240,Z2240⟩,⟨Z3098,Z6937,Z3098,Z3098⟩⟩,⟨⟨Z595,(R Z4478 u102 102),Z595,Z595⟩,⟨(R u91 Z1386 91),(R (R Z5361 u102 102) u126 126),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2647,(R Z6098 u64 64),Z2647,Z2647⟩,⟨Z3388,Z7119,Z3388,Z3388⟩⟩,⟨⟨Z747,(R (R Z4623 u109 109) u112 112),Z747,Z747⟩,⟨(R u32 Z1623 32),(R Z5557 u126 126),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2742 117),(R Z6398 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3645,Z7338,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3684,(R Z7369 u64 64),(R u1 Z10 1)⟩,⟨Z752,(R Z4634 u109 109),Z752,Z752⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5562 u109 109),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2748 117),Z6414,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3880,Z7567,(R u68 Z171 68)⟩,⟨(R u68 Z1010 68),(R Z4940 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u40 Z2035 40),(R (R Z5717 u103 103) u109 109),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z2938 121),Z6740,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4243,(R Z7790 u64 64),(R u1 Z396 1)⟩,⟨(R u32 Z1191 32),(R Z5224 u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2249,(R Z5832 u109 109),Z2249,Z2249⟩,⟨Z3103,Z6957,Z3103,Z3103⟩⟩,⟨⟨Z619,(R (R Z4486 u102 102) u112 112),Z619,Z619⟩,⟨(R u91 Z1391 91),(R Z5369 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2660,Z6114,Z2660,Z2660⟩,⟨Z3417,(R Z7128 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7424 u30 30),(R u65 Z27 65)⟩,⟨Z811,(R (R Z4668 u112 112) u126 126),Z811,Z811⟩,⟨(R Z1736 u42 42),Z5580,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2809 53),(R Z6492 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4053,(R Z7633 u30 30),(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),(R (R Z4994 u102 102) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2100 57),(R (R Z5735 u103 103) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2976 121),Z6785,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4287 u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1253 57),(R Z5267 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5848 u112 112) u126 126),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7028 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4512 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1436,(R Z5397 u112 112),Z1436,Z1436⟩,⟨Z2678,Z6190,Z2678,Z2678⟩,⟨Z3470,Z7177,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R Z7451 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z903 86),Z4694,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1816 u103 103),(R Z5674 u102 102),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2881 u64 64),Z6570,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z304,(R Z4091 u109 109),Z7665,Z304⟩,⟨(R u86 Z1126 86),(R Z5022 u112 112),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u106 Z2176 106),(R Z5791 u109 109),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3037 121),(R Z6839 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4379 u103 103),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1315,(R (R Z5296 u112 112) u126 126),Z1315,Z1315⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5869 u126 126),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z7060,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z705,(R Z4540 u103 103),Z705,Z705⟩,⟨(R u78 Z1532 78),(R Z5413 u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2703,(R Z6282 u47 47),Z2703,Z2703⟩,⟨Z3548,Z7207,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3854,Z7492,(R u4 Z155 4)⟩,⟨Z970,(R Z4724 u126 126),Z970,Z970⟩,⟨(R u68 Z1859 68),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2918 57),(R Z6678 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4208 u102 102),(R Z7733 u30 30),(R u4 Z346 4)⟩,⟨Z1161,(R (R Z5040 u112 112) u126 126),Z1161,Z1161⟩,⟨Z2223,Z5813,Z2223,Z2223⟩,⟨Z3087,Z6908,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z566 4),Z4410,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1372 91),Z5335,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2608,(R Z6026 u64 64),Z2608,Z2608⟩,⟨Z3359,(R Z7094 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z736,Z4602,Z736,Z736⟩,⟨(R u91 Z1592 91),(R (R Z5534 u103 103) u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2728 53),(R Z6346 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3615,(R Z7271 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,Z7400,(R u1 Z14 1)⟩,⟨Z757,(R Z4646 u109 109),Z757,Z757⟩,⟨(R u1 Z1672 1),(R Z5566 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2754 53),(R Z6438 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z175,Z3884,Z7583,Z175⟩,⟨(R u68 Z1016 68),(R Z4945 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u40 Z2042 40),(R Z5721 u103 103),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2942 121),Z6749,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4250,Z7801,(R u65 Z415 65)⟩,⟨(R u86 Z1209 86),Z5234,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2265 u42 42),(R Z5836 u109 109),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6972 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4496 u102 102),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1405 32),(R Z5382 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2665,Z6134,Z2665,Z2665⟩,⟨Z3424,(R (R Z7136 u30 30) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,Z7432,(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z4672 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u102 102),(R Z5586 u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2819 53),Z6514,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4058,(R Z7642 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1103 86),(R (R Z5000 u102 102) u126 126),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5740 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2999,Z6797,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z467 78),Z4294,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1271 121),Z5281,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2321 u47 47),(R (R Z5852 u112 112) u126 126),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3244,Z7037,Z3244,Z3244⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4522 u103 103) u109 109),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R Z1469 u30 30),(R (R Z5401 u112 112) u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2683,(R Z6222 u47 47),Z2683,Z2683⟩,⟨Z3489,(R Z7187 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,Z7459,(R u4 (R u1 Z91 1) 4)⟩,⟨Z924,(R Z4704 u126 126),Z924,Z924⟩,⟨(R u40 (R u4 Z1825 4) 40),(R (R Z5678 u102 102) u126 126),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨Z2896,(R Z6600 u64 64),Z2896,Z2896⟩⟩,⟨⟨Z321,Z4100,(R (R Z7686 u47 47) u64 64),Z321⟩,⟨Z1134,Z5028,Z1134,Z1134⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5795 u109 109),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6862 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4392 u109 109),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1326,(R Z5305 u126 126),Z1326,Z1326⟩,⟨Z2560,Z5895,Z2560,Z2560⟩,⟨Z3321,Z7071,Z3321,Z3321⟩⟩,⟨⟨Z710,(R (R Z4545 u103 103) u126 126),Z710,Z710⟩,⟨(R u32 Z1555 32),(R Z5417 u126 126),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2710,Z6294,Z2710,Z2710⟩,⟨Z3570,(R Z7226 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3861,Z7510,(R u68 Z159 68)⟩,⟨(R u4 Z980 4),(R Z4732 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R Z5695 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2926 57),(R Z6702 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4218,(R Z7739 u30 30),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1167,Z5051,Z1167,Z1167⟩,⟨Z2230,(R (R Z5818 u109 109) u112 112),Z2230,Z2230⟩,⟨Z3091,Z6923,Z3091,Z3091⟩⟩,⟨⟨(R u68 Z581 68),(R Z4416 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1376 91),(R (R Z5352 u102 102) u103 103),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2613,Z6046,Z2613,Z2613⟩,⟨Z3376,(R Z7108 u30 30),Z3376,Z3376⟩⟩,⟨⟨Z740,Z4612,Z740,Z740⟩,⟨(R u91 Z1597 91),(R Z5539 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2735 53),Z6358,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3620,Z7295,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z7409,(R u1 Z18 1)⟩,⟨Z767,(R Z4652 u112 112),Z767,Z767⟩,⟨(R u65 Z1694 65),(R (R Z5570 u112 112) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2759 53),Z6450,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3911,(R (R Z7596 u30 30) u64 64),(R u1 Z192 1)⟩,⟨(R u53 Z1038 53),(R Z4967 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u40 Z2047 40),(R (R (R Z5725 u103 103) u109 109) u112 112),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z2947 57),Z6756,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4266 u102 102),(R (R Z7831 u47 47) u64 64),(R u65 Z424 65)⟩,⟨Z1218,(R (R Z5251 u102 102) u112 112),Z1218,Z1218⟩,⟨(R u106 Z2270 106),(R Z5840 u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6989 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z637,(R Z4504 u102 102),Z637,Z637⟩,⟨(R u32 Z1413 32),Z5387,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2669,(R Z6158 u47 47),Z2669,Z2669⟩,⟨Z3441,(R Z7151 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7436,Z35⟩,⟨Z879,Z4682,Z879,Z879⟩,⟨Z1787,(R (R Z5657 u102 102) u103 103),Z1787,Z1787⟩,⟨(R u117 Z2833 117),(R Z6534 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4074 u102 102),(R Z7647 u30 30),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1114 86),(R (R Z5005 u103 103) u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u106 Z2164 106),(R Z5746 u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3010 57),(R Z6819 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4306 u126 126),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1279 121),(R Z5286 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2450 u109 109) u112 112),Z5857,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3259,Z7042,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4528 u103 103) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1473,Z5405,Z1473,Z1473⟩,⟨Z2692,Z6234,Z2692,Z2692⟩,⟨Z3498,(R Z7192 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,Z7469,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z948 91),Z4712,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1833 4),(R (R Z5682 u102 102) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2907,Z6622,Z2907,Z2907⟩⟩,⟨⟨(R Z332 u103 103),(R Z4116 u126 126),Z7697,(R Z332 u103 103)⟩,⟨Z1146,(R Z5032 u109 109),Z1146,Z1146⟩,⟨Z2198,(R Z5799 u112 112),Z2198,Z2198⟩,⟨(R Z3074 u64 64),Z6884,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4396 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,Z5311,Z1335,Z1335⟩,⟨Z2581,Z5974,Z2581,Z2581⟩,⟨Z3337,Z7080,Z3337,Z3337⟩⟩,⟨⟨Z717,(R Z4550 u103 103),Z717,Z717⟩,⟨(R u32 Z1562 32),(R (R Z5525 u102 102) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2716,(R Z6310 u30 30),Z2716,Z2716⟩,⟨Z3589,Z7233,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R (R Z7528 u30 30) u47 47),(R u68 Z163 68)⟩,⟨(R u4 Z987 4),(R Z4926 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u40 Z1925 40),(R (R Z5700 u102 102) u126 126),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2930 121),(R Z6712 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4226 u112 112),(R (R Z7753 u30 30) u64 64),(R u68 Z371 68)⟩,⟨Z1177,(R Z5196 u102 102),Z1177,Z1177⟩,⟨Z2237,(R (R Z5822 u109 109) u112 112),Z2237,Z2237⟩,⟨Z3095,Z6934,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4470 u102 102) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1381 91),(R Z5357 u102 102),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2639,Z6074,Z2639,Z2639⟩,⟨Z3384,Z7116,Z3384,Z3384⟩⟩,⟨⟨Z744,Z4620,Z744,Z744⟩,⟨(R u32 Z1611 32),(R Z5552 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2739 117),Z6374,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3641,(R Z7306 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R Z7420 u47 47),(R u65 Z23 65)⟩,⟨(R Z780 u14 14),(R Z4664 u112 112),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1706,Z5576,Z1706,Z1706⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6462,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3950,(R Z7611 u64 64),(R u65 Z208 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4972 u112 112),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u40 Z2056 40),(R (R (R Z5730 u103 103) u109 109) u126 126),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u57 Z2953 57),Z6779,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4280,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5260 u103 103) u109 109),Z1235,Z1235⟩,⟨Z2278,(R Z5844 u112 112),Z2278,Z2278⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7000 u30 30) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4508 u102 102) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1424 91),(R Z5393 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2673,Z6174,Z2673,Z2673⟩,⟨Z3462,(R Z7172 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,(R Z7444 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z895 86),(R Z4688 u126 126),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1805,(R (R (R Z5661 u102 102) u103 103) u126 126),Z1805,Z1805⟩,⟨(R u117 Z2845 117),(R (R Z6558 u30 30) u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z291,(R Z4080 u103 103),Z7652,Z291⟩,⟨(R u86 Z1119 86),(R Z5009 u103 103),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u106 Z2171 106),(R Z5751 u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3027 121),(R Z6828 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z515,(R Z4373 u102 102),Z515,Z515⟩,⟨Z1302,(R (R Z5290 u109 109) u126 126),Z1302,Z1302⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5864 u126 126),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3295,(R Z7052 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4536 u103 103),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1497,Z5409,Z1497,Z1497⟩,⟨Z2698,(R Z6254 u30 30),Z2698,Z2698⟩,⟨Z3505,(R Z7199 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3835,(R Z7482 u64 64),(R u4 Z150 4)⟩,⟨Z956,Z4718,Z956,Z956⟩,⟨(R u4 Z1838 4),(R (R Z5686 u102 102) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2911 u104 104),(R Z6642 u47 47),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z339 4),Z4192,Z7713,(R u4 Z339 4)⟩,⟨Z1154,(R Z5036 u112 112),Z1154,Z1154⟩,⟨(R Z2215 u47 47),(R Z5805 u126 126),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3083,(R Z6900 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u4 Z560 4),Z4405,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,Z5331,Z1339,Z1339⟩,⟨Z2600,Z6002,Z2600,Z2600⟩,⟨Z3352,(R Z7085 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R Z730 u47 47),(R Z4596 u112 112),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1569,(R Z5529 u102 102),Z1569,Z1569⟩,⟨(R u53 Z2722 53),Z6322,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3595,(R Z7247 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,(R Z7538 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),Z4931,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z1984 40),(R Z5704 u102 102),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u121 Z2934 121),Z6731,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,Z4236,(R (R Z7768 u30 30) u64 64),Z387⟩,⟨Z1181,(R Z5201 u112 112),Z1181,Z1181⟩,⟨Z2241,(R Z5827 u109 109),Z2241,Z2241⟩,⟨Z3099,(R Z6943 u47 47),Z3099,Z3099⟩⟩,⟨⟨Z599,(R Z4479 u102 102),Z599,Z599⟩,⟨(R u91 Z1387 91),(R Z5362 u102 102),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2648,(R Z6100 u64 64),Z2648,Z2648⟩,⟨Z3390,Z7120,Z3390,Z3390⟩⟩,⟨⟨Z748,(R (R Z4624 u109 109) u112 112),Z748,Z748⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5558,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u117 Z2743 117),(R Z6400 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3647,Z7341,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32815 ok32815)
