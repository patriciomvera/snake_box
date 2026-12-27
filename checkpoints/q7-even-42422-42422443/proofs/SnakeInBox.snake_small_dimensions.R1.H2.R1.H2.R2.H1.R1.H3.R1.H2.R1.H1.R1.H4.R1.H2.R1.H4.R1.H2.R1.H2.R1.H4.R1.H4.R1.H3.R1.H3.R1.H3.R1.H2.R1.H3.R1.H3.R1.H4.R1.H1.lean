import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s31495 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195173) (lf 8560081965106489327636) (lf 155653)) (node (lf 99517413499043) (lf 1135024762902249558) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576082975) (lf 8412697176895033917484) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 1022438071625023508) (lf 843875) (lf 843875))) (node (node (lf 1646745) (lf 3260753) (lf 7010555466210603302938) (lf 1646745)) (node (lf 26941055082509) (lf 1035922479140667420) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 837769593765707830) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 1022435873809694758) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3408255) (lf 8117423167627042734118) (lf 14026940557)) (node (lf 797232803100295312) (lf 125351842578460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16040714439) (lf 9150512914241415659596) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 6936651388628737638412) (lf 811059) (lf 811059))) (node (node (lf 120409073868947) (lf 136348502523934) (lf 120409073868947) (lf 120409073868947)) (node (lf 136351522816152) (lf 1117005965339246622) (lf 136351522816152) (lf 136351522816152)) (node (lf 1549304248486510664) (lf 1135032458745348196) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 14093884496544902529086) (lf 5903651735997144842254) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204359) (lf 3408175) (lf 7010456384819777716246) (lf 1204359)) (node (lf 56628540203047) (lf 125351842578437) (lf 56628540203047) (lf 56628540203047)) (node (lf 516145) (lf 810743597954924590) (lf 516145) (lf 516145)) (node (lf 130307497435301) (lf 1022405086678351898) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 8560181047596826542106) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 1035926877187244060) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107521091) (lf 1026920778115612726) (lf 6107521091) (lf 6107521091)) (node (lf 1941613) (lf 891816086956720188) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 112159112134684) (lf 7674728343549600366652) (lf 12013756563)) (node (lf 12550824083) (lf 963864884028997662) (lf 12550824083) (lf 12550824083)) (node (lf 14027432137) (lf 1035940071998275660) (lf 14027432137) (lf 14027432137)) (node (lf 8389566565) (lf 7231844329804901122060) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569883) (lf 1135001673023848492) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 1117019159478976542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398278171) (lf 1022399588180606988) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195139) (lf 8560009904213916385294) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3440955) (lf 6936768487716607623190) (lf 1613957)) (node (lf 2751782949) (lf 138546787516423) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 9150512897748741242926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 1130524463084568602) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 25840603766799) (lf 3539303) (lf 7231970441589584003104) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 1116994970222805020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 9298077849736501100602) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 1022425980218163268) (lf 15906480301) (lf 15906480301))) (node (node (lf 84022336846697872777953286) (lf 9060614172) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148056213) (lf 918833285130780702) (lf 12148056213) (lf 12148056213)) (node (lf 14564352149) (lf 9298140911126400680014) (lf 14564352149) (lf 14564352149)) (node (lf 17114783975) (lf 7969786150348663422988) (lf 17114783975) (lf 17114783975))) (node (node (lf 18144022454287) (lf 100064484524086) (lf 18144022454287) (lf 18144022454287)) (node (lf 4094074909) (lf 9297942734051098345516) (lf 4094074909) (lf 4094074909)) (node (lf 68725718491165) (lf 1022398488803180558) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326221) (lf 7305766415188206534670) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335897) (lf 3260743) (lf 8560226081394077073430) (lf 335897)) (node (lf 1400875) (lf 113254932398108) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 837768494254080052) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899561) (lf 1022408385884373028) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1140973581) (lf 3391859) (lf 8560226086891635212320) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 113257214492700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 9150566947541339553850) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 5682236762817187397644) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972959257) (lf 102263507337246) (lf 5972959257) (lf 5972959257)) (node (lf 16577388711) (lf 963872580610506782) (lf 16577388711) (lf 16577388711)) (node (lf 12618104419557713788998) (lf 1144031961552912470) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072827) (lf 5682263785514463297550) (lf 2072827) (lf 2072827))) (node (node (lf 2214846489) (lf 1144026464464650316) (lf 2214846489) (lf 2214846489)) (node (lf 1135011022429913260) (lf 9297996777246626889772) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2089175) (lf 1022435872199081998) (lf 2089175) (lf 2089175)) (node (lf 3375389) (lf 7674539170375017906196) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 8117414150532183326740) (lf 155659)) (node (lf 125905692598437) (lf 1035947770123173978) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216607263) (lf 8486529189186280128556) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892579) (lf 1022407285433204758) (lf 1892579) (lf 1892579))) (node (node (lf 1006739467) (lf 3473751) (lf 7010609509406131847194) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 1144008871808172060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270279) (lf 918834387058524214) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 1022424879364341808) (lf 2056429) (lf 2056429))) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 7969840213335401267248) (lf 7674638256168252850316)) (node (lf 1466419) (lf 1117019159478976540) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 8412679180088710447180) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 8117243009348296425484) (lf 2023635) (lf 2023635))) (node (node (lf 119859250946194) (lf 139646903238686) (lf 119859250946194) (lf 119859250946194)) (node (lf 94905178124558541550665770) (lf 117655261069342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900403601495359512) (lf 1117019159479058534) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1148555360443678910) (lf 7010456380421731205134) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597579) (lf 3522863) (lf 8117261029244364079126) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1117018060839911524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 499745) (lf 7527109347266800336942) (lf 499745) (lf 499745)) (node (lf 1044961022799544484) (lf 1130494776270176282) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 8560280126788628873242) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1144013269854748700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698520779) (lf 1035927977370370102) (lf 14698520779) (lf 14698520779)) (node (lf 7584194605) (lf 972880880249536572) (lf 7584194605) (lf 7584194605))) (node (node (lf 83417800140907063963435012) (lf 113258757996572) (lf 8117504244514963456060) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 1135001672419213342) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107619411) (lf 1135019264605814860) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 8560009903114404757516) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477261) (lf 95665028186117) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 139646433361950) (lf 1548349) (lf 1548349)) (node (lf 104576584816600607743361050) (lf 1022408384273760268) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 8117315068041846112270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3350935) (lf 8560081966206000955414) (lf 581639)) (node (lf 7046766629) (lf 139647037456496) (lf 7046766629) (lf 7046766629)) (node (lf 125907840311491) (lf 981880383795314734) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 1022413883174158368) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81605370651179753903570950) (lf 3391851) (lf 8117414157129253093408) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 963882476215304220) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939107644646129676) (lf 927843785336537146) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 1044959921273897028) (lf 8523751535) (lf 8523751535))) (node (node (lf 118209782145171) (lf 136348502523932) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 98963563118622) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832836805) (lf 1135020364117442638) (lf 14832836805) (lf 14832836805)) (node (lf 16577781943) (lf 7969840193544191967244) (lf 16577781943) (lf 16577781943))) (node (node (lf 34636831121423) (lf 102262098051077) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 1022405085873045518) (lf 16980353243) (lf 16980353243)) (node (lf 3260687) (lf 7674728318260832927758) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187975) (lf 3457357) (lf 7010483408616565243930) (lf 1187975)) (node (lf 3959775243) (lf 7516438556) (lf 3959775243) (lf 3959775243)) (node (lf 8486466154191170060422) (lf 9150512901047276126260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 1022421580024102948) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214731789) (lf 3252619) (lf 7010555471708161441828) (lf 2214731789)) (node (lf 3288719405) (lf 981902372551442460) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 1035930176393625658) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 8117206980551277395980) (lf 7584161873) (lf 7584161873))) (node (node (lf 14563877015) (lf 113258623778846) (lf 14563877015) (lf 14563877015)) (node (lf 105015642742935) (lf 1144016568389681182) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384919) (lf 8486529214475047567450) (lf 14564384919) (lf 14564384919)) (node (lf 8389566557) (lf 7674512145478718750734) (lf 8389566557) (lf 8389566557))) (node (node (lf 2617548835) (lf 113258624057422) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 918828889500385324) (lf 4228341807) (lf 4228341807)) (node (lf 139652608213198) (lf 1022401787740766228) (lf 139652608213198) (lf 139652608213198)) (node (lf 3522845) (lf 6493974571253223391252) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 8117450179329202356244) (lf 548883)) (node (lf 8412526037914533249156) (lf 1117012562409111557) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551833775) (lf 9371972904725949218860) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731139018789) (lf 1130506870629826582) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3227993) (lf 8560136011600552755226) (lf 10403029131)) (node (lf 103915728511147) (lf 1035923578652311580) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012101) (lf 927841586313281590) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 936845487771353136) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 9059942428) (lf 7674728336952530599984) (lf 1812127763)) (node (lf 12282405043) (lf 138546787516444) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226540220488) (lf 9298122895628379537484) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056371) (lf 7010456379322219577356) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236557) (lf 918828887084204037) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124557991190806554) (lf 1135026961187029022) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885015) (lf 9372081023002843512934) (lf 16711885015) (lf 16711885015)) (node (lf 1040505) (lf 8117261024846317568014) (lf 1040505) (lf 1040505)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 7010483406417541988374) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 126452763590758) (lf 127005875298467) (lf 127005875298467)) (node (lf 13356277955) (lf 9371783754641110941742) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1130506870898262042) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835723) (lf 3457381) (lf 6936723457217891975200) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 1116992771199516700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 1144014369366868022) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 1130524465366270012) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147925139) (lf 125351036682247) (lf 7674737355146901635140) (lf 12147925139)) (node (lf 12685058227) (lf 918829986595848222) (lf 12685058227) (lf 12685058227)) (node (lf 1794259) (lf 9372081008709192351820) (lf 1794259) (lf 1794259)) (node (lf 8523800631) (lf 7969732107153134878732) (lf 8523800631) (lf 8523800631))) (node (node (lf 51129237020685) (lf 1144009971790233646) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107771) (lf 6641611587432091074604) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 1022421578413490188) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227913) (lf 7674638246268285353998) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3178821) (lf 8117414151631694954518) (lf 1630343)) (node (lf 1384615) (lf 1144050653250650117) (lf 1384615) (lf 1384615)) (node (lf 8412634141899923931268) (lf 9150611976940543574062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 1022421579755667488) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 113811198713999) (lf 3539307) (lf 8117423164328507850784) (lf 113811198713999)) (node (lf 105015240155279) (lf 112157702848540) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 8412679170193105797178) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 1044959921408114758) (lf 7449927759) (lf 7449927759))) (node (node (lf 963870386017198214) (lf 139647037456412) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730988573316399126) (lf 927841584031383582) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120960776290500) (lf 9372081009808703979598) (lf 120960776290500) (lf 120960776290500)) (node (lf 16712130793) (lf 8117423153333391573004) (lf 16712130793) (lf 16712130793))) (node (node (lf 34636696838159) (lf 963882479503720524) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570745373) (lf 9150404810258172526636) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810637) (lf 1022413881966198798) (lf 1810637) (lf 1810637)) (node (lf 3227925) (lf 7010438369321756573716) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3408207) (lf 7969714100451206758426) (lf 1187973)) (node (lf 11611234443) (lf 783720896249823260) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 1116991671688364084) (lf 4899528773) (lf 4899528773)) (node (lf 1007725) (lf 1044959919126413348) (lf 1007725) (lf 1007725))) (node (node (lf 5436088337) (lf 3375485) (lf 7674692301558441803812) (lf 5436088337)) (node (lf 62125695672361) (lf 1135024762163740700) (lf 62125695672361) (lf 62125695672361)) (node (lf 12322920481182758518798) (lf 1135009369001164858) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 111225344864161882050265136) (lf 6936642381429482881036) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1319065) (lf 119855693643806) (lf 1319065) (lf 1319065)) (node (lf 16711606425) (lf 112157702848542) (lf 16711606425) (lf 16711606425)) (node (lf 14430134423) (lf 1135026961187209306) (lf 14430134423) (lf 14430134423)) (node (lf 8389369917) (lf 6493929531958414721038) (lf 8389369917) (lf 8389369917))) (node (node (lf 8338730055520019054755) (lf 1135020364855738446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228309023) (lf 8412643133699505373228) (lf 4228309023) (lf 4228309023)) (node (lf 1777873) (lf 1022413882368851988) (lf 1777873) (lf 1777873)) (node (lf 3490079) (lf 7674566191972782178324) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 8560280123490093989908) (lf 1204357)) (node (lf 25841275035683) (lf 1144034161046044762) (lf 25841275035683) (lf 25841275035683)) (node (lf 139650796011694) (lf 1144008871808729132) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076771388835266596) (lf 1022431474689376278) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3359067) (lf 8560145018799807512602) (lf 11476787339)) (node (lf 97318390243469) (lf 1144009971319816220) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9298122883533751631926) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 855787289937690684) (lf 2056395) (lf 2056395))) (node (node (lf 14161191059) (lf 100064484048924) (lf 7969930285327948841008) (lf 14161191059)) (node (lf 12550856883) (lf 1144052852273938460) (lf 12550856883) (lf 12550856883)) (node (lf 12396716465226405969936) (lf 9298140910026889052236) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1126035161941164210) (lf 8559982881516640485388) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 33537051025429) (lf 94565516541957) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399583387) (lf 1117018059967332382) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777817) (lf 9372081032898448162936) (lf 1777817) (lf 1777817)) (node (lf 1024113) (lf 7231844330904412749838) (lf 1024113) (lf 1024113)))) (node (node (node (lf 565253) (lf 3473719) (lf 7969714098252183502870) (lf 565253)) (node (lf 8486322021408760414342) (lf 1135033558995271782) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161633475) (lf 9371864819434403758126) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 1022431474957811738) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 3408231) (lf 7674638256163890004000) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 927843783054671900) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132727140421) (lf 7896125300132025040954) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 1022431477373730878) (lf 15906676941) (lf 15906676941))) (node (node (lf 47830836387863) (lf 126452897726492) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996995733) (lf 1035923578652311582) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569923) (lf 9150548944137946316878) (lf 14698569923) (lf 14698569923)) (node (lf 17114800375) (lf 6936768482219049484300) (lf 17114800375) (lf 17114800375))) (node (node (lf 85837127663781805736280084) (lf 98964972896308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 8043564137036567134252) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 1022435872064864268) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 7674692289463813898254) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335877) (lf 3342661) (lf 7969849206241004863510) (lf 335877)) (node (lf 15637749925) (lf 1144052852743716988) (lf 15637749925) (lf 15637749925)) (node (lf 56630687948871) (lf 1144009971320356910) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 1022435873407041568) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 8117450185926272122912) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 963883575726948380) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 9298122885732774887482) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 1022438076188426328) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214797335) (lf 95666437472286) (lf 2214797335) (lf 2214797335)) (node (lf 12819292327) (lf 1116992771199516702) (lf 12819292327) (lf 12819292327)) (node (lf 120960776175764) (lf 1035945569556414550) (lf 120960776175764) (lf 120960776175764)) (node (lf 1024123) (lf 8560226075896518934540) (lf 1024123) (lf 1024123))) (node (node (lf 10551816850933027094542) (lf 112159112429644) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139100905971885) (lf 8043618180232095678508) (lf 139100905971885) (lf 139100905971885)) (node (lf 1794263) (lf 882783598934523918) (lf 1794263) (lf 1794263)) (node (lf 3211543) (lf 5903651739295679725588) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253521) (lf 3539279) (lf 6494001596149522546714) (lf 1253521)) (node (lf 12550758563) (lf 927836086473162780) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 9372062981116543303732) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 1022421580158320678) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3473789) (lf 8117360117232259432486) (lf 11879456911)) (node (lf 97318524526761) (lf 1117012562409111580) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040730831) (lf 9372080998813587701818) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 8117234002149041668108) (lf 974947) (lf 974947))) (node (node (lf 32437673631771) (lf 7516438533) (lf 32437673631771) (lf 32437673631771)) (node (lf 136351657132200) (lf 963883575726948382) (lf 136351657132200) (lf 136351657132200)) (node (lf 16577650839) (lf 9372081016405773746266) (lf 16577650839) (lf 16577650839)) (node (lf 139105000063164) (lf 7305586271203111387150) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 88255274378863047984037892) (lf 117656804786262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 8412679162496524402732) (lf 8523341855) (lf 8523341855)) (node (lf 14832771233) (lf 1022424877485293588) (lf 14832771233) (lf 14832771233)) (node (lf 3244321) (lf 6936768486617095995412) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 7010609506107596963860) (lf 548869)) (node (lf 125905692565667) (lf 1144031962022789206) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705567) (lf 981879284283686956) (lf 69823216705567) (lf 69823216705567)) (node (lf 811075) (lf 1044959918052671508) (lf 811075) (lf 811075))) (node (node (lf 1646761) (lf 3342673) (lf 7674638252865355120666) (lf 1646761)) (node (lf 33538393350157) (lf 94565516541980) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 9150422830154240180278) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 1044959919260631078) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3441023) (lf 7674737338654227218470) (lf 11879587985)) (node (lf 97318457409680) (lf 1117018059967332380) (lf 97318457409680) (lf 97318457409680)) (node (lf 13893165199) (lf 9298086866831360507980) (lf 13893165199) (lf 13893165199)) (node (lf 679987) (lf 7010438364923710062604) (lf 679987) (lf 679987))) (node (node (lf 120409073868939) (lf 138546786844677) (lf 120409073868939) (lf 120409073868939)) (node (lf 1531963) (lf 1135020364117164062) (lf 1531963) (lf 1531963)) (node (lf 1549287205854838808) (lf 1144039658134306916) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17114783983) (lf 6125012664882062114830) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1597575) (lf 3440943) (lf 7231817313704694988822) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 125353251962980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516129) (lf 8043600166933097791534) (lf 516129) (lf 516129)) (node (lf 1062977070778040516) (lf 1130491477735243802) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1155085) (lf 3539291) (lf 8117504225823265783834) (lf 1155085)) (node (lf 103915460010125) (lf 98963563118620) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107521035) (lf 9150611981338590085174) (lf 6107521035) (lf 6107521035)) (node (lf 7584194661) (lf 1022425979681292348) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 112159246352412) (lf 8117450201319434911804) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 1026915279751708702) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027432081) (lf 9150621000632472748108) (lf 14027432081) (lf 14027432081)) (node (lf 8389566517) (lf 7674566187574735667212) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888187405) (lf 1144008871808172037) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 1135033558256893982) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696388745191374922) (lf 1022401787203895308) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293443) (lf 6493992582353198022670) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122887) (lf 3473723) (lf 7010555464011580047382) (lf 122887)) (node (lf 3288670247) (lf 138547525812336) (lf 3288670247) (lf 3288670247)) (node (lf 11953940559313576148996) (lf 9298086850338686091310) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 1044959918455324698) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 43432789794827) (lf 3211625) (lf 7305757417884556427296) (lf 43432789794827)) (node (lf 91277957943850287122137102) (lf 1135009369000722460) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 9371864826031473524794) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413527748780) (lf 1022431477776384068) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84023517438318590189256710) (lf 136347495137285) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 927840484519739422) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832787653) (lf 9150611994532729618510) (lf 14832787653) (lf 14832787653)) (node (lf 17114783959) (lf 8117360102938608271372) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636831121435) (lf 1135007170581987382) (lf 34636831121435) (lf 34636831121435)) (node (lf 8389107765) (lf 9371729710346070769708) (lf 8389107765) (lf 8389107765)) (node (lf 1567320846287601692) (lf 675618016075104270) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3162383) (lf 7674701296663068655630) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598041) (lf 3293511) (lf 6051252716781923729434) (lf 598041)) (node (lf 3154485291) (lf 117653515780124) (lf 3154485291) (lf 3154485291)) (node (lf 127008023109831) (lf 9297996781644673400884) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425608) (lf 1022413883442593828) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731791) (lf 3424627) (lf 8117540257918819696672) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 1117005965339246620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 9298140900131284402234) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 5903597691702104670220) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268893333) (lf 102263641554974) (lf 10268893333) (lf 10268893333)) (node (lf 16577388695) (lf 102262098051102) (lf 16577388695) (lf 16577388695)) (node (lf 12618104419007622332438) (lf 9298276023513268551766) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089211) (lf 5903624714399380570126) (lf 2089211) (lf 2089211))) (node (node (lf 2214846481) (lf 963883579015348302) (lf 2214846481) (lf 2214846481)) (node (lf 138551150149804) (lf 7896125292435443646508) (lf 138551150149804) (lf 138551150149804)) (node (lf 2089167) (lf 1022438071222370318) (lf 2089167) (lf 2089167)) (node (lf 3391773) (lf 7969687075554907602964) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 8560136008302017871892) (lf 286731)) (node (lf 125906229502117) (lf 119854284357637) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911309487) (lf 1026915280557473836) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859779) (lf 1022408384944848918) (lf 1859779) (lf 1859779))) (node (node (lf 1812045835) (lf 3490135) (lf 7674692296060883664922) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 810743593928343580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 9150503894947532996662) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 1022425978875985968) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 3244417) (lf 8117414165925346115632) (lf 1204243)) (node (lf 3691421747) (lf 1135033558256893980) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 8486466156383682871372) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 5903651734897633214476) (lf 2023603) (lf 2023603))) (node (node (lf 119859250946186) (lf 139647037456414) (lf 119859250946186) (lf 119859250946186)) (node (lf 94905178124558541550665754) (lf 1135024762163740702) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1549304248486395928) (lf 1135033558256975974) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8523849841) (lf 7231817309306648477710) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1335443) (lf 3309873) (lf 8559982887014198624278) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1135032459349426276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 401441) (lf 837765195719196718) (lf 401441) (lf 401441)) (node (lf 1062975421309026468) (lf 1022413882771505178) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 6125057710773940551712) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 837769590141796380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 9150620988537844842550) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 1022435875286089788) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182728842672787832836) (lf 117656804573212) (lf 8560226102284798001212) (lf 10182728842672787832836)) (node (lf 11363716799950764785700) (lf 1144008871808172062) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6107586627) (lf 1144026463994773580) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 6936714439023520940044) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521677) (lf 95666438012974) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094124085) (lf 1135043453861691422) (lf 4094124085) (lf 4094124085)) (node (lf 12765696388194831515674) (lf 1022413881831981068) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 6936768483318561112078) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3473729) (lf 7010609507207108591638) (lf 1171591)) (node (lf 7046832169) (lf 1135043453861691397) (lf 7046832169) (lf 7046832169)) (node (lf 15369543875) (lf 9150566940944269787182) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 846764697520144416) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723237347941498886) (lf 3441003) (lf 8560136014899087638560) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 981896874993221660) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082829) (lf 9150512904345811009594) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 1022431477910601798) (lf 7584211023) (lf 7584211023))) (node (node (lf 819738705199775878) (lf 138547391594524) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512784544503578662) (lf 1144013269854748702) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832836757) (lf 1144027563506401358) (lf 14832836757) (lf 14832836757)) (node (lf 16577650871) (lf 8117414146134136815628) (lf 16577650871) (lf 16577650871))) (node (node (lf 17044242358287) (lf 102263507779642) (lf 17044242358287) (lf 17044242358287)) (node (lf 33538661785629) (lf 7527091331768779194412) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853197) (lf 1022407284896333838) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 8560280120191559106574) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253511) (lf 3490125) (lf 7231844337501482516506) (lf 1253511)) (node (lf 11745468587) (lf 136347495153692) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489772093574) (lf 9150548929844295155764) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1117020816129196200) (lf 1022424878559035428) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288473613) (lf 3449251) (lf 7674638258362913259556) (lf 3288473613)) (node (lf 62125695688749) (lf 1026938369496236060) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523106831) (lf 9298194943326812946490) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584161841) (lf 5682263784414951669772) (lf 7584161841) (lf 7584161841))) (node (node (lf 10805780629) (lf 113258757996574) (lf 10805780629) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 963882476215304222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 1026940569324912730) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566525) (lf 8117234003248553295886) (lf 8389566525) (lf 8389566525))) (node (node (lf 3422871587) (lf 113258758275150) (lf 3422871587) (lf 3422871587)) (node (lf 4228341791) (lf 9150503889449974857772) (lf 4228341791) (lf 4228341791)) (node (lf 1810649) (lf 1022405086275698708) (lf 1810649) (lf 1810649)) (node (lf 3408159) (lf 6936696429023057936404) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 8117504222524730900500) (lf 548899)) (node (lf 8412526040113556504708) (lf 1117012563281772634) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015844192430) (lf 1035922479812231212) (lf 105015844192430) (lf 105015844192430)) (node (lf 107598678076773038304280644) (lf 855766399216762902) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3277145) (lf 7305766421785276301338) (lf 11476770955)) (node (lf 97318390292621) (lf 95665028186140) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 9150512902146787754038) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 1022435874480783408) (lf 1958059) (lf 1958059))) (node (node (lf 10134659219) (lf 94567060045852) (lf 8117450194722365145136) (lf 10134659219)) (node (lf 12550840499) (lf 139646433361948) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 9371909871923351961676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 7674539165976971395084) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477275) (lf 927836086473162757) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559963) (lf 1144034160575987742) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043081) (lf 1135043453861691504) (lf 136903762043081) (lf 136903762043081)) (node (lf 1040497) (lf 6493974567954688507918) (lf 1040497) (lf 1040497)))) (node (node (node (lf 106501) (lf 3522869) (lf 7231844335302459260950) (lf 106501)) (node (lf 127005875364007) (lf 126452897808486) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624713411) (lf 7896125293534955274286) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1130507970409906202) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552868493) (lf 3506533) (lf 7674593220167616217120) (lf 112711552868493)) (node (lf 1433647) (lf 1135007169977434140) (lf 1433647) (lf 1433647)) (node (lf 14698504331) (lf 9298276005921082507318) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 1044938474623098940) (lf 8389500973) (lf 8389500973))) (node (node (lf 12147957909) (lf 125353386082332) (lf 8560280156475442823248) (lf 12147957909)) (node (lf 12148170917) (lf 927837185984806942) (lf 12148170917) (lf 12148170917)) (node (lf 1728707) (lf 8412679181188222074958) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 8117306059743079727116) (lf 7986798679) (lf 7986798679))) (node (node (lf 51131384569877) (lf 927840488345157684) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504365) (lf 6862972516317008347180) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698569883) (lf 1022424876948422668) (lf 14698569883) (lf 14698569883)) (node (lf 3260681) (lf 7969786151448175050766) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204807) (lf 3195205) (lf 7231979443291280621590) (lf 204807)) (node (lf 15637749927) (lf 1144050653720461432) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 1035923579323858990) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1022424878290599968) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113811198697611) (lf 3285391) (lf 8560145022098342395936) (lf 113811198697611)) (node (lf 131404458762415) (lf 1117004865827602460) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724033677) (lf 8486466146488078221370) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 1022435876628267088) (lf 7449927727) (lf 7449927727))) (node (node (lf 963870385950048390) (lf 94566925828126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292339) (lf 981884780365135902) (lf 12819292339) (lf 12819292339)) (node (lf 120960776290452) (lf 981902374027870294) (lf 120960776290452) (lf 120960776290452)) (node (lf 16712130777) (lf 8117450174931155845132) (lf 16712130777) (lf 16712130777))) (node (node (lf 86440483642843358226989070) (lf 1026932871938015237) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 103916399665325) (lf 9297978762848117375020) (lf 103916399665325) (lf 103916399665325)) (node (lf 2072797) (lf 846754801915494414) (lf 2072797) (lf 2072797)) (node (lf 3277077) (lf 7674521155976508391444) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3440975) (lf 8117288053041151606810) (lf 1253509)) (node (lf 11745452195) (lf 810742494416699420) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 1135006070466281524) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 1022413883576811558) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3391869) (lf 7969840206738331500580) (lf 5436219409)) (node (lf 7583703085) (lf 1144031961552699420) (lf 7583703085) (lf 7583703085)) (node (lf 12322920480632667160590) (lf 1144016568390123578) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974965) (lf 7010429357724455305228) (lf 974965) (lf 974965))) (node (node (lf 14563942553) (lf 119855827861534) (lf 14563942553) (lf 14563942553)) (node (lf 16711590057) (lf 1117004865827602462) (lf 16711590057) (lf 16711590057)) (node (lf 118211661586583) (lf 1144034160576168026) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 6936651389728249266190) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528357437477) (lf 981902375571374166) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341879) (lf 927836088755142700) (lf 8523341879) (lf 8523341879)) (node (lf 1777825) (lf 846758100450377748) (lf 1777825) (lf 1777825)) (node (lf 3522847) (lf 7969714097152671875092) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 5903651740395191353366) (lf 1335429)) (node (lf 30239724216359) (lf 1035953265466703877) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228358193) (lf 9298276000423524368428) (lf 4228358193) (lf 4228358193)) (node (lf 130307766132933) (lf 1022435872735952918) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624270987) (lf 3391835) (lf 8117450182627737239578) (lf 13624270987)) (node (lf 130304007577765) (lf 837768490630152220) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 981884781841825846) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 1022421581634715708) (lf 2056363) (lf 2056363))) (node (node (lf 10403111059) (lf 102263507337244) (lf 8117504237917893689392) (lf 10403111059)) (node (lf 12282388643) (lf 783720896249823262) (lf 12282388643) (lf 12282388643)) (node (lf 14027448525) (lf 8486529206778466173004) (lf 14027448525) (lf 14027448525)) (node (lf 8389599349) (lf 6493974566855176880140) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069845) (lf 94566926385196) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911276699) (lf 1135032458745249822) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 138001326563388) (lf 16711885001) (lf 16711885001)) (node (lf 991345) (lf 7305631307199385174030) (lf 991345) (lf 991345)))) (node (node (node (lf 1155205) (lf 3522871) (lf 8117288050842128351254) (lf 1155205)) (node (lf 8486322024707362447494) (lf 1144040757645852677) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8338874188302428700867) (lf 8043708253324154880046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 1130517866014703642) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918828891447050372) (lf 3424615) (lf 8117360113933724549152) (lf 918828891447050372)) (node (lf 34637770711055) (lf 963872580610506780) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 8486421110491804434490) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1022435875420307518) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830836371475) (lf 7516422149) (lf 47830836371475) (lf 47830836371475)) (node (lf 99517816152213) (lf 95665028186142) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 9298122896727891165262) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 7010555458514021908492) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 1135006071070359604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 8412499018511429255212) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605901) (lf 1022438071088152588) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195149) (lf 8117414147233648443406) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598021) (lf 3162439) (lf 8117423158830949711894) (lf 598021)) (node (lf 1450153) (lf 1144052852877934716) (lf 1450153) (lf 1450153)) (node (lf 98530627489893313900199942) (lf 9298276001523035996206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 1022438072430329888) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 927837190414786694) (lf 3482023) (lf 8117459193125526880288) (lf 927837190414786694)) (node (lf 7010555477762724118670) (lf 981897974504865820) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 9371909862027747311674) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 1044959922616074328) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 95666571690014) (lf 5972893719) (lf 5972893719)) (node (lf 12819292311) (lf 1135007169977434142) (lf 12819292311) (lf 12819292311)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 8117540246923703418892) (lf 1040507) (lf 1040507))) (node (node (lf 10551816850382935736334) (lf 1117004865827602437) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103916332548268) (lf 8412553061706957799468) (lf 103916332548268) (lf 103916332548268)) (node (lf 1794255) (lf 1022424877082640398) (lf 1794255) (lf 1794255)) (node (lf 3227927) (lf 6493947549655459119124) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384593) (lf 3178833) (lf 7010510430214329516058) (lf 1384593)) (node (lf 12550758539) (lf 963864884028997660) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 9372080995515052818484) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 1022424878693253158) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3506557) (lf 8560081975002093977638) (lf 14026940559)) (node (lf 97318524526737) (lf 1135026961187029020) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448463) (lf 7896134317226884448332) (lf 14027448463) (lf 14027448463)) (node (lf 974931) (lf 8559955859918876213260) (lf 974931) (lf 974931))) (node (node (lf 50029859676187) (lf 8926396446) (lf 50029859676187) (lf 50029859676187)) (node (lf 136351657132184) (lf 981897974504865822) (lf 136351657132184) (lf 136351657132184)) (node (lf 135804116066455) (lf 9150621013826612281444) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104999932092) (lf 7674521152677973508110) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 88255274414891845003001860) (lf 1135024762163740677) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148527) (lf 963864885774172204) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564335777) (lf 1022425976996937748) (lf 14564335777) (lf 14564335777)) (node (lf 3277089) (lf 7010555462912068419604) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 7674692292762348781588) (lf 90119)) (node (lf 125906229436579) (lf 1144031962157006934) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638307647519) (lf 9150566939844758159404) (lf 34638307647519) (lf 34638307647519)) (node (lf 811043) (lf 1022401787874983958) (lf 811043) (lf 811043))) (node (node (lf 7379454317793767374980) (lf 3408215) (lf 8117360110635189665818) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 1116987273641295900) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 9297996782744185028662) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 846773493613166640) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 3473791) (lf 7010609521500759752752) (lf 14027071633)) (node (lf 97318457376912) (lf 1144039658134208540) (lf 97318457376912) (lf 97318457376912)) (node (lf 16040714383) (lf 9371873843126332932172) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 7305586270103599759372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102264984453258) (lf 138547391594526) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638710399003) (lf 1144027563506122782) (lf 34638710399003) (lf 34638710399003)) (node (lf 1549304248486510616) (lf 9298276031209849946212) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17114783935) (lf 6493947546356924235790) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1204363) (lf 3457327) (lf 7305604289999667413014) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 125353386180708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094042145) (lf 819750797209681966) (lf 4094042145) (lf 4094042145)) (node (lf 1062977070778040484) (lf 1022407285701640218) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 42333143932939) (lf 3342685) (lf 8560226083593100328986) (lf 42333143932939)) (node (lf 130304812884109) (lf 1116991671687872540) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214411) (lf 9298185933928534933558) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 936852083230507068) (lf 8389533805) (lf 8389533805))) (node (node (lf 7748434236364146507923) (lf 113254932381701) (lf 8117459208518689669180) (lf 7748434236364146507923)) (node (lf 1482805) (lf 94565516541982) (lf 1482805) (lf 1482805)) (node (lf 941365585509941392) (lf 9298194953222417596492) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564533) (lf 7969714092754625363980) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477269) (lf 918829990421299246) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224218816401005428890) (lf 136347495825438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388745191374874) (lf 1022405085738827788) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3416479) (lf 7674584203072756809742) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3506491) (lf 7674638250666331865110) (lf 188423)) (node (lf 7046766631) (lf 139646433361925) (lf 7046766631) (lf 7046766631)) (node (lf 11953940561512800755716) (lf 963865985285799982) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870067985174806694) (lf 1022407286104293408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 43433863667727) (lf 3260777) (lf 7674692299359418548256) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 1144016568389681180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827885064449117683724) (lf 8043708259921224646714) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 1022435875822960708) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 136348368306204) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 846776247694688404) (lf 963869282075574302) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832787605) (lf 9298194954321929224270) (lf 14832787605) (lf 14832787605)) (node (lf 17114783927) (lf 8560081960708442816524) (lf 17114783927) (lf 17114783927))) (node (node (lf 18144022421519) (lf 1144014369836744758) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094009373) (lf 810742498443296812) (lf 4094009373) (lf 4094009373)) (node (lf 1810651) (lf 1022399588314824718) (lf 1810651) (lf 1810651)) (node (lf 3211535) (lf 8117423154432903200782) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598057) (lf 3342663) (lf 6493974574551758274586) (lf 598057)) (node (lf 3959791659) (lf 119852807471132) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 7896125296833490157620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425576) (lf 846766896543399972) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3288473615) (lf 3473779) (lf 8560280130087163756576) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 1135020364117164060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 9371927876426256826426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 7010402336126691033100) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805780631) (lf 112159112134686) (lf 10805780631) (lf 10805780631)) (node (lf 105015642841255) (lf 1116994970222805022) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384967) (lf 9372062999808240975958) (lf 14564384967) (lf 14564384967)) (node (lf 2056411) (lf 6936642382528994508814) (lf 2056411) (lf 2056411))) (node (node (lf 10625473221738958618640) (lf 981897977524863054) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 17114554583) (lf 1044959917650018318) (lf 17114554583) (lf 17114554583)) (node (lf 3473693) (lf 8117261028144852451348) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 7674701299961603538964) (lf 548875)) (node (lf 6641602578041397330052) (lf 119855693824090) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866551) (lf 9150611975841031946284) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859747) (lf 846759199962005526) (lf 1859747) (lf 1859747))) (node (node (lf 1812062219) (lf 3178841) (lf 7969840201240773361690) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 819750793317302300) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399365) (lf 9298077847537477845046) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 936845486160740400) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 9059942405) (lf 8560136023695180660784) (lf 1543675923)) (node (lf 3959857203) (lf 1144040757645852700) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434569) (lf 963882477960216652) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056419) (lf 6493947545257412608012) (lf 2056419) (lf 2056419))) (node (node (lf 981886983751221386) (lf 783720902088310828) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550600218) (lf 119854284357662) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777879) (lf 1144040757645934694) (lf 1777879) (lf 1777879)) (node (lf 1040509) (lf 7305604285601620901902) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1597587) (lf 3375413) (lf 6493974572352735019030) (lf 1597587)) (node (lf 100617059360931) (lf 1144039658134208517) (lf 100617059360931) (lf 100617059360931)) (node (lf 1441185969645944864) (lf 9150422825756193669166) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1892455) (lf 846761398985261082) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 7674584212968361459744) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 927841584031383580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698537163) (lf 1116992771199991862) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 990895278759051324) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182836929063844724740) (lf 119855693643804) (lf 8560280145480326545468) (lf 10182836929063844724740)) (node (lf 11363716799950764785684) (lf 819750793317302302) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6107586579) (lf 9298276018015710412876) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 7231862344203410636812) (lf 8523800679) (lf 8523800679))) (node (node (lf 51131384602653) (lf 1116988374025961518) (lf 51131384602653) (lf 51131384602653)) (node (lf 4094124077) (lf 1144050653250650142) (lf 4094124077) (lf 4094124077)) (node (lf 14832853203) (lf 846753702403866636) (lf 14832853203) (lf 14832853203)) (node (lf 3178761) (lf 7010555459613533536270) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3522881) (lf 7305757412386998288406) (lf 1237127)) (node (lf 11342766245) (lf 1135043454465704056) (lf 11342766245) (lf 11342766245)) (node (lf 13758963909) (lf 9298140893534214635566) (lf 13758963909) (lf 13758963909)) (node (lf 57731273498665) (lf 1022420480244023328) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723245044590043142) (lf 3457387) (lf 7305766425083811184672) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 1026932871938015260) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 9298086856935755857978) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 1022435875957178438) (lf 7584210991) (lf 7584210991))) (node (node (lf 963853893275631750) (lf 138547525812252) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11437512784544503578646) (lf 837769590141796382) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564237461) (lf 9298276019115222040654) (lf 14564237461) (lf 14564237461)) (node (lf 2039929) (lf 8560136003903971360780) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870935) (lf 1135009369605242938) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570810925) (lf 8412535047308448284716) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353243) (lf 1022408384407977998) (lf 16980353243) (lf 16980353243)) (node (lf 3326223) (lf 5682272796012252938260) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384583) (lf 3539277) (lf 7305631313796454940698) (lf 1384583)) (node (lf 11611234467) (lf 138546786844700) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 981883682330198068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020815994978472) (lf 1022425978070679588) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5435957261) (lf 3187075) (lf 7969786163542802956324) (lf 5435957261)) (node (lf 3288719401) (lf 117655261069340) (lf 3288719401) (lf 3288719401)) (node (lf 12322920481182758551622) (lf 9371981919621785370682) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129454063665) (lf 5903624713299868942348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253525) (lf 117656670355486) (lf 1253525) (lf 1253525)) (node (lf 16711606453) (lf 981896874993221662) (lf 16711606453) (lf 16711606453)) (node (lf 135804250415255) (lf 1035947768579670106) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389501021) (lf 5682272792713718054926) (lf 8389501021) (lf 8389501021))) (node (node (lf 11208532131) (lf 1135020364117164037) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 9298077842039919706156) (lf 8523341883) (lf 8523341883)) (node (lf 1810641) (lf 1022407285298987028) (lf 1810641) (lf 1810641)) (node (lf 3440927) (lf 7010483405318030360596) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 8560226080294565445652) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 1135026961187028997) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139650796044470) (lf 1116987273641852972) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280612) (lf 1022424877619511318) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3293529) (lf 7674701303260138422298) (lf 13624254603)) (node (lf 103915460059277) (lf 1116988373152940060) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638077641) (lf 9298086854736732602422) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 1022438073504071728) (lf 1859787) (lf 1859787))) (node (node (lf 10403094675) (lf 95666437472284) (lf 7674737344151785357360) (lf 10403094675)) (node (lf 12148170915) (lf 1135043453861691420) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226540220432) (lf 981896876469731404) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859763) (lf 7969687071156861091852) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521691) (lf 1026915279751708677) (lf 51129505521691) (lf 51129505521691)) (node (lf 103916399648939) (lf 1035953265466703902) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777865) (lf 1144050653250650224) (lf 1777865) (lf 1777865)) (node (lf 8389599345) (lf 6936696425724523053070) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 172037) (lf 3408183) (lf 7305631311597431685142) (lf 172037)) (node (lf 6715398561535624495238) (lf 1135033558256893957) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624729795) (lf 918829989012013102) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1022424877887946778) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 3539301) (lf 6936768493214165762080) (lf 774698310208405636)) (node (lf 34637904994343) (lf 1144014369366392860) (lf 34637904994343) (lf 34637904994343)) (node (lf 8043708269824413548682) (lf 9372062982216054931510) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 1044959920737026108) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 126450682527749) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170901) (lf 963865983540641822) (lf 12148170901) (lf 12148170901)) (node (lf 1728659) (lf 8486466157483194499150) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 7674593209172499939340) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569869) (lf 1035926877187244037) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 7527055302971760164908) (lf 33539064504349) (lf 33539064504349)) (node (lf 14698504347) (lf 1022425976460066828) (lf 14698504347) (lf 14698504347)) (node (lf 3293449) (lf 8117360104038119899150) (lf 3293449) (lf 3293449)))) (node (node (node (lf 139269) (lf 3227973) (lf 7305766419586253045782) (lf 139269)) (node (lf 11879653541) (lf 1144050653854679160) (lf 11879653541) (lf 11879653541)) (node (lf 47834058006599) (lf 1116988373153480750) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 1022425977802244128) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 783705509597364358) (lf 3408241) (lf 7674728328156437577760) (lf 783705509597364358)) (node (lf 131403519221903) (lf 1135019264605519900) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301325) (lf 963872582355566650) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 1022438075651555408) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 94567060045854) (lf 1253401) (lf 1253401)) (node (lf 12282388647) (lf 1026920777309929502) (lf 12282388647) (lf 12282388647)) (node (lf 118761350267028) (lf 9298140915524447191126) (lf 118761350267028) (lf 118761350267028)) (node (lf 16712016089) (lf 8117459182130410602508) (lf 16712016089) (lf 16712016089))) (node (node (lf 10551816850933027127318) (lf 1035940071326973957) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 139100906021045) (lf 7527109346167288709164) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353229) (lf 1022420479036063758) (lf 16980353229) (lf 16980353229)) (node (lf 3326229) (lf 7969669061156398088212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384581) (lf 3457359) (lf 8560009910810986151962) (lf 1384581)) (node (lf 12550791339) (lf 837764092583575580) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 1144013269855240244) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 846767996055027750) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3416479) (lf 8117423166527531106340) (lf 9731956877)) (node (lf 7583703081) (lf 1026940568519524380) (lf 7583703081) (lf 7583703081)) (node (lf 14027448519) (lf 9298276008120105762874) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 7674512144379207122956) (lf 958547) (lf 958547))) (node (node (lf 1777817) (lf 126450682544133) (lf 1777817) (lf 1777817)) (node (lf 16711590041) (lf 1135019264605519902) (lf 16711590041) (lf 16711590041)) (node (lf 16577650887) (lf 9298276025712291807322) (lf 16577650887) (lf 16577650887)) (node (lf 139104127525053) (lf 7010438366023221690382) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894341157) (lf 117655261069317) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 9150512896649229615148) (lf 4228243487) (lf 4228243487)) (node (lf 1712289) (lf 1022420479438716948) (lf 1712289) (lf 1712289)) (node (lf 3178785) (lf 8117288049742616723476) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 6493947550754970746902) (lf 1597573)) (node (lf 56628003282983) (lf 1035953267547095140) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228358177) (lf 9372062976718496792620) (lf 4228358177) (lf 4228358177)) (node (lf 130307766132901) (lf 1022438071759241238) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476885643) (lf 3440987) (lf 7674737332057157451802) (lf 11476885643)) (node (lf 103915728511117) (lf 918833285130780700) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107537483) (lf 9298140897932261146678) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 882808887701962812) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 102263641554972) (lf 8560280138883256778800) (lf 12013723795)) (node (lf 12282388627) (lf 837764092583575582) (lf 12282388627) (lf 12282388627)) (node (lf 14027448521) (lf 1026932872743518284) (lf 14027448521) (lf 14027448521)) (node (lf 8121131109) (lf 6936696424625011425292) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025421) (lf 1116987273641295877) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911211163) (lf 1144039658134208542) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 1022395190134030348) (lf 16711885001) (lf 16711885001)) (node (lf 1729451534465302640) (lf 7674566188674247294990) (lf 1729451534465302640) (lf 1729451534465302640)))) (node (node (node (lf 1220741) (lf 3359035) (lf 8560009908611962896406) (lf 1220741)) (node (lf 8486322024707295297670) (lf 138546787516421) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 8486430111093989425198) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 1022435873004388378) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891648401540) (lf 3457383) (lf 8560081971703559094304) (lf 918828891648401540)) (node (lf 91276186993368266130636814) (lf 1035930175722176540) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 51132727140365) (lf 918836586081779770) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484301) (lf 1022438074443595838) (lf 16980484301) (lf 16980484301))) (node (node (lf 47832446984211) (lf 8926396444) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685058213) (lf 1135002771930857502) (lf 12685058213) (lf 12685058213)) (node (lf 14832836819) (lf 981897975981359182) (lf 14832836819) (lf 14832836819)) (node (lf 16712130775) (lf 7231916387398939181068) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663780156267462668) (lf 1144013270325116980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 783720900679024684) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398229021) (lf 1130524462145044492) (lf 51133398229021) (lf 51133398229021)) (node (lf 3244301) (lf 8560136005003482988558) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335889) (lf 3211591) (lf 8560145016600784257046) (lf 335889)) (node (lf 15637815465) (lf 102258473943068) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 9372080992216517935150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 1130524463487221792) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837190347636870) (lf 3539313) (lf 7969930276531855818784) (lf 927837190347636870)) (node (lf 8781505959783715651750) (lf 1026933971449659420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 8486484160886587736122) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 1044959922884509788) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797333) (lf 100064484048926) (lf 2214797333) (lf 2214797333)) (node (lf 16577454263) (lf 1144014369366392862) (lf 16577454263) (lf 16577454263)) (node (lf 48934106587207) (lf 1117010363386036310) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007707) (lf 8560280119092047478796) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 1117004866700378188) (lf 1318945) (lf 1318945)) (node (lf 138551150198964) (lf 8486340038001930223660) (lf 138551150198964) (lf 138551150198964)) (node (lf 2089179) (lf 1022425976594284558) (lf 2089179) (lf 2089179)) (node (lf 3277079) (lf 6936669407425293664276) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646737) (lf 3211601) (lf 8117315074638915878938) (lf 1646737)) (node (lf 1417261) (lf 981879282806915100) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 8043618185729653817398) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 1022425978204897318) (lf 811083) (lf 811083))) (node (node (lf 10805715085) (lf 3359103) (lf 8117414160427787976742) (lf 10805715085)) (node (lf 797232803100295312) (lf 1144034160575987740) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 13893198023) (lf 8043708269816829296716) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 5682272791614206427148) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 9060614174) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116992775226982552) (lf 1035941170838618142) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 9076770979996205891734) (lf 9298194966416557129828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548160517701820) (lf 8117243010447808053262) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88255274414894044026257412) (lf 1135024762768031830) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576148511) (lf 9150548925446248644652) (lf 34638576148511) (lf 34638576148511)) (node (lf 120960776274080) (lf 1022431474555158548) (lf 120960776274080) (lf 120960776274080)) (node (lf 3326241) (lf 7674638249566820237332) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 548871) (lf 3309861) (lf 7969840197942238478356) (lf 548871)) (node (lf 99517413531813) (lf 1035947767908483077) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672799) (lf 9371927868729675431980) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876195) (lf 1022405086409916438) (lf 1876195) (lf 1876195))) (node (node (lf 1138699) (lf 3424599) (lf 8560081968405024210970) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 1135001672419213340) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399367) (lf 9371783759039157452854) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 1022420481317765168) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 3506559) (lf 7674692308155511570480) (lf 14027202705)) (node (lf 97318323159184) (lf 126451354222620) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781587041621250719886) (lf 8043744298613848326220) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023651) (lf 7674521151578461880332) (lf 2023651) (lf 2023651))) (node (node (lf 119857170497674) (lf 138547525812254) (lf 119857170497674) (lf 119857170497674)) (node (lf 34638576115755) (lf 1026938369496236062) (lf 34638576115755) (lf 34638576115755)) (node (lf 12691900403601495359512) (lf 9372081021903331885156) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114718399) (lf 6936669404126758780942) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1335435) (lf 3506479) (lf 7674539171474529533974) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1117018059967332357) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 499761) (lf 9297978763947629002798) (lf 499761) (lf 499761)) (node (lf 8707908163813707907236) (lf 1022408385213284378) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 42334217805837) (lf 3318163) (lf 8117540254620284813338) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 1135006070465789980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 9371972910223507357750) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 1022431477239513148) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 113258623778844) (lf 8560181066288524214332) (lf 1220629)) (node (lf 33538661720085) (lf 1116987273641295902) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1117004865827897420) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8117288045344570212364) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521685) (lf 981880385204600878) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227823600260169882) (lf 138546787516446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388745191309338) (lf 1022407284762116108) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3514795) (lf 6494001589552452780046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3522875) (lf 8117360108436166410262) (lf 319495)) (node (lf 3288670245) (lf 139646903238768) (lf 3288670245) (lf 3288670245)) (node (lf 13758931139) (lf 9298122879135705120814) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 1022408385615937568) (lf 1908841) (lf 1908841))) (node (node (lf 81604190059559036492267526) (lf 3359083) (lf 7969840204539308245024) (lf 81604190059559036492267526)) (node (lf 105015240155307) (lf 927853678659469340) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114947084) (lf 8486430117691059191866) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 1022438074846249028) (lf 7584211047) (lf 7584211047))) (node (node (lf 84023517546408279848181766) (lf 136347495137287) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 981883680853491742) (lf 1499191) (lf 1499191)) (node (lf 14161584277) (lf 1117005965339525198) (lf 14161584277) (lf 14161584277)) (node (lf 16577781975) (lf 7674692288364302270476) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636831121431) (lf 963872583764852794) (lf 34636831121431) (lf 34636831121431)) (node (lf 8389107757) (lf 9150395803058917769260) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 1022401787338113038) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 8560145012202737745934) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869320014184452) (lf 3375437) (lf 6936696432321592819738) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 126450682544156) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 9150503893848021368884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 1022420480512458788) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957263) (lf 3539315) (lf 6936768495413189017636) (lf 5435957263)) (node (lf 1450033) (lf 1144027563506122780) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 9150611983537613340730) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722695761) (lf 7674485122781442850828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253527) (lf 112159246352414) (lf 1253527) (lf 1253527)) (node (lf 105015642841239) (lf 1135009369000722462) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577667287) (lf 9372081014206750490710) (lf 16577667287) (lf 16577667287)) (node (lf 2056379) (lf 7010429358823966933006) (lf 2056379) (lf 2056379))) (node (node (lf 10805772432) (lf 1026933971449659397) (lf 10805772432) (lf 10805772432)) (node (lf 4228341815) (lf 8412634126500250615852) (lf 4228341815) (lf 4228341815)) (node (lf 17114521807) (lf 1022399588717477908) (lf 17114521807) (lf 17114521807)) (node (lf 3490077) (lf 8559982885914686996500) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 8117423157731438084116) (lf 286739)) (node (lf 8412490009117514285188) (lf 119855828041818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866543) (lf 9298185928430976794668) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 1022420479572934678) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3211609) (lf 8117414153830718210074) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 1026916379263352860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270277) (lf 9371864823832450269238) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 1022431476434206768) (lf 1958115) (lf 1958115))) (node (node (lf 1812111379) (lf 8925724700) (lf 8117423173124600873008) (lf 1812111379)) (node (lf 3959873587) (lf 136347495825436) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434513) (lf 9150548943038434689100) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056403) (lf 6936669403027247153164) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236565) (lf 783720902222528556) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178115550791936065562) (lf 1117012562409111582) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885015) (lf 9298276032309361573990) (lf 16711885015) (lf 16711885015)) (node (lf 8523817073) (lf 7674539167076483022862) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1597603) (lf 3424565) (lf 6936696430122569564182) (lf 1597603)) (node (lf 127005338427555) (lf 126451354222597) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 9297996778346138517550) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1022420479841370138) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017453136398098436) (lf 3424613) (lf 8117306070738196004896) (lf 81000834017453136398098436)) (node (lf 8707709974640019669132) (lf 100063074762780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197963) (lf 1135007169977909302) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 1022438074309378108) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836931262867980292) (lf 119855827861532) (lf 8560226103384309628990) (lf 10182836931262867980292)) (node (lf 93091568025196665124454420) (lf 837765192095219742) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761491) (lf 9372062994310682837068) (lf 1761491) (lf 1761491)) (node (lf 8523800663) (lf 7674584201973245181964) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537050976269) (lf 1135002772535476270) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124061) (lf 1144052852273938462) (lf 4094124061) (lf 4094124061)) (node (lf 14832853147) (lf 1022420478901846028) (lf 14832853147) (lf 14832853147)) (node (lf 3211529) (lf 7305703364793423233038) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3547567) (lf 7674692293861860409366) (lf 1368199)) (node (lf 11879653543) (lf 1135043454599921784) (lf 11879653543) (lf 11879653543)) (node (lf 15369609413) (lf 1026916380069101614) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642343) (lf 1130506871300915232) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96216999387275) (lf 3506539) (lf 7674701306558673305632) (lf 96216999387275)) (node (lf 131403519221927) (lf 1035940071326973980) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301381) (lf 8043744288718243676218) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 1022438074980466758) (lf 8523735143) (lf 8523735143))) (node (node (lf 7896026202252887867526) (lf 139646903238684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503480342) (lf 918834384642424862) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832672917) (lf 9372062995410194464846) (lf 14832672917) (lf 14832672917)) (node (lf 8121032793) (lf 7674701295563557027852) (lf 8121032793) (lf 8121032793))) (node (node (lf 34636696870927) (lf 963882476215304197) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570810909) (lf 819749697698054188) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766861) (lf 792711606386950158) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195157) (lf 5903633724897170210836) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3359055) (lf 7674566195271317061658) (lf 1646727)) (node (lf 12550774955) (lf 139646432690204) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 9150566944242804670516) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 1022435873675477028) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 3219847) (lf 7231970443788607258660) (lf 3288604689)) (node (lf 7583703087) (lf 1117010363385823260) (lf 7583703087) (lf 7583703087)) (node (lf 12322920481182758551566) (lf 1116994970223247418) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7583965233) (lf 6493920523659648335884) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563877013) (lf 117656804573214) (lf 14563877013) (lf 14563877013)) (node (lf 16711606441) (lf 1035940071326973982) (lf 16711606441) (lf 16711606441)) (node (lf 14430134471) (lf 1117012562409291866) (lf 14430134471) (lf 14430134471)) (node (lf 8389500989) (lf 5903633721598635327502) (lf 8389500989) (lf 8389500989))) (node (node (lf 12013854883) (lf 1135020364721520718) (lf 12013854883) (lf 12013854883)) (node (lf 4228309039) (lf 9371864818334892130348) (lf 4228309039) (lf 4228309039)) (node (lf 1810593) (lf 1022408384810631188) (lf 1810593) (lf 1810593)) (node (lf 3473695) (lf 7231844334202947633172) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 8117540251321749930004) (lf 1138821)) (node (lf 1368103) (lf 1135026961925505114) (lf 1368103) (lf 1368103)) (node (lf 139650796044462) (lf 1135001672419770412) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598382910851810972958756) (lf 1022425977131155478) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10403045515) (lf 3342681) (lf 8117423161029972967450) (lf 10403045515)) (node (lf 103915728511141) (lf 1135002771930857500) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638143177) (lf 963870383332311094) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 1044959919931719728) (lf 1859755) (lf 1859755))) (node (node (lf 12013707411) (lf 95666571690012) (lf 8117459201921619902512) (lf 12013707411)) (node (lf 12148170899) (lf 1144050653250650140) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226540187664) (lf 9150566957436944203852) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1728691) (lf 8117261023746805940236) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 1035922479140667397) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 125351842578462) (lf 103916399648923) (lf 103916399648923)) (node (lf 2040025) (lf 1144052852273938544) (lf 2040025) (lf 2040025)) (node (lf 1024121) (lf 7010483402019495477262) (lf 1024121) (lf 1024121)))) (node (node (node (lf 303109) (lf 3424567) (lf 7674566193072293806102) (lf 303109)) (node (lf 8486285992611741450374) (lf 1135033558861054054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161600707) (lf 9150503890549486485550) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1022425977399590938) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918813498284261508) (lf 3359079) (lf 7010555469509138186272) (lf 918813498284261508)) (node (lf 26941189316623) (lf 918836583665713180) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 9372080996614564446262) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1022424880303865918) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 126450682527751) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 981880382318559262) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698602707) (lf 963883577471844430) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 8117315066942334484492) (lf 7986667575) (lf 7986667575))) (node (node (lf 85835946946058649289785356) (lf 98963563118597) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 7895990184446622285868) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224362949183415074970) (lf 1022431474018287628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 8560081961807954444302) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204805) (lf 3293509) (lf 7674701301061115166742) (lf 204805)) (node (lf 1384613) (lf 1144052852273938437) (lf 1384613) (lf 1384613)) (node (lf 56630687899719) (lf 1135002771931398190) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205487591464) (lf 1022431475360464928) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 927820697673220230) (lf 3441009) (lf 7969876233336327274528) (lf 927820697673220230)) (node (lf 105015105904807) (lf 1144026463994478620) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323533) (lf 9150548933142830039098) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 1044959922079203408) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910037) (lf 95660598870021) (lf 1677910037) (lf 1677910037)) (node (lf 12282388631) (lf 100063074762782) (lf 12282388631) (lf 12282388631)) (node (lf 120960373522580) (lf 9150611998930776129622) (lf 120960373522580) (lf 120960373522580)) (node (lf 136905708339416) (lf 8117504218126684389388) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10551816850933027127310) (lf 112157702848517) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 139100906021037) (lf 7896044227642150830124) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353229) (lf 1022421578547707918) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 8117243013746342936596) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646725) (lf 3490127) (lf 8117306067439661121562) (lf 1646725)) (node (lf 11745452171) (lf 918828887084204060) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 9298276004821570879540) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 1022420480646676518) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3441021) (lf 7305703377987562766374) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 119854284357660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858267791) (lf 9372062984415078187066) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 7969660049559096819724) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 126452897726494) (lf 1269787) (lf 1269787)) (node (lf 100067639099544) (lf 1144026463994478622) (lf 100067639099544) (lf 100067639099544)) (node (lf 14430036119) (lf 9372063002007264231514) (lf 14430036119) (lf 14430036119)) (node (lf 139105000063196) (lf 7231799294908138962958) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88253503491431971867082756) (lf 117656670568534) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 9298086849239174463532) (lf 8523341871) (lf 8523341871)) (node (lf 14832836817) (lf 1022421578950361108) (lf 14832836817) (lf 14832836817)) (node (lf 3211553) (lf 8560009907512451268628) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 6936669408524805292054) (lf 1138823)) (node (lf 56628003266595) (lf 1035953267681312868) (lf 56628003266595) (lf 56628003266595)) (node (lf 4228259873) (lf 9372080991117006307372) (lf 4228259873) (lf 4228259873)) (node (lf 128108474179749) (lf 1044959918186889238) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624369291) (lf 3473755) (lf 8117459189826991996954) (lf 13624369291)) (node (lf 130304812916909) (lf 1026919677798285340) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107553867) (lf 9371927874227233570870) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 1022424880169648188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161207443) (lf 112155286536197) (lf 8117423179721670639676) (lf 14161207443)) (node (lf 12550824099) (lf 918828887084204062) (lf 12550824099) (lf 12550824099)) (node (lf 14027448465) (lf 9150611993433217990732) (lf 14027448465) (lf 14027448465)) (node (lf 8121131061) (lf 7010483400919983849484) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069837) (lf 1116987274514333740) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029098) (lf 126451354222622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 1022398488668962828) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8117288046444081840142) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3391803) (lf 7010501420816051503126) (lf 1351813)) (node (lf 1384489) (lf 138547391594608) (lf 1384489) (lf 1384489)) (node (lf 11953832472922519257092) (lf 927837188266770478) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 1022438072027676698) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171471) (lf 3506535) (lf 7010609512704666730528) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 102262098051100) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 9150503897146556252218) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484269) (lf 1044959920871243838) (lf 16980484269) (lf 16980484269))) (node (node (lf 47832447049751) (lf 7516422151) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058197) (lf 1144009971319816222) (lf 12685058197) (lf 12685058197)) (node (lf 14564352197) (lf 9150566958536455831630) (lf 14564352197) (lf 14564352197)) (node (lf 16712130743) (lf 7674638245168773726220) (lf 16712130743) (lf 16712130743))) (node (node (lf 18144022454295) (lf 837769595174993974) (lf 18144022454295) (lf 18144022454295)) (node (lf 4094074925) (lf 9150368781461153497132) (lf 4094074925) (lf 4094074925)) (node (lf 68725718605853) (lf 1044959917515800588) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260685) (lf 7231979438893234110478) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598033) (lf 3227975) (lf 8117504223624242528278) (lf 598033)) (node (lf 1908905) (lf 112155286552604) (lf 1908905) (lf 1908905)) (node (lf 98531217821732469624815622) (lf 819754095744565300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 1044959918857977888) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 3359091) (lf 8117504229121800667168) (lf 1187857)) (node (lf 8781442908838841073806) (lf 1035941170838618140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 981886980865081402) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 5460875833932270125068) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 100064618266654) (lf 5972893717) (lf 5972893717)) (node (lf 12282290327) (lf 918836583665713182) (lf 12282290327) (lf 12282290327)) (node (lf 48934106488855) (lf 1135024762163953750) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007675) (lf 5534689832924518449166) (lf 1007675) (lf 1007675))) (node (node (lf 2214846493) (lf 1135019265209892940) (lf 2214846493) (lf 2214846493)) (node (lf 138551150198956) (lf 837764096207568940) (lf 138551150198956) (lf 138551150198956)) (node (lf 1761487) (lf 1022431474152505358) (lf 1761487) (lf 1761487)) (node (lf 3326231) (lf 7010456383720266088468) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384601) (lf 3244369) (lf 6936768489915630878746) (lf 1384601)) (node (lf 33538393350181) (lf 1026915279751708700) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 8412553067204515938358) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 1022431475763118118) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3383707) (lf 7305766428382346068006) (lf 11879456909)) (node (lf 97318457409704) (lf 1035953265466703900) (lf 97318457409704) (lf 97318457409704)) (node (lf 13893197967) (lf 927853680941187148) (lf 13893197967) (lf 13893197967)) (node (lf 811091) (lf 5903633720499123699724) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 136348368306206) (lf 50031738740763) (lf 50031738740763)) (node (lf 136351657033880) (lf 113257214492702) (lf 136351657033880) (lf 136351657033880)) (node (lf 1777753) (lf 1117018059967430756) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8559964868217642598414) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063587) (lf 1135024762163740679) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705591) (lf 9298122878036193493036) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 1022435872601735188) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 8117360107336654782484) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p31495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185414488af11d62062943c82d06554a164128842a2d345a43825283818a2612940c1f51ccd49fe1208e82a4bf497c033527d80ce497c057527b80e201d417e52798e7a16443ab52778b2e1d5a45dc8bb11d621ca93ac8db116149ce2cb85548f87010c47687c3019149c602180c90812032a937c6cf0c611ec647487b100cd49b644181e510921ff291dc5172476019a923c067248e07da47bc8af11d623da935c2cb046d49a644687d791da1f5a933c8bd113d492e0b8924a91c323d44708704a4cb13ac2af89e2a4ab079492a87daa4c7223c3e7c8ef0f9d498623d858aa4bf49343d7525d821a050a8e0c16902951eee8e087ba906f23ac41b4bc987820f145e451918ec64642471c8eb11c61c12448c8e91121496e3fa925991da1f0a92bc89124ab23a43fc5253882a0b72928c8bd108547ae399856123d618c2927c87d249b23bc3dd524b82060212924c4930ead491e40087aea48b452c41a52438b161ece03387b31125490619f83dca47f019c28c923ba4761ec291ec891247723a443f480391d2200a91cc175010922863b287670311062e39785290b4a22844548845120e0e3433d87808313062c0128188a46f0e3491485aaa46b0dac08d8167029948ce21b84310aa1482e3b186e3241548a6423884f114547863b187410db61e228efc737245147763b291de98f31d848ee4aa598f231bc8f08aa518ed485e90b8788a40b22742b1888791d6221a63cd2050bba31e2464c6cb0a161a0c46484ec90ef22a443b523182ea096c917c107010945ce3af817d0b7a45ca8f2c84f108d45c641c88bd91b622f2635d16711e131a63af83e723c9319e3af83eb02fe2f1c1c5868122e12f1e1f59140954b481463c85e118d614a42f18c69093e1d7435086bd0d7e319c6388bc70a162a942de80a723b521be47f886ea3db18048f6522d81f2035a915c6950e2616da914c13f06a1489e22c8630a44b0c7c2a8844700613f7e0ca81a71fbd488e12d8380a443403c0d290d0a43f03140ef81d6a27f12440425139895214c42e585b689671d9c89c83a5227e0c7c19084b2a43b14a42d1521b8f66019a89cc7670d3a09e413d9138a433096433548c9919223d443847ab8f56205a90bc70b073d2336466868291e7077c09f80c503b11e963d288f2a42b09d434f5213889e1372908c7170aa5226647f8898a41f1d9c13d81830749118e2319136a41b046c0a943038a6614d401842ff860601ec17f46358c0218d2905c40f0f1148262088788a40f18243068236918f1eac4638682a40b1e4c63852038d060afc46488f51041480643588a910391e9e3d388a0a3ff23d444d44b3896612c401844a78956129c0185165a2ca226a8fec02d030d47ee04f8439024600c28fcc3d70d7e0aa28fbd1f1120547d6305860d006121a646d8868a2b717548ad44c78d52142c24d80a7098d47ce36091a6905309d417047a98f5220a28f3c75b23cd47c647588baa3df099c15f437b86f61a0a8f6c4590c6947ae45e88db111147a607f8304a3cf098c1fb82e923a31e048e882bea3cb0c3c1c451e384ce0c3c1c851e18f3231c28efc5cd0eed47762e98776a3b7168c26391d9913223fc43351d782ea0e028ead0b7208606fc84051d3913223fc478482591b620928e8c82511b624128e7c2350dbe08e28e6c03b237e04d23d9c8d30f65472e21884668c73013c31c82cf046d472601f824d03da08428e3c35b06ed4716027824f059608d205ac03b053a02d28e1c7cf238323bc3fb51bf8232045c38c51bd86260e7a8ddc14b0e9605328dcc03d06220c7409a51378e9244da8dbc03d02da02128dac63d091615d231fc6090c7e1a7a8d9c1ed041d46c60288435094a11928d7ce5508e6395a8d6c4fd086a11928d4d1a9235611ac23484f5086213728d5c485090e13728d4c4fd2269469e3b3826f0d3d46960ba84972341468e36e84a50d3d42ae1218247215515d60278574a343013c1288084a33f045409a519d830a061c1ce85b50d3d466e08a816d026915d611c802f08d115be2ba856f0e3146660b881e6a32f01442458084a1c31bac37790e0a32b0a741835193824614c40c351918ece10528c7c6090ec61d0438c518d854645fa8c5c34506ed462619e8376a30f04541a08134a30b1b041545183872606128c0c0fd03cd45fe01d80b4900323bc400517d849a013c0f6823890b723b442d517b8a42021241fc83f11ea1faa8bcc75922ee169c1c588990dee1eac4788772a2ef1d6441e88450f561e9c47888a10b4a169c37a86730ee545d620080c503ad45ce1c791718e0616a28b7c7610d6e1de28b6c75b0e62101c3c0516b892a0212337c66f0cea1c141c4916991c623ac42051598eb6100c8ac914d0f01459e47f883ca2cb1e9448051498d6a45228a2c5ff0e4a1abc8a2516386260d128b0c6070c45457e3ed88e90f8d45763a58718a2b71af43be51598eb6100c0bc83b904ca0e32426c7a91099455e2478756a2ab05fc1c85153827e07528a8c20b229f181c227862aa29b24048a5c8f5107d4526053828ca28f0c341c4514583ea18621bdc8f511910de61bd807f06f1450e187838ea2831d740bf838c91fb23fc47e513f8b6e1c5c1d2513d878a44ee05381baa27316dc29c853b006144de30486df0466191289ac43508d9199603c807f060d198e33180830cc9) (ReplayFast.packedGroup 6 0x497429485ab11ca12742dc8c8925ff1af43bb52fd812e48b297dc09701ad4be61fc85290f0224048ff8c790d7a322424e92f78b4616f455752f58bc64b82979c30d07214bc635c844f22c1173e35e85cf0eed4bbe35b8c78a5db03ec06d52eb90ea227a96dc6bd0bae1dda965c5290b7612742d152bd8f2e32ba95ac49f0b454ace0bd92b1893a169a94bc6ab0ee54a4e3c88caca50f099c1c8527d84ba19aa937c873110e1582935c0f901b549760bd8aaea46f10c42345235827204ec3cf87a2a44f1c9494352258642489290ec03324f923ce1f888f2a42f1d7c91b48c9893623228e8c75b23a1476e3ae91daa413012c96d51eb8c0e4ac28f3c31d2565478e30091eaa2e712748b951cda55a48d20c5c75f031519c60b591cc8cdf19c433746238c0e188a8e3c733244d46a63b19216a32b1b5c8f3518980a246a28aac75f22a9461e30092caa28f1d9495a51438ec6482247fc1a7257923d60d2929291df1d7c8a348ed808a4972475c60124dd23a6027926a91cf096c92548e58eb64a5a46fc75d2439236e0b391c691b30fec8f148d382da461a468c257231123360489192919703fc8ca438d8ebe0e32309c5ff0c2504a601a81288c63180431841fd806e07f20fcc03703f107ee01b81fa83ef00dc0fb44418072110221fc039087d110e01c8442815b00cc05640a9806602a2055c033015502be01980ae828b01140a24143808a050a0a3c045028d05060228140825b00d409640c78086031a065c0430195032602180c8819b010c0664225808e0892113c047044d088e02382228457011c115444580721112114c047045104be01a812e825700d409548c58ebe450a22ec04908b9117e024845e88b7012422d446180921182319c6010c651f8e47a87e2915b23d445648b791fe232a454c8ff116d20464698810900b234c40247bf91a61efa440c8d311891f2646987c890c3234c440485f91a6218242ac8e910a9203e474880e8fb723a43ed47d191d21f42427c8e910bd20ee427883a9067213c419481f909e207a3f9c84f0fe51fa642787e8911722a4445486b915221aa3f8c8a90fe11f9e45487e6915f236c46648a791b62362417c8eb105d229647588ae9093212445248599092216244bc849112d220e424888290cb2124432482b914e20aa409c8a71025201e45388068f4323bc3d0485391de214a3cfc8ed0f3d202e476880a8e0b239c38248cf91ca1c12465c8df0e091a0e46886828f6f233c34147b591961a0a033c7b700cd1ebe3da80668f5b1ebc03347a38f5a019a00ac7a300291e863d08014908f211c42792e992121e02973c40302fe0e2c381875b071a1a0437e867b0f024b96480889b91ea226c2d543898ebe0e221c8c75f07210e2e3af838a871f1d7c1c747738eb21dca3c0c75b0f01169e3ae85a68b571d742d545a38eba168a2d2c75d0b4916a63ae85a88c2b17fc30a46178bfe185a30cc5ff0c314b1e02592c6a38301348e0522d809648b28ddc04d237518e61278638a39f013c8e740b581fe02d28e5c051239547e613791f8a41b0134906515b8ec2456a8dec767237946b602891aca36709348d9519b807a466a8dac2532369467e01e919ea5c702448c64235809e08d211bc04f046d08e60278238847b013c11e446980a211a2236c05108d9119e028846688cb0144232446b80a211aa89ac05122691e263b187888477013c11d420f807e083a1d3c767074d16de3b285b68ef71d843bd40bb807602ea05bc03b016d07c630681f08877182c21d4135807a04d206cc04b01b1037602580dc8c8b1824322414d809a05320a7c04d029d054e026815282a301340a840db8096036a06ac04b01a9035e02580d6817300ec05c40bd807602f20a5c04d0295189630386248c53181c31446438c12190a320c6090c81083601f820c842b00fc10a4211807e0842109c03f042511460208450873f1d9c1cf43a18ece0e821d1c76707450e963b383a48c4f181c313462b8c0e18aa3bec7610ef91de63b087788eef1d843bb51398eca44e2915c7652455481e0279206a5c31e34658479f8f3e005296fc87f0a314b76622813f16754b6e06a80990137026c34f52d98bba062296bc5af03114b5696a82ef05e62f0296acc5705d2305a969cc5b05de364a968c4690c1610dc38c52cf9dfe3f3c0cb901aa59b1a5c34a80a123e94b2e3678632a5931c1c3ab52c78136035a962c27508160b82961c6af03ea0a22958c60d0d2e0844155515786e24ac2311d1570c454b062978554a57f3d4480781a321a14af60c781a31e2d4aee38592b98eae05d41bb52b78a861c6295ac5310e314ace956802b023608dc1b552b186de0212957cf1f1fda06c486852ad809a013c1b552ab9f023b8c0cb8f629f333e6481981cb20d54aa6839903b03963e7a953c01f0042061a952c59b0ead4a8630086d30e6a0884319483d807a010495047ab8f5620f2951c739241520c6418881b91b6206a950c5970ab14a7e0cb8e20a53b0f241d8891aa53741947f481971e3531a61338c68a28f099c8a3529985221a7a94bc5290b4921d646d8874a52b4a4c78e819720cd4a4e0c781a31e1d4a4639f9276a51f07d4947528983ea4a22947c6af0bfe1c941df830b0c2a0cac458c8b111b620c2946c265075a31a2945c75b0d9e1e02944c7250bfe1abc1748263077e)) (q (ReplayFast.packedGroup 6 0x17449bb9388a71b4e2c6af85df1a92127c9c653b58dfa1e02477c3b711dd450e3a286e322854ece200826722a94ec633a8772a75f09ac17053ad84d61a7a9d5c1f506554ea639c9276a5bb4b7458981df07922c4c0bd85b90ba234ac358849d0b4e228c3d387e911f606e40dd932f0ee6049c0538c750e4230641898d8307a6082c1a253a78f4a1dca9d2c49f0db213ca9d1c6db0c894e061cb8718a5bb19742f085e307e216e432e85d125ba05ec5688aed027e1cdc29492cb113a20dc44385632702114c9d0c7410db64e7e3229371842e0d3a96ec65d26ea227445188870fe64b7420792a323c24dc409f852903aa077c9c053718f2e357296ed37115264b740ef81d4a6e34dc409f81d503b603140ef8ae0a6e32bb469b81df26e14df618783fd26f94e7611091de8e0b20ec382539b8f521a0a9ccc3bd02fa4d8a9cbc30f26c54e562dc93770b494e4e39d8644a71716e49c588e4a72305f40c5532f8e464cba9c7cd49270e127c48091ff271b169c9c5c17b16214e269b985a6a70f1b548b653838e6e1cac6ae5381a7022bb45709383160d4e1635891d2a70704fc22c8562a7031cd439b8d58a6ff058c0a5537d91461e9c8f2890722aa19ec8b6537b8e6a08849509171a2e20d2a9bcc3fd19e54dde0bf817b157d4dd62d385a5093a14a46865373893e127467f5371880a4d729b7c0c50db20b0245bc8b711e14db639b936b906e0d329b4c69d05594d9e24f80c50db213ba9b2c30f07154d8e8bb838aa6c305a40a8535f880a0ff4615535d893e03142d3935b83ae4d663f988a298c3318463983b519e131861e783bd18c14d5e41987048477094411d51a98dc609d48d4535580fa11429a9c6810b554d460b8837ea69f111c2a8534d82f20e2a9a5c39303114d260b2814aa68f082c9a2c6bb0c554d0e1d6934184ca0e3297ac6e50d3d489629891390b96060c91252e184de0e7a95dc3130e314a4e1d282750831497613791bca44f09e489dc27b0605325e049917e992308041544c8982e2021262fc7e703752d5e32d92f08cbb19745ab92f5195e178c2ed85df25b632c464d8c971912497445187e918f2174c35f877b179e0ea4557817b0b7a077c89d48bf8a62154232ed2bb19624a4c64892bb19621b543ad865d117e18245ab873b25c232bc2e78c89093617642e48c970ef61ddc39783a90d421adc35f8ca1179e17fc1fc8781120a23f4457826519020f5462f81f5244e0c248a352e1a5764b8299fc0fb05c14cc6361869ea57b10c423252bb8bba197632e8cad257a197445f93310bd21b6c3a08c9b25de4aec03e808125ee174c9a08641090e4cfa9a0c08100fa125499fc1e70bf94bde36d87410912125c32052bb995a328438e85ff192e1ca42948c91093e1d7495d8c2508ca10dc8c7830911c622742d185b924654aee64b8cad0e5215fc2f587770d6e32842ff871d184a114c2328561086e22148c7830911c1309636d87410c8a1904129866c8cbb22fc99885e90e82326c5ab8c250b3a1972612d1e107ca1d0464b85291922127c95d8ca1184a32bc2cb8c790ba64b6c3ab86a10d7e1dec6448647179e4bdc1d4889f114649d48f2933f0dee1c9462f83d5190205fc1c5533f8c2a184c0fa843d18be4c7e19f8558984b4aec65091e107ca324424f86ab184a4a8c640817f07624c7c8bc4c25992e14a4648849f184a4cfc98f85a2a67f1c8435591e1093e227c3d3933f11f64c7c3b9533f90ea20941f286db0e821b6406284f308a6191410b842705854aee36d87410cb61904321825108ca10dc218918f0c520ccc95d533d8a5e1542998c5e1196222fc3a38791195a1644998865d8cba1d5a99cc277019e0b82998c8bf0b221d1c3ab865b0c124ce465787610a5e174c96d933124664cee2288550a6731784970533784a608d299ac16d06ed4cce8df833502694cc638c857d023a4c92997c3cf0ee54cae21f885900cd4c4635b8776a5f312242458756995314c422685cb0aa1188e32f8622917f22fc6589293195222fc658872d0d9e2d5c98885db0bbe326c64b878d25f232ba98fc5bf155d4c4665488bf262217a49958caf0b92173c3bb8c890d0a1a3435086bf263d4cae45f92e0a6234c444e0873d0b3a020c040807d0a5e4a948cb84910afa4cac93948bf99522d5c2f088bf192d4cb604b80d4a657044c0a5532987aa104a993c11b264b059c0a5532384be199a990c25f0cd54c466548b572622325c39988bf19621b3c3c683f9195e1e0448091ff18f21a1434686a10d7a1afc644931f0bb6497464d531f979e32c464b87330d9e2d5c1fc8781120a22f443a875b0c0232442f484590936172431a84f3115e1dec10b80bf018a09946128c8105be0f54332931d84b60dda45fc7330c0217742f18c9b19221b4422c8877238e22fc65687970c9632bc9778ca0917f1ce436886010e66116443b91c70c8e49da43bc49f0a5222e445f91ff10ee222c2d584f30396158a98dc5d30aa54c6617082e304e608e298bc561110e2272988c5e119624c44949531582da04d2989c275073d4c462c8873d0f1a32bc3ab825f25de199a987d1d30b4d211e201884725cd4c36836855f20e14c2e04b80dca61346fc09a51d3a3a61dca983c7a10f894c160a287d70f454c0e2e8844f0a5e16342a852138a36129435c85d124254c0635c9212a4bb) (ReplayFast.packedGroup 6 0xe8a8d1c6092345184e21e861295331d9c9db432f865e2a5a144c2f305112a5618c839e865f0cbc5494a8d918e205a467c8af119d0cbe197879b15292a2e25d86f094e34fdc1859356865f4b6c3b085d30b2e31e43bd86870d421afc35b83a914e22a3ca2b8a8b03ea0cbc419c5510ab214d498a432f951e2a6421e94550c32154c45a812710660cbc184830b0e321cfc54654578ef6514e98f9455067e154a54cd453151e1c8438e8725152e2a5454587610b2e174c96d8c790ef61a1c549931f28aa154c19c87190e722a62a2ac7090a661d5c2488450a8a7514c9778a9695331e4c54c54538f322a4a379c6f70de64daa8f1c45923c551463b1874506230c4438c544f84ca0e22a26c1ed046944ee38b943f22760e928a8c6c122a1512e2039152a89319243095447889e155a41dd2a10442230441d8350a7a70aec11151b188d211948d893d2a88b047c08e8718a887023c07a917f016e4ffc06a93ad894a1b949d651bb82c6052c8dd91b90e31510607b81e6a81b05a4a065393821a04b2273c667272619b226fc4e70d16137a936c0f124da144aa1fc31f04f20e92a1ec80710ad50ee3178224a8731aec31254379016088c15980d489a3186c2688450a86b03a40198045021a1eb43e7942ea8671a3434e84e2a86305c407b913ea85f068c095542d821e063c095542b90ca1f7a415c42f087d0bde3d7882b05ed50a624a8493010602043ab837ea73f01fc9cf400f8282003c111542784b60c12a12c48b08d5508e3848552a8431a1434884e2a75b1b049d64d5b8c92356a468c17111a1507e3aa866a8f8702343e1541d88ee1ec2a0dc7490dbe08cc32144d78d7e1df2265c4cb09ae1a7aa0cc15f021a157c0a254178a7e1c62a0ac8bd119d504e0908718a8230434095433b867604d2a07c129001202a2a06c56b0299502e1b183570e3150269d8812aa80f024405b5405813a061aa01c089019202ac92687c4a803022406553ff811e03d406b53fd8126040405b53fb84aa08429fcc257041d4fde185832aa7eb1f1c3ed8142a27f010489f4011a436019c3ee8865028a004422d523b88fe03c491d53f3860615529f8c11102814fbe0b6833f07014fb604680c88a2b090c11445118a22017c28a53eb88fe3b5a9f4cecd1d0218bc76d53e786b605429f2c35b02ce0dfa9f1c267058148de242923683ef07a40fb42998532083a9f0c2d101f20bf29efc359059608ea9eec40104ce45d441f838ca2bb1d9c18c915c81bb171406e539786324e5a9edd0311e064f6607e80bca7af05940a853d581ee036a9e9c6dd0d3d4f46048818681bb174c06e50cd812e061a06ec0dd1ae243343c68d729f2f072c7cb536d87aa0c4c3bc868d074943362e980dd0bba2bdc06e85dd0bde17842f18d3d1aa6077c9b691e11ada11649e8865d07e204fc866903108da00b40a953d19a7a4ef48a1930b18920fd40628f96a6db03742ee85e10bc634f46b883c91aa616e41f2840d081e1974624813f11e61fb43f587a50ba2345435887730dee4db29bec3f126f94f3e36a93c98e5e1e029e1c40f04ea482c38583a68dc31b849df53bd863210349de93bea7770c6420683a0a7631efc3e953a1861a0eac1c5539f80f20c1206ec5d301b94e5e205938f84ea0e9a9c6c49d0991161e90d8586a71722643f0537d827e1cdc9e351a9881e46a22c3c8930b0d4dd639c8756a6bb1afc959c3d70ef1037606e92b326ea33c444f889d1146209441b87f323ca4d746cb937d25ce1e4432e83ab1b260db4639535d87d605fc2f085e31abe35249ae865d2286315c1339175178e10949b7535d87d60c3c09f873706994ace06e85b92566365c9c680dd2566365c9c5865d0b722c443d3890711461fcc18c8d9707f205ec0ef81d5026e4d742ef8d5f0e5e1e043c886d70d9e364c62b8d8b0e7e102c9c7535d8632365c2cf85e91a921d2c36a935d0f02315c396840b1b164e3e119836aa71703742dc93972716357c2ef938ea72f1cc41fc889d0f4e20dc44389070f024e1c3c886c50d9e35246c98d8b0bbe1cec6af8529027e158c229939ea56703742dc85e10bc6357c6a48529093e168c44e8837110e4acc32e91431622315c9bbc17b25bb077c9dd52b387e204fc39b856308a611649d08d8a81bb16e4959937511461e9c8f288fb01ba1e3467992dd0dee4d8e0bf9362a5bb0ec49d88bc681bb4acc9ba88a323ca1fa444e8887106e17bc2f685eb0b721d8c2f085e325ba19743a291430b3e16e49bb8189272e077c1e481bb20de3884838906708fe0f741ef831104fa03749e184bb256e41aa9e1c0ed0a32493c05640dd810e022406e8f80a72f2afc9e18a92a5bb0fc49cb8cd5199214a409f87370ac6114c22c93a119d14ace9e492dd0b7217443c6879716264acc6958d950f4e1ac447d932f06da31d29e6c78d16254b762cf877f0bc24b7418c8745081a4efc8a191e10d260e9c8f3d1cd04a2479a9e5c11b0299479e8f38237004e061a9e4c78d25b94f1e185834ca78b0fd4131936ea72f0fc40bf9396a7870ec49e0c267178d4d8e1d883eb26c54efe3a2840d0f114ef634983a6a7770fd49ae539787624e5a9dcc6bf0ef14ede18c8718a3a31b5c8e852b39a564acc5895395892e19b230ac1f50e4a18529c4c68107214dd62dc93890bbe4e542948cd50ba205fc9ba53898b72))) (q (q (ReplayFast.packedGroup 6 0x1f740a255bd808a056c3d85161a2c2083aaddc08300fa0c1aadcc2450c2207a40fc55b78c7a119aadac0fb09f64beaad9c6e50a0d56c630f8210887f043c0af819b0255001e01c88550f62001c21f55af81fe564226ac10109aa501aad6cc250cc556ae0e094f4ab531a1434982a8ab4f041c183516b84ba45aa04ec09f013a1a7aa9dc1012a75569618a803089871ac424e85bb09854aee3b392baab471a0433d8875117a13b43748630ab43126c26148b7a65e0c2c45b559f890e119a171c16b03cd0b6e171869305b50b0636682c096f317842f18b788efb1adc3be544b8d1a1df28b6d44b0fe624248b6558dab1a1372acec0c51f59566e18c9312ab2f565c0eb54498d465122accc0f725f505960b28571279616daacbc7f1120d5656014802d0a7206142db559381fa5646048917eab1f09c4050558d8d8245fc26f558b8e121d5a873c1f521cd56260ab9410ab0f059c1ad814aab0b035c2ef8150aa3f1194a8f8468a827048ca095583897a06c4abfc0892afd5606331914f8d72453a114c2bb045155fe07080aaaafb01fc03d81e6aaf7132c05b5579885e11c421f47bb8f7602aaabbc489010954560469514aaeb1d4c8df5573a436224cab75571839e5452ab7c74f0b1555b628193feaad7486c3fd81e4a9af0404a6b556989f603ec06b42298c5e08a2ab3c18f037e0792ab2c4f701ad0ac60ba9534854f0a9c34682b0a7e70094010801900564fcaab1c8970b0555860ba875506f9541622f95050885557e24384f508c955762458468aab71ba428c555989b202daaabc0fd016d555607e917eaaa703b425d80aaaaa3022c055554f82b206fc92a8142aa9b097c042554b8a6216daaa4c7450f11551e1288376aa8b022407080c8aa8751140a6554189121192a9fc10d29f154f604780f5016d54ee26980b686bb0d741a98718aa7309648cb5531a49a214ca98498b9316262404255378f2e2c3aa9ac25f070154ce3cb8d6eaa6312fc0d5843f001a02aaa0ec049283954be00c8021010954b600b801f01090cce1998718a81f4934a07552b897e02aaa94c07900f60d4c1988376aa4f10cc228552591c222e431a5523801202aaa90c25f0cd1547e36e8642aa3b0cfc98a542d82ba50b2a8dc33f2335546604980950d3d542e2b4950aaa2f187c2285475849a51d2a8ac4eb0191544e0e593eca9bf00d4a6f5511853e0bfaa87c089097602b2a86c5d30ef5542e0b493caaa1303d48bf5507807603f4042550590a6217216ac3d909ad0b2616482d50d3d540e2af8142851f0a040564287850e19d4147525783ca495c2c1550182d215a40a647af808e11dc31787af1026089aa7fc10f0336498e0af812b24c6160a2b8c571023e0532a7ec50308c9217e28192fa88b714bc2c785548007217c90d800308b553ee04c82c901b153e60d391c383ca470c09554f7890a140c95e516b820e45aaa7ac08d018d23d647a8eeb03263bc2a6dd4db0352064c6d154f385520abc07f80b6a9e3157c70f54ef812e47d2a40d4cd2901356e34b8d5aa9db0db4a4454eb81c6377a6adc2af1ab60ab2a74c43d0aa9539e0ab810d028153963248d22a9ab534476484791dad49fea6a927f1ce1538e19381f6a9c305840ae8dfea9bf486c3e9812aa9bb023c06a54db9c5e06446d754d981d24fee04580a89ab7181c30693fa9aaf181c3048d5d1ab6355aa6bc4d5016d535612482451cc1534e01c80371cd55346240847d1d85491e0f49246a99f03a40788db6a81f1f3ca0754c7a98e36bc0d18df4a98f0694a6354cd803e01a405b54cb86825222a64c04700863732a63c1a91b3d5316a628e9704863a0aa62c24b048a39ca2b2c4890ac9530e729818f1c6953060448de0a97f01ec03c8380a97b020404183809d2b1bb474a54bb82b2057470d94b71bfd528e0a192690b052c26584879b29452bfe327865315fd52e60c894b8a96f058ca5b54b981d2022c0df80a90f771eec0f254b7822604d2a5ac6bf18f152ce23987aca913181c3069488a96310ac74b54af804a02daa56c6111ca552ae0ac8142a95301240228e16a94f1c1c38986090c1615f4a52c4f508cd528e3038609160e192c58054a18d0216a2a4fc4fb27fd527629485a4a937181c48bc60926451596304860b0aca11a248ac915122e0212267c4cf2933123422854978d7e1ddaa41c03d29052c26303860915432c0c587864916112a7e303860915462a843248a9ea92b181c304806f00da199aa49d4931b76068c7005493834e06ac6cf549184720b72a47ced70dde3a5aa45c175010a096ca45548d85f60aaaa45c25705554926383849524914be638392f8a913095c1085487885637c2a42c25f06ed520e08a9481812247d2a3fc6070c12020403f8666a8fb228c8f2838aa8f7127c2d347b38f66160aa3cc85f112515ee0b4856b029d15ce2b9857b0e3151de1288238a8eb07b4106547381fe45faa38c645266e1902912c62b04b245822e5d1390b964892a37c6c1055d489600e83130e2e4894223855728db05bc8cf546b8a5216aaa34c55509b2154aa33c3d50ef151962978718a70b4b2c2dd938494e307d4538432f865e2a4a8e3c601238d518e0e88f94a8c305940a6545f8dd213b2a2ec7451531516e0b38150915322a4478432f8f320cbaa2cc5b30965515e39f8a98a76f1aec15653578122) (ReplayFast.packedGroup 6 0x4a82b56cfed035a400a9dbc26f276d5aae0b1814e85d70f2c13182eb2c51591606293a4905b0c3c3ae817f2d4659144164c6b871231ac3b956a984b646dab53c17d0b495a961108841106e0d2aa50c02b03094946a2281528a7314e444448d991b24944950482da9420e42196c82d065958963af826522d3126cb12467d8d0219f48b49154ad470ff4187817f2c81555e0489556ad4302740c2569f817e0b92455d1671155597624f965cad3b1a4c156564f8d4622ba18dc31b2c9d5a6e35f83d90ef15a6605d95db012a16dab4bc7430e310cde19b8718acb72094b2d48fd91fa205aae9c1632ba55a5685b9043038a3eb29e2c2e92789480e30086d30442480ab49c17920d102b604480e1015948563b186e324295a4620791e0ad1f05e49ee5671ace20e9ab46c3eb07195a2e7e2905b038a4342b44c49f02fe0fac90b568783be419ab42c1af1e155a0e18c840d07ae4b82b40c81f114559fe605864b18254c4e20793128c831b6c320567d808200fc315520981ee4822b3dc1df1759430678e90c50976430259fc3e9167d59e630086d1093e22bab3bc26305d258a2b3ac17903be06eab39c1df175159c613783e2acdf05fc0bc8afcacdb04dc10b836aacd70e9c1d1831307c559a60ef9152accf497cabf5663acc64342b32c1971e4d2a660c085b323ea2a62b31c3932191598630e86c2acbf126c457565d8db222ba610c04f00a21912408c22310221f725e2cc2105d22f12b2dc3f526dd493e92785128373077c0bd81b88f77022c07481910f75222e43f88550881189e35c86268f6f1ccc300849f08b2222c3db565980f252baad0c50b2b41595e3af830f251a1cdc8b45655917a471ab29c3e726c9594630086d1115d112601784492bc1593e18e8030ac9b1a041c644ad8dca12b434f564baa120b7cb24c35905c1591e12882daac8b21042d4867d11c52e4e0be8b92802b201c00a56438db61d0432156418ebe227445188e323ca19fc1c8563f82fe485ab1ec45910ee471ab1dc17f093e485ab1cc273045e07c2b1bc03f00760a9ab1ac17902fe2beab19c3af075a2a1ab18c029005a0612b17c51b094a138ab16d62d16ce0fa459e562d87d60fd4617562ba97e4662b14c0a70d6a0a2ab13d0091e96068c86456258d6a22bab11c25b05f9588608d9586ac3f06bc0d890c8886710cc25a561d974e0bbc59e561b84de0c4c1e983a4a4bb0f4c92e5619893e16aab0bc07b00f20dfab0ad19900f64d42b09c3c5165158466c98d810c96362ab07c6531b1d58365d18b5b04422cf2b05cfff210a065c7a15609899a136c34f538f881e4e3ab03d39f2be5581624e85a8ac07546405b54f3a9e6024415755fd81fe02f2af7c25b06fd512ea2583a4a55f57bcafe81a7255d566e205959aa3fb00a48fe5293a5260e82b00c0671106144aaffc1bf21754afe03e808103cd4abeafe819b20c93bce95f92af034e06ac77955fd9fb606547f455efa1763ffc0c79084978757bc5e18c18a1cf0efc87355fb84a208daafcc1012b2157de3248d90abeb1994af9c10303cd57c612e8306abdf0bcc1748c58abdb027c04884e2abd7504c0c355e98ca64a3a9d7c2ad2a7a4eba5e1c2ef17852a360538a8cabcf1c5c1cb85b685bb0b7491682e4abcb0c7ca9f83a6abc71b4422c88770c69189635d82970c4a18ac248927c9117222c2b155e18c5648941064539917a18d2116c319272e14dc0c18539239a08b401855df9086211440d87e70516577621581baabb7024405d55d986960afcaebc825107132461368c90abab059c0a655d382260532ae8c6d905d2098c9cd55cf895247caae6c03f00ea00f4039918aa2f7148c8bd539b893e4e6c9b7543faa7e50faae5c25f0cd957261df82e904c64b0aae3c7390f110a260fa82650511571689b941b2b87122c23255978dae0314acb8780aae30c641d2553f804e00ac0c3530f893a16ec9874a8d85d6098c546828aa6af02ec0499356a89f0c341da934c87670c341d9944ea46b011491a46598e9e1962a92c6012a4900460228010a38705748e154f982b254fa3d7c2450f5d000e0248002a8ab0574a7c453f8a7e515291dc16124754b4602892d091931a9c46451db893a476aaa7c1112a9d08a61228228aacf039cab8553181d254c2a2cc1592acd50d60ac9434a377044c8dd483b8e6a20ea2d6c5ad28b14e662df9398a3d71a1c8f555a58db65692a8ac0e72a290a3e075828eaa07056ca81550f81ce543aacac4b12b29538e12094e2a9770584a5d54b982b252e2a40c03b290150be0ae942ea8070384a01543184be50c2a1dc2452875507e12f941eab7313ec97655b7891656daad8c2592b61134624a84d0a7e704c49f9556184be5582a8bc4912a2d07de12081f69ab71a1c6ad54d9832253628e3c6d1238d500607094008533095414c53e782ce4f9a8c3c72d230d23b60ab88ec91d71cb447548e9849e23a246cc75f11b1234e01e88d29197096c4655509811e5422a26c24d289953ee07c94faa57b121495e51cb890a472a8d9c03f236556963a09470862f0c5cad25165a2ca1e02a1ec7490c8948e612d92388b0b097433645818b02018c2c24881820202f2222c47d0c2202dc8bf84b704fa1114a1e95b88cb311ec374865924c2220444955c1890e13d423555bf8a8e1c62a3cd4790b05004600880030002)) (q (ReplayFast.packedGroup 6 0x174cb794d4785865cc42e98b0f27620f2c6b7950d25b631e498883a91a4e1afc6bf849d0b7a30540fa85a7014e227c451881b0fd257741434cad8f1a0b0a62ac0dd0bf90b0e6ca915919de4e246ae82c3195a4e0c9fb8c55174a0b0c656813f081e0f2c6b78529278647842f181771b12351c24f8459240a16aa9fbd3891b2a456467782c327ee32b2161c40d2e510af6161867b05794fde5d28d5d027e0fd41e58d6f0a524ec45878ba5079635bc0ef81d50fd647fcb0285a51a4e16fc96d8d92a7632e941e593b0a71317846ca51599b2a2e941e58d6f07d645646569729082231542f18d47250e077c58751ed87d64a1c24f826702fe5a242d584252cb6227a8accba507d60f2c6b7817f1b2a0c3c2f08d5d270614a409f913da71220be41a834c857f1b4c15f44a98e5e5aea1e5c3cb0b925cb46c943cb8bba36545d283f9161e5cb46c985dd1b2a176c6a386d50bb235743978ba5279e24048a5915919de5c1c2ee8d950bb235742ed8d47279e241493a8c15174a5cb46c9872f0daa2c3c480914b22b233bcb798c71262235fc30a86470e4a1abc0fa861907961f8c481882f10ea206c0ef95c927ee31546568275272e102ca0d81770306362425484591a4e126c89e84b909d945668ac944f2e5d12a660a81f50bba36542ed8d470daa17646ae872f24ea22f430a86190c8e10f4a0d84a91b121a148f6821705b95cc63c68d92ae5b1774b96572f982a0b5463857298efe1d14b94889f10ea17846ae85e31a8e450c3c491e118aa17743628d89174a35bc22c80c5093e13ca975c49f256a4bac279572d8f1a36521c8c5292d764e241c889010cf61e02b95c8f111325812b94cd950bba5ca45d293b1a76235bab94c5e10bba178c6ae8d6f1a8e58662949618ae371cccb8d42318db608c4a1e56a58e6a5a92945c72d25155c9e1f6872f0a520ebc0be85ab2d765932b27c5ff2c9d5c96133936f250a4502b91c6090c0e19a2634d1e1046d0fee3228643086a570a15fc3fb18d2088494282beae43097c1be571f84a208d29c5c49d271540fe7819043050240fab8ec5290b7e16929c5c5bd0b4e4e2c89e571b8da247b2471c52911c55c66385920aae2f1704358932eae2b0244018545f8dae0fdc3c0437b8da2116430087b506f647c4438945f238d5b56b6a8ac5079233e258dc2f316355c4e8f08d8aa30b09bc1e991848fb7011c3ed570f8ebe5c3aae8c3f52ba15c46294817f0b555c2eb8585aaae1f05fc24f93b51086227c9d9d3b30e0616aa943c17f093e45d43f591ff229616ac3819286ae17228c3f981daab23122c23344a98b8e12a4b8584e50a465642b85c4a90b8e1372b36c69d09b947be41291eeacbb085c8e656558d82137287ed10b1f760adc87e563d81fe501aaa6d66d0ac54ed6133965ca3a316fc1de9178915f1cbc8e843898eb61b5424d88af108624149da83888a7314e42b14ba18c922e829d8c17b161d487e399963ca2cb041c2924d018bc634026c2d655113d23968b288e499db0fd490f4ceb880e320a674c64f0c92361266ec48908d1334e04b8184998f4ec4ac44abd957a33ac3cc8ce89977113c26f922522f52f7624a954c957b31e435f8bdd25b632ec674970b19da17842ee85e319a6337466385290a162af42de86b5014e476ab86c5bf25695c2e3c98ce8a48f21d427947db8482491a007c7db101e003ab84c089018d4f369e68b10ab5f05440a5873d288953d62478041009603e491c5459853a56ba92dc1c501c6516492d94f4ae0f0f5c26b570582d6467ab81c321074d5c0605d80bd2bb657f49ec802500f204d495756f387aa1deab75c0252c2b01e409a52f584ea4bd295ac52925694e362de938cabbf1ad405385bd2bbd494e3cb879124a62c64b6a83e7061e1cacb0a8d79175e4d344208837069a04fcb7956158f221e5c9298b1907ce0e0c3a683470b3e05f458c8415175e06240ef961520d14ac62de92b0a4a71e6c1f38791061e0e0c395834725b631e4a8696f12dd61a1434686bf07523064132928d1086210440d88372cee58a41a58c5905ce085c92956ffa94600043d956fd8ab214cc22856fb821a537ab7cc49d115d59de1e29676ac3f068cb0f44498d721122af2c2792bc958ce1d89632895b1d942565567811a559a2e5c0230b9518563578614a863012ca18541f892e507a45bc723116d5bde03d866cadeb0574a6f56a5861e5a9463456f38bb2359ab78c79b16255bbe3cd8d5eaddb1e6c68656eb8f3634aa320c7410c815ba63758e84adcf1e6c6cb56e5913a228c47191e50cfe0e3ab6dc0812db55b8e1fd8b3aadc31adcb3e56df80ea01cc1bf56dd818a3f12b6dc0790a494d3618783fd26995b663d482c4905b0ff441656d784ce0e22b68d6d118055b561d783b116315b4e544969b15515b46b4d8c6cad6f0ebcb5b56cf875e0eac55356cd886211429c4d14b23fe4e225f6c6a717d95b2e36a9168a947056ca5156c98a1e13b2b5ec5510aa61134b5e56c78aa6155c2ca8450a7134e242d5565f8d62597ab62c43d0c315b0e34884e4ad831d7c13286a9115d5afe0bc8b8c83f3123c2ab4015802a07e2b5ec13301095aee8f28909108a1e9c29487810cf216aab5cc64f238d5ade0be9364ad6b05f4b02c5bd2c095ace07987ac98bf317c42256b180f601e41be56af8f5658a2a0ac601282a) (ReplayFast.packedGroup 6 0x37c03e835b1d6e0d1c023880d0c0e18243d6976d1d925484a7687551cd63b140f4847f27a63b0c07d8dda828b0d1c73d8047101a1f6401a87070e2a1c343048e1506d6055c08694e7028a156cbbe8e8904865acc03e80df2ee24b443d68ddb1d820adc22b8514ad675dbcb598ddb038a394abb8c7070e2a1c34304807d01be03ec96897710f595dbeb598e5301de06fc3d68e352b6a3b0c42f976ead6717cc2fa8ec51d8611fcb59577daef2376c07c82d1265a38d40df977ba332394abbcc1c52eef59c472953df84b61824306823927be481c1af82cd068e3adc70a8ddb03a2539aae6c047048a1eb28b8c047008a39ec1af8e149ab7049c74f917104b6028c2148e53020657346ad8306ab9b181c304836d0cc545c612d888f1d3e1c542148e5302e2040c8c595cd2bde45c4a68874d0eaa3b0476285890ab6157c0a88e14a9a3181c12b860908de5344b99d3231d915346b9994d108ee041c6938ec0a9bb53746ed577581da03847618ddb009645aabb9c0ed1d855dc6761976f88e63b02bb6c46f2e6611dc2b58ec0aed7023ca395769811e02d2bb3cc5510623a7c13e81a901515d969688ec09ba3038c0778dd0aec7192c32483ca9b8f07146e35757aeae5d860df81c11b895d7e025804f05c95d761f883e716d15d6e304860d049e08e2bacc0f705c55d5e70381cb1b9159be01e860d0c16025c08a8030972759bc5c98a6eaeab16440a855f1a9de57c2ba9c1a31b4d5d461298238ae9f382c70f862f1c2d5d36040808306ed5d2e3438c78ae835d0472a574789d2472a9f5d3eb0906120476953eba7d63b6aba2c47708ea3b6a267c6070c16133a73fced70c5e39faba0ce470c5e397ab99c47d09063b12933c16d24cd55de304860d28ed52b62338ec0a5731c1c95c8378a92b17ec96453f384b6569a195d5770656565a97cd4ad1cbd19a621384291c910cae19586070c12097c3348755292a51fc99194ef227e01dc24a92f906ee5d04ba283410d0e1de419286090656183411c87132e6639dc7538ea30aa24fcc2e891f5010e5d1cb979749aa7234aaba3ce670d2e1a1c05e953d04fa0aa46ea81f7060a039c27587ff0566496406557338c120cac30682390d2e1c543439747060e5ccc157574786561a3c34b871527e647d4b6a839f074a025c16f8418ae8b19a412f947f292a53bc89f97438e2649caba0c25f065651fc1bb949529de44fc3348713067e49caa57d3150ba252bab9fc7130c0e182caee9272ae7b10ac729573b8c0e1824b9cc495264522ae0b3952f2b0d19a6304860704be0cac334808106fd0ece30a88ab07654a7e94f9737834606446f448318c0e183441857359b6612f47615733a9060e94b6a572d8c0e182412f972cae6351a4228572f9b5e3a7c25d8ea6ae5b124433457298f2e33dab79cdbf1c3e52e472156e79b4a39241408e44ad77083c19e82acace305c4af9565b9c0a371c0e28e20ac9b094c11b564b9c4a38ac1408da2a53f4a7c6f555f789a611422b5c6090c1615ac23455dd8ba21142a56d4ad1c8918ceafb8d868aab1ccc319432b8656182430395dd0cc651fc3aa94ef06da4c8c24a848b09221c1c389868718f215442aa85d1296e04d42be8025016e1e646988d672c9659342af8ec51da612ec6dc564d9d963b0425d8db4ac97368470c84bb1c295776abb95978b2e4b22ac8c0f5010955de3438c791b313a5674a8edcaa731e6469854ef8c0e1824a33c07d00f6199a940c6090c16564262ac6070c1a0a5c418c255041d1ede29487b6865720c463a832b19e61a1c1b694672aed20c6192948918aa165c4184c558c0e360c3048d8d0cc60f2c32595771ce252d40fa8c1890630cac6798ba90c0e18241b783712592199c03e849503ce3152195d4ef0c0e360c3048d8d10620caca9c8c74865720c494082e729de181c6c18325065630646ad80ff16262ea48cc81df1c9920c694082e729de0e0c3038d832b2e0db463a95dd06570c34392826503ea4b0c418832aac471c4caefc48f0aa5575e004942eab2f232c12d86071b0618246c6866307964fbc3258e032aee36fca5a83070206397c0d18b12a5030e0c3038d830c12363494095d70cc60f2c3259596abaf4a041c1836d07b60e0caeb55978c0e360cacb948918ea39c40fa95dd9832575ea5a83dcab2f3a5c347869706da0cf47389577296a30645e182812c9636faabbc3cb0f2e365a940d4ef0c0e360c3048d8d250254e61b683cb0c96198c75a54ef875a0ec4a7752818c0e360c34b8687291231d415483ab25023062a77cc19296a365aa0dc4e901b54fde08d94eea763125c33353898f322c4a9c1c4952e454dfe297858d263536669a096e71b314d063cc8d7ea60f040cb1143a1ace20e828aec52f22b94b9e17482f31355499e19f8376a40b1b6c3a08c20a2e300fca9c4f359e6a3d3c1ac971ea2b31e441e54d95814e34aa064d3070191364e679878d19e136268fa9146915322a4b8d4d7f8f2e0f2a6b7c4a10b55102620495969abb1cfc8a34d4782264dfa693c0512aed33be8b8971a98bf0ee40538c5f18e132b68ef95d7058931c61dc9340982b085cb4f48df893e237c933971a974b059c9e54b0fac9a45e21e5cb0f174a0f2c6b78cad19de05fc6a38c7105861e341d78d9325ce174c16a8c1525b60994aef8d26995b351c6388cad1b26)))) (q (q (q (ReplayFast.packedGroup 6 0x3a2412d973b053a039617e92b9272e0f6a066c0e51d120334b9e4145ab56376a066c0cd233203f46d981b1029d03360b880e51d12004c40080cd1cf6051492684870a29195e07e9198890f106c05480891bb6115607b91988837181c306827d05024fe473540e581ca5dda0a7c5ef1d8d03960a78ddb083636cc04480131002033473d8145008e0394926803502ba5d9c0d18e6b04821ec43fc81e503923adcbbe81c11c2a588471a441b829e376c12d80131002033473d8145008e039401a86070c1a0a6407f8e6b0482106c14e945905fa38d4159808d2332394c0ae81c10f621f1c063441b8c1a181c14c8e6b029e096c0668e7b002620043e781270d1e1a5c38a8e9f068a0c9ca71827d28e6024471a810f033204a40ae81571ca6385498388db05c9053e0098801019a39ec0a287cf0096053c73596711ca6057420d803b011e47d408597691d3e0c9c0d281288837033473d801310020514b388e5302ba1f3c9268db3034607a413e80a9001204aa0f4c0f904b60c1a0a7c04b04b6004c92686070c1a00fca44820f05320cf4192827d1b663a7c0d7940f27f6055c71a93f71c29051676186070c1a03cc07380ed1d12376c6d9976905325dac74f8e6b04fa538a066c0e51d86094490380cd01e6039c74482cd1bb5039623781e8819b0334abb835f1c2a055c1ac8eb722e200d490d87dd27be195a066c251240e0accabb83591d6e0d7c70a86070c1a03943ee87c9028a3a241668ddb03a25c240668db309d213ac14c8ec11cd64a041248ec8828b55dc1ac8eb70c0e091c73591c9067a106c74f40e5aaee0d6475b835f1c2a094490383470d1e1a5c9ef94e71d120b840e381cd048e092c7298e351cd63b2407b885f007e3b048d294191d89004e09387130fb2004cabb835f06b20d1c70a8eb729ce071c72985ef0aad004e09380351cf6011c0a280e51c2a055c6ad84550f5a004c76180ed115636ca009c0131cf6039470a81571ab600d402384550f5a037c08687c50566037c3ec885d0926121c24a8ec51d823b24a81855f0c5e0304230941b1bb5004e73d80e51c2a055c6ad8035008e11543d680df028a049c0a78db31156004c76148ab8e2a181c30680f301ce03c47448ddb1ca6096c14c976902e2462a009c0e508aa385473d880d10ba1f142498487092a3b147608ec90abe50ec317801308bd1f1673d80e51c2a055c6ad8035008e1f6422a87ad021a1c1c38a870d0c1217c476294a725a23b04a0c950306923adcbbe8e8901de5dea22ac6090c1611bc0f484550b263b2423b94a51d81164e12f87552705115623787070e2a1c3430485931d89053e73d80e51c2a055c6ad8047006a1c1c38a870d0c1211540a7808102ea05c47628e5301d21eb40f4859388ea529cbb244558f8a01f406f87ad03d203ec0828ddb1ca60714b8441e98c0e1824bb88ec2829f39ec0728e1502ae356c0868047006a053c74481e91bb603ac3d6846f0fb21c1c38a870d0c125acc0a1855b25a23b04239845708aa3b0c27d8b7c83d303ac3e296b32e11053e0728e150f8a053c6ed80e12ef25c220a7c14503d2053c75b41e99cf6039470a81571ab6011c40687d9006a0d2411194e703d207347358e35007e5344ada97730f59053e12d82d106ee4f84209932d2c3503960a287c502ce54b475b814f01ca3a24a5688ab1b66164c6ed82d101aa00940a548ab81ca3a2412d8167028a049c38a86070c1a0a64465918a8b271f14a968eb7029e039474488ab08de059c0a295ef1cf6011c01a80e102a2164c762815f2edd22aea56825b115552b6304860b00fa03e408380ff1bb63b0c6d9940109d213aca5640e582ce051473d8047006a1a3c34b86090c160b9c12180e505be052c01294dd2b0a01f406880f701f6119c7298ec31d820574a59558582ce051434b868f05ce039416f814b004a5612a6ec0df01e6035c27d8ec281cb5d5406f80eb01ca53746d957559cf6090ca968eb702ce051402380352eea5dfcbb687ad02be5d54762576d88de5db4764825f11555dfe73d8047006a181c304977f0f5a11bcbb69521aa423b22bbfc16702ba079c72957759cf6059c0a2803529de3b24bb695cd02be3b142b48150829f059c0a28e7b008e00d430386090566053c7448243056e376c0a5802501aa01f406f80f701f6394c761815d0f5a5dc623f94d51d8a1d54a90552d829e195e2108e88829f096c0b381451cf6011c461803506fe053c761952d0cae3b140af847f2edf356c3d646579d861d342b287551d823b24a6a862f048a1ba432b414f82ce096c1bf87072e7650a408392c92a5e15a40a7552d81e203b47298515a30236ca0a2ce7b0a2a05129e9c0f103c9145628a815d02be394c2f98ec48a2b0d6c75b8347101a00d4303860d0a2a356ca968ec92eda57349e981e91cd600fca448257041e0cf492e8e9f2ee2376c07280e12edd5dc602686090c164fdc71a8385157a18bc76085030aee11b29e9d3d3044e088c6ed862f0566036c2818ec0aa5b14541ad8eb702ce01341a38047101a097cbb88e6b03d24f4c1118ddb05660ad406a8e89002e023ca968db308de5dd43d6577184be181c306803f29da02149c1846f1d861eb407680f32edf36cc14c8e889ab7181c3068241048609147358e891d92315414c8d5b1b651456303860900fa145412297328a2b) (ReplayFast.packedGroup 6 0xe9455c817f15b510fe073808d0a2621ec92c80cb0566544c43f87d102ee1a5434780bf0a12141c34b87150a2a15a41d28e0f1d363aac20b843f0bc2574c6fa45698b721a54343856909c62b1a2b4c5b91bb602fcbab8e59087e37ac19f94b68a2b17ccbab8e510ad24f9a008c0bf00261a3c34a8713002214547108df9153e395c07387bb1cb616dc0d0819b1c9a37ac2a68e5908fe387425b85770a0e3954275851310f64964a8a817902f65d5c66294b72ba60f542f0832b0f1a35022bbc0e7017e18248e5923709d2144c2bb887b2eae1f0a70eca9f1cae02fc34786950c0e182c228807d090a02f42838e55296a394a3ddca9f0a92153c3dd81449bf338846d2929f033e153c72d4515802237e400985ef017e01043048e1d239638d4037846f092212342479623259a042c08986870d2a138c3bb95971cd614540cf8da11b6a36e40e58e7b8abe528a28ac7130e0e15f476785151db139ae38986950b6e38dc71c8e3f1ca713ac67e4e358d0e1a54303860b08a2138c0828db383ce01fe02087130c0e182c040807f00d601e40b98db308a1387634a868f017e38542fa85069c2b1a5430386870c16121422884f509c537e62f78ddb8be6376a6d9d6bd1b65376e07e871305c6154a6d9c713089a154c0b5952f026933f66d98d030b7e33f26d9c5bd0b8235026abc16b230134d63038d338c12198a54fc6070c161234afb48ab8c0e182c04884d926aa55622f3c04d02360392097c6070c16123426784511cb6134c2f34011825e004c38986070c16004424684cf08a2154c26985fb1bd6396c2f3c1b11b49004609780b50021145e8e585df246d02d638985f30169058e03595f2816b17bc2a94011825e010c00986950c0e1a1c3058deb1cae039c008848f0a921594a8584511cb646bc72a8e07096e138caf681b309d6055c0868e4d016a3924096887f0a2504b601a86070c1a1f443d8812d047e091c19282111c89004672b80e7025e37ac05f80130d1e1a5438986070c12182c72c815f002213a42838485246e11442ad85770bce154ca348e0706564b5c6d2810d035e022472683931ca249c40e893f48023395c72c847f025e37ac0af851701ce004c38387130c0e18248e58e5509d6058c072811b0afa381c2af8d331a6a1eec72f97410c9a00441a395768f771c4c303860b09225cc20b1c013025e37ac303860b1b4a06c472d95dd0922051672f8e591cae1c1c735412f802615342a78163028a396c28b9483025e369228bce571cb202fc3478695009a01448e48e070a0e499472a41458a9e1a5430386870c1605ac0a284512302138a0a2c16b0289145676e8e1d0e9e157c6ab41638a9e181c305848d08a2134c2fa8da51cb604be0da951b1c99004e0098df90a2e38d408a85151bb6058c0978ec70d2a1a1c2f985f12a16394c26e8e151d3e0714a4087ba8a2f14546ed8163025e1a3c34a86870be617c42b28e531d861ddc760850701c60704239951509d61f3444185170dd21e643cd8ec90eaa35323ddcdb30a2a376c0b1812f1d8e17c42b28ec32e6a3b0427594028a2b058c0978ec7002637e4025966f1c6a22ac28a8e150be6394c0ac8a9f1cf636ccb9a87ba9cf722ac343812f0d2a1374a9e4515802637e428a8162915717c40b1c8cb025f04bc2f78e52828b01f40f3412f802637e430386090a963b14097846f09065cca097c12f0bda3b0a097c0131bf2051471a854b025e004c6fc841b1bb6038c762870702c6385454f88ab1d6e3b24735c7570f8b1d3c3e248ab802637e420d8ddb1cd6223445587d70002050a735c5831d8922ae02186090c1a223444992590fae486c0a38143047e0d1c0048239018e086c73d4163802637e420d8ddb00861824306804d02c64f2ca41855b0aee36cc9408ec10066223427587b310b649642309401047e0acc10e82371cf5051609780131bf217b42f58ec31d8a11fc07881451c2a52dc19f88aa828b05142c585830e9e3adc76447c58dd20f2a0a2c88d24b2225c0098df90f8a532c73594d300ce08fc12082471cf63a2490382cd05660512940c6070c1216042c1874d0e9e11bca90412f802604bc6fc51c98e0e1c4c02680510af93a7e0098df9035a546c74f517185560f8a75bc6090c16156c2af955d1d81356e55e8cd708b2332a54fc0131bf206fc0e28e350836376a465c7130aa122ae2148e9e8a2b044ca8044878d0e1dda20dc04b2cdd04be0b0854b1d890396306860b00765c52066c24f059a481a009c0131d125cf42fa80cc8027004cbbb80e5019a068c0d38db309aa3b1a009c0cd2e763b2407281270e2a181c30680131b660a64a2c8e6b1d3e0d141938a9e80270334083801301d25dea009c0cd01ca004c926812f01520224ada8dda829f0b44996412f819a09f49f940e5819a04bcb9d80e51d9104be0098e35029e36cc0cb810f0f9e04ba072c013249a38d40a78db3032e106c0728e88883703ac20d93fa81cb039472983250c8e03340b894952445039671a814f1b66065c08780cd00261f3c926815d29b2121c094827d08363a7c1928e8904b6041cb9d80e4829f38d428a814e8f8b011c8b895771cf5145606680130f9e17ec2fc8ec5087e3b1a243c10f00261f3c0cc8129064a0c9ca448e6a829f03340808e35021e004c3e78e53298605740948325291239ac1938e9f2e7a)) (q (ReplayFast.packedGroup 6 0x8a6114801283ef09440fb436984be44fa128ce5300261234a4d41f78e26004c729848d0aa6181c3058451096e36cc6dc801101d21fec92681f700663b6c128892527d23a041b495cc8ff702acabf808b1bc2106c71e43699b721a5c343860929760cfca6582af1d5639bc1428a8084a3394c6d98db903ee249476d8ecd0092004407480330c0e182c009848d08a212dc38985530082013c1b48de101f6106c0668e3d1d26022c12587fb296e0944b5e436981d21824306957f0f724964128823704720accb8481c9038a3aec1b48e1a83ef07dc0094e6b8d1e1a5c304860d04a208dc11c91a106b2041c99f4e539bb6004271ad4cb1b4d38ae2ad855f2ba638622b4c1c10ad1387670e8e3f031e380270ec195034e37a270aced5034e37f26fcce430c1238f47128e05006e092402287b30ab6157c91b8e369bd711fc289923d0b05376e0ee85fc9b67004c00881dd153e17f2691c1c12a291f4600880e30c12004c24694a7246e249448b94a9153e1f446918dbf1b7236846da8da70abe09243d94d2380262a7c3e8801101c6181c305848d08a212dc020868f0c121834abf87bd0f6208fc93f87cb009e08e40188085020e0d6499c4cc59b3a36e46d08db50836157c6d180af837e02ba56dc60900261234a539237124a52a4303860b08a212dc3898553153e0044020860d29961f44427804b01f6106c01891b7010e08fc12d87fb157303bc0748daa8ff7245c3fd4925ae8a3b342418ed0922f05840ac8e1a8ff7486c3d687fb249a07940558da1037e368a427c7d1295237946f08dcb1b3a37146ee848302c2092407488038abe1eca023c049008e39f23e8c0370066369a3e5c23f240e49fa3dfc0f129d515ae6e08dfb1bfa15a6275926c825f3b6ca788ed0825b181c3048d211a46194c68d40af8222528a03fc04b00821a5430386870c16123c2a4817508a2564427140118022004c389807f1b92012c096848d099e2a7c07d80af025e532c2a9412f825e010434b8687291504be303860d27f102be0968569091a03ec54f87d10a9a37ac09780af29ea5b9a057c54d0c0e182c22884b71b4a01042b587d30f7e02bc07587ca8ad737ac02586970d0e1824ac48e070ad605a4a4591a12e822a023e8c12d0ad2397c54f8da5099e396c38985532592106c710819f161115a624684cf01f6012c38985930aa6051612f91b6825b08a40968e570096010434a86870c1a182c72f81450dd2153424785491bd6145427180f5011e00c408585690f9753d47244569896e395c72f84810c1203cc28c887f0fa204acac481551c0e02142b582512e822c1a096ce570096010434a86870c1a182c1148e5f028a1204374854d0a9237ac28a8e5b09c6066c0d984b7011e3884726803127ee51640858e071c92055c0798045025a4b7a03fc0130bea17bc03f40b58c0e182c2b4407f8be601fc11480b480ff01fca2047c58dd2523a072c4f72395032e24295dc816b37949648de10f8a377a008c013002202d406580130bea039430484e92396181c3e586070c124c8cacb40e58c1213a48e5849101ca2c2438392a48f97198c58480e59dae13ac76840cb8c1213a48e586070c1639542758e57091a133c54f84511b4a12dcabf87bd0196153472c8da501c200cc072949b1cbd032e38985f10aa502d600880b50195145e27a91ca8197004c30386870c12182c065848d099e2a7c22881f72c5e526c56f8add2b2e5d8c76841f78c12472c54f84cf1c29032e0098229017e1a3c34a80cb0a0e3b44303860903ed032e3048516816b004405f80130d1e1a54303860908a602d406582290bea141c76b81f795be07dc56e47c382ae5bea3ddc8130f9508a63038491122d032e30386090c16395c24684cf153e11446d284b70066022407080ab0f7a1ee492c80cb26461f444278e5f01ca39642a68deb2b12381c114843f86be55da114ce5f08ee114cba08e4708c20aec2ad93e71ca1039623b880f0e2615fc2a994cb1c8a0924ade8e070226351cac3834706be39441148e46816b0044284869508a61a3c05f8507016a03940098e5b0c0e182c21f85698922577221fc60915be181c56e81f71cbd039600980e501fa17bc6d940e58026004405a869508a61a3c05f85090a0e17bc3048adf0c0e2b7434a86870c16138c228849103ee3b7205ac45308e60044009843f016a039228ac7130c0e182caef8450816b16e434a84530d1e02fc28485070026181c34386090c162b7456f80b509c611445638491097a36fc0fbc64915c102d600985b90d2a114c34780bf0a12141c23980e70e2603f405a85b715b6145403f8929124a182456f860715ba1c4c0fb85530b2e2b8cb96864b1c8507de2a681f71c79145656380bd0b7652d457241f781fa010425b844d0a26541c43f823f100656f470294b72996239c8d08325067e38947158e271c5e09fc0fb40b58d2a114c34780bf0a0e24a4a4180b481cb1a5434780bf0a12141c07380430c0e182471085150bce381c56e8adf1252520c0728deb0216055c2b4848f29be08fc32686671cbd15a62dc87130aa514560738da5011212f492780aa887f1a54229868f017e1424283843f0b721c4c34a81770b6e1454ba58ae48a2b16ec56d443f8b721c4c34a81770b6e114c34780bf0a12141c23980e70d2e1c54289887b24b25454ab3843f0752) (ReplayFast.packedGroup 6 0x49fc19e83a51c4e104c0e082d11b9904b60fb800300c2017411f801301ca133c9f580110d2e181c343860d1c0604b4a44820f064a0cf413e8eb5034a088c6df82ad281e1fdc44781e5083a3afc12893e727ca156c3a6858884a3387cb7981c51bca053e07c814e844707dc701801101ca000c0969489067a3ad4303860d0532109474b412d80ba0044009927f0f9639c4abb83590566091c1a3835f1d7e3a5c70f81c7019a539c6f287dd24b61f247219709115636fa065cedb049239ba001c01301ca153c0018dff002253840658047002603942678ed301e24fac0878e3d025a22ac6dc412d8006004400980e5099e4faca708dff1da603c40658047021e38f401a87ad0f9e3b6c766941d0ff201040d19435285e079470d810b009a4fdcac38de103923aea001c01301ca133c9f580cb0446004400184b7025a0944023816108c255ca128c0e50026133c9f580cb0c16181c00184b70a9e04b41288451010201f4023822300220584455953d016e009428b8035021e1ecc71b855b0abe0534702451782c237ec6f48dc11a4619343e34251808e00440b08013099e145c6fe80350f6504b600984cf00221efca9e94ce8007004c07284cf002209440728013099e4fac11180cb0006011c0088161025a1ee423087d10f5a019c92688830f461fec2a78dfa8ff7133c2a784e91bfa37a428c84eb0dda370497e8df08fa3011c008816108c2019c44187d08f73004c267854f09b237f46fd84eb2a7a3702096c0e50026133c9f582230196011c0088161006a1eb4033924d0f9e220c3dc87d109b21ecc92185170e9a1464327812c8fa3004c267955b1b6d1ee600881a30f5f575c05547a383225542230c035006e00cc71a8d9e808f011c21f94a8800700440b08013099e000c23085170a2621fc326c8912add145e2ad801102c2004c2678ecb0092157c70c8167279638e40878e2b1bf9043e0c7810e88c3004c267801104a3037c3df94cf011e5562001c1610b06223442d800301e203bc3df8ecb1d1e11840668e7e8007160c4498deb00063b2a065c01301ca181c30580ca844700440b0801301ca133c30386090c163b5c07882232396121491b84e908a2156c25b8dea844700440b0801301ca133c1118dbf1dae03c49f58ed1009200cc3d687cf0a9e1ecc701855b025e50bc0b3810b0299088e76880490022004c07284cf1dae03c40b093eb0a9e380c01a87b30f5a04bc3e785e7285a390a087c10f29bd07de009854f01cb03943898553002207dc0d58191035238fca8d8eae83ef039438985531b6600446dd8195035a368ca8d8dae81cb394c009848d2936181c30580131ca612342288523044655dc28b81f70e26004c729848d0aa636cc00886090c9a36fc6d582511502120c02580bf01ca33148db8373296d1936a6280111b662ae411181f702c2181c30580131ca6123422884b70e26154c02086090c1a00cc6a394a7246e249402387ad243a493413e80ab2afe021c045864d23ea04c408a82132c951936303860d00da012c107884e8a2f088c0fb8db30c0e1824bad87a3009a01448e48939126624acba7812f0abe193428b8db48f471c4c0098e53091a5aa42a9451784465d6c00881f702c2181c30580131ca6123422884b70e26154c6d98609006603a46a394a7246e249402387ad243a493413e80ab2afe20c4045884f083637e2111c7130026394c24685530c0e182c2288db30022010411482230fa2148c8ab8a8101d2145c3d1824f236d1e8e5848e968a2f004c0208e53091a08a43dc87d1002207dc0b08db30c12455c54080330f46039440587af0a2e497a3d1c0111b66394c009848d03ee08a402087d122ae2a0401987b902c2249402387a30f621ef43d747d184521c4c7298553009a00840358adb29961f423d7c229068e00440fb81610c0e182c0098e53091a114425b8db3008218248ab8a810f5e02ac91b8087294e05248fa47b98e26154ca65927e8f5f00cc055957f001637946e687af1bb91e8e1148347002207dc0b086070c16004c729848d08a212dc38985531b660104306804b01f6455c54080e90f4608fc93f96bd0421088e1148347002207dc0b086070c16004c729848d08a212dc38985531b66010430480ef0f72088c02580fb01ca24943fd80470f46455c54047a3883600cc3d887a30f7a02ac043800b011650dc71347fb845218240098e53044603944928713091a154c20d87b9002203bc0fb81610c0e182c22884b71b66010449f8a810ff601244988937128e192c76847fb8066181c90e87b104fa0a043de91b32aa23892111c7130026394c246855304521ee400880ef03ee0584303860b08a212dc6d980410446202c49f8a810a2e1fea540cb091b7d24fe1b88e6a9017181c3048043126224dc6f28649127d1fee01986070f6248743de827d050255fc8d98dca8f73092c12394cb1ce1145e00986090a2e2492111c01101de0b9c11481f702c2181c30580131ca6123422884b71b665314a6482510066088c7418dcd0906599a111c0111b66394c303860b0026123422881f70452094401994c905ce5314077834702c212dc3dc8de50906573490e87a3249a0ba440580ab0016088a3dcc0330c1255fc15b87bd0f721ec492c89252e8e5002128c6970d1e0b9c16f86070c1236fc6ce8da9056e2a3c54886491525))) (q (q (ReplayFast.packedGroup 6 0x25944c28961253a127c24086b122f1179e7f98f25032e41c22e1c71b0b271ac4987418d831a450cb6f457787625b3a28ac515241600f4020856b8e12155a28ac40f0b8a5c6413a8019002e061c1d3418d8e72482c00c8073008200f422d814d0dc61d8c00b801d007e01d403b95c70bba20f493985e32e7e0f94208818d0b7217bc2e885d30e2e12d48c583a907be09ac34f86a10a2a15dc0ef856b13fa1e644fb4577925a252c490817f093a45e22b5c03d00764b3c09f89c30f32270228ac01900e6053401e803b138e26fc28a891a8ad341a47cb90308a2b077c28a4517a8fa169228ac13f259d13de379889c899f25844ae83af2ca512060be817b12c111de7fa966520e5118636082aa887f3bc47f581911fb910962ff88c7102e4b0a20fc6b92cf910763cc8a58870b00f4020858d0ab10d16027804b0d3a1a441724251ab6e0b2c31e802f046d08a624296cc84470fe41f58c3083ef1d843b383dc8283150438c412d8e6a5052087c799157d03961cf8188819b000c21e87130aad032e38994e9000501762f78047800610f4465401180be000c07480e30022011ca678d9d2e7603346df8da9019636d4217862f00ba3684ada8da3022206fc072845f285652aa072c0cb1b6a157c2f88db880bb03a40238011299e5cec6df80e31b3a03346d480cb1b6a18bc072804b27ee0172072c0030c0e182401f810f1439017602380e90022038c6ce80cd1b52533cb9d8dbf019636d431786970e2a18246d180e51b5e0e9455e838500b9043e3088da681cb011c074801101c636740668da9299e5cec6df80cb1b6a18bc00186070c1231546d3861103c62e5202ecdb105a256e2023c01101e2037c02e87bf2ed2023c7538047083a3ae202ec60d0022181c14c80e300061824b9d949f1bca372c308805d01ca043c474843f1bae37846ee87070e26181c6e2857d0abe071c5c3410f81c6527c0728de100ba377400180112e76379430686070532372c30887070c123734317810f0eae35ea087d73b0e9e3792072c0e3293e01746ee800300225cec6f2860d0c0e0a646e586110076037c304849301ca37343178a1f24710396027923880bb13d402e40cb89ee017205ac731061e0e4202ec6090c16567a023c2d101a9004e4088140802303bc6e88ab901e2527c74740038022004c001854d0a92011c54f949300ba2ae405a815d0a2a12dc06587cf00fe04acac48dab0216368420f95871b61032e00880130006011c247804102ea39ac21580cb002201740098047153e2ae405a815d006a000c73995cd08ee159474540cb8022000c023805d0b2652c203fd24d0f9e1eba023c68700ba08a40658013000615242a685150d2a138c00880b502ba00d425b8609025a01fc087848101ca16340d392371d2a011c91f410f816a004c001854900223b740fb81a7009211cc087407f80ba000c009868f0d2e1824306823f298a01fc11c9649046d043e00880b502ba043c3e18e430bce387a072c0e5161107de00185651da104b607280030452004c2a4854d002238545848ed681cb165c00140cb80ba004407880ef1d1d02d6008805d0026000c2a6948680bb1a1c00980030a92153428a869500ba17c4271405d80262a7c001801100ba53d43df405d816a51640098a9f00ba000c2a4854d0a2a12dc00881dd019637f46f480e51b82070409687cd24b2220c3fa81e500c6144c2bb84eb1bf504b600881c10026000c2a686091a464fb4ba38dfa81cb004ca7a80028197004c00194f5016a516407f8013153e0174001848f008248e4008815d009a014406580e5021a470cbb08dc681cb004c00185490a9a145425b80111c2e371470284730ad102d607f860d0c0e0a640098a9f00ba000c247854d0022010434786950e2a0d1405a94f524721efc026804f00a2141c06580e51c2e37147048e0f09d60c9c4d940e58022004c00185490a9a145425b810d2b12470c3e987d5038a20144248de31b9637346ea94e3078e170a065c0110f7e004c00185491daa377c70c81c529f102d6009800301fe123c02080b5009a48e205ac013000615346f3801102b2004c001854d153e37f42a480ff00ba145425b848f008253d491c8dc100a207146fd84730ad5017600980030a921534008949300ba516405a8e01035a37d205ac0130006152400881a7034a3aba02ec013000615242a68e1d0021000e00980e5016a0044303860d000607dc02e8edb0196092c12482451d263a0414c851704a255da02ec1f7000608fc00980e5099e4fac008868f0d2e181c34386090c1a182c096824900ba13642288485044655dc1ac8237087e1094a44820f05320cf49d744259bda39a47048e6d021a071c73d42238c0e1834a62829924fd0176001812d048a07dc0088223002207dc001812d049208fc12584610a2e017421f84248a2f531c62a97531bd9118634b86070d0e183473196bb29111096304860d046e0accabb834706b2004406682511bda369c7348e091b96071cb84915f29cd0946a768b088447088c030805d047e181c3068def298a36a493f8e0b03465224107832504fa503ca5c87f71c4e07940e281c71b9a053c73c422380c2017411f86070c1a10fc6f78da924fe5224107832504fa53140d1940f0fee079421f927f18aa39dc20e8e79047e1a5c38a86090c1a23a446d962106b6) (ReplayFast.packedGroup 6 0x6a00bc01b0f32212401d8739031a005c209801913361a743c4403ba682006a00cc849002e006c06c818d078e0ba43cc879700320f2c1b689c1057e1f74518401980361e644e580178f5e107406c801b06020db403a801703be25fc3ca897a802f03640388073007a00fc8b181e7083e01040c683d324f600ec00c8017058501d6180840d0bc6005c0c6807101aa107c06c803d007e458c1e9927b00e601d403b8915121e249c1fa959c883f036401e803f22c60f4c0c692e70fa2266a180c0d9007a00fc8b183d30602063420f92e71319107e18080d9007a00fc8b183d305de0ba44cd43018082178c06c807100e600f401f916303ce06341e9927b0076006400b8301058603640c6803d007e458c1e9927b0076077c4ac895d07de107c7778f3b07261f2a20fc1a303223fec1c98fda860301cc00c814b01b201c401e803f22c6079c00b818d01aa0f4c93d807500ee245448c890f124e0fbc0628fad1f263dc41c981bf1f090b0e78d8fe91c921ecc0d892bb030e16c485d40418e721d14b6f401b85860c044ef80d9003600f401f916307a626844a580a7031a26bc174804100e601c401d898503ce077c78d43cd9dfa00760e28ee080370b0c4e68041007600fc00d83a9075a0a9c4d0401b883e0b0c4e683cd138601d40c6801b046a26bc3d78a59057e28dcb218627149a196c00e4627879a1d34b6f441f8586063446589ae879b0364161836d149a1e6c51f40418586036402083cd268e00721e6c18d24f50c06161841f003b28fc161818d135e0bbc161880b031a01c403a8305058603641b687af14b21ce4515818d003601d403b83010cce1b6ca3882c30f5e29642f182c30f5e296400e80770f710c0616189c300ea063400d8235135e1ebc52c9643146e192411090fa81b30b0c0c68071002e00fc03a8805107a03641808305079a191c32689af147e27bc4ef86270e620bbc51589a103ea4a0c7d1464d860219343cc89d88c9b1cc43268799133519363cc8731079a191c313818d00e201d41828805058600fc51192e707c6439a1e6c301100a0f343d289d90e62266c944864c8f4b0f34180880505861e644ef873113424a2420f8a2a8e6306340388075060a0b0c39883dd2c6d13063428788860320f418089e905861e644f7430186020f360c6832993560b0c0c68799135d0c9e1ac964286031e941808849100a0b0c2858a3f13361c8c1e685e10bba27dc9c28a0c860301c40c680750f4a0c0436c8077107a12dc292803f00820c9c062884f12a6098c1748e9121d63a348b488f922220a1401f807100ee20f425b852521d6201401e8ffd06520b0c26084bf0ee62612427c18d0076006c79f82b9056e3cd2193c071031a01d43d283010db2126c03b883d096e149400b80d9100a0b0c01e803b007e01047e48ee71f4a3da44278fb109de13041408327065221c49d389a08f4b1b6424d807100ee20f425b8525002e063406c8805058600f401d803f008201d445588c71f923b9c7d28f69109e1304193832909de21c43d28773060a3ec4465c2ef147d231e06288cb118d1a76342869c91970b0c3cc89849157142c46388cb0586142c51f86b1100a1c8c3ac86d9002e01c40c6883d01b2010445589cb061a0edc13388ef18d6210c25c8dd92cbd232e28582c3147e1b6442483e5118e478451885e10bba27dc50684590b764baa463c0c512f522ae00b8071031a20f406c807511560c144bd801700e2063441e80d900e600f401d9637127a0e4c0f381df255522ae01d80411f7e12ec772484f807601047e484bf1dcd21263d7841c907b1ebc2f1841d948e0b0c20e481183920744816480b8f362932402c9b905861e644dd47fb8a163ec23eec41323c11f4e1f396a48fa3063497382ef13191f2e0d1818f1e19196630886588d3b0634038803b007e01d4349869c8f931ddc35f83da857f099c15f47c386320daa3d9c03d00764a6a2e1c72527550b0e2e182c28c970884b8d42c385865b8451496e10f36288a161d6e1031a01cc038807500ee0b0c4d689150cda192c96d89a48c9706344d586530f5e26c42ee89a7007616f463c85d30d7e3d74053898c8587192c3d785ff05861a8c36687af14a61774509875d128a4b6c63c950d13ba1afc1d4849d151a267a325c18d00e201d4182864b05de0ba4a5a899a8c97174cb7087af003a01d403b866d0f36291c49e87b30c9628c432087bf8bc61ee62f084648f6700f401d8f45200206c488e44258d5e1092267c791099d1ebe3c887930796170c3c9878d147d1e8e25e91108c4f00fc02086268e630634038803b007e01d4360826f0d3b0c14155464d9446107c4ec445b8be2137a0c6c18d08b61e34326445b8b86116a326ca3f0f2606322e1c5d3107916de02287c285c30b848e782da8a2b14c42e285b688b7116c0c684cf8f260f2a240c0452609118e9cb831908c608cc3a491cc88b71e440c6c18d08b6294c3cd8a4688b70634020803d08b6280c4c4883d0b7217142e885d3129e28644f08a5902f61ac496588a30f4e1fcc47d932f137a0db44e2838587e259a20c6c5e30c9a06344bf89690a2a170c1c2896d0bba25c424f8529121e12042d591431146479426745c38b8a17442e9890f12e225944c283c90902170a326c5dd031a1b8c4b8883d2b8e178c2dc85d10ba60f942078969121e)) (q (ReplayFast.packedGroup 6 0x1c642a8843d000522ce03c837690db0fc4185875d0a5204fc4708835278d118e36f8275081608cc9cb846305ba025c17241f983f2154a435d5192af5207e37780f30a3120760ad858924d201ca3f2c60108b223223dcc2652d82210c1c6401385e60ba461a400f8c0e1c62005c243001e1f1c06380090016004a3bec03f2c8d1dce2678d98892712742de85a2807b124c01e467382fa31c21c5c70307150e3e1e9838e8c7718ec8be462fa46e141a30cc75d2df116a62d490db0342430a2d4c1950326449221dc1350056083220fc30308750a367aa8f370c5e3d72130c261051a107a1c7c20b22a209bc35d94f32c350a363cc828d144224ec2d483c90b7e0e3a2d4c03700721aac4d0438f91ee24f2146c5a9071e24ec2df89d70ba20a322ebc2030fba15421c7c7990b521ac41c7886911f2219c44c849d0b761dcc37a85a2883f098420f82610f321e342eb46179aae17f22ebc5dd148916a61e4893a899302440c244c584ae0dda20fc79914150a3601c86b9089e18648914261837a132414683cb04c228442ee879314a109861e585d3006600dc01c94b5133a0bcc3548943078a107c1438819103a22944358261271a289c4ed86b70c321df220fc5bd25b6276a146c28d25b6174c63c93110d7e107c4ca899104c222cc43585a91326178c3c989a2851b0a341d4950c851b1f9435a859725b600cc01b92ef0ce628842e98c792a1a1a2c30b88b3116a207c143828d05d219ec3408265135227249518a4510d61ad401c80030066131428485fd0bae07742ec95e713ea1ee44bc4617806e00e48a28617136e191c3ab833f284519ce019803705e60a1c40c881d114a21ac13085a913ce178c33947e5a5b600cc01b89d70fca174c1798287262220644e988a504c11f9696d83c5123d19ce3c98a2c8baf00cc01c89d71276282c35a938c8993292c2cb8a4b0992178c2eb8a5684c31a8c13045d78f2628f22d4c0330072126c353850b098913262648a3d0eae1ce42d444c98c8e27b40de8a3d130613242d4c79314ad13262f089fb0bba232c50a438f806600e424e85bb0991098601b80390c92185a0dec1bd14761e4c51741bd837a177450341bd934a28d40de89350b7a4b6c4ea41bd926a06f413083c5132d09864d28a35037a5a6c1e089b4837b00cc01a82610cea19cc2eb8abd02fa06f43f0889922ce16a4381838e8baf09842eb89970d6a1f944ea45d784c21a844d292b3146909862eb86f5134a28d401980390fca275424e84c910ce21b444c881f0b525ad40bb8abd04c226d439292ef143509864d28a35006e0f54b0d8313132e0e9413091488fcb269496d8a348c3300cc01c8035089e453c7a9901105460d0caf08027005658548c645d7934a28d40198037007200d44ba81bd0fca49d44348619271a286c4ea915b0bae113c8a78f532022426c1a1919f00f24b8a4bac17b12e926963cc8a2e93431c8430c407782ce01da4cfc73308b21b4424f852924de13b200bc0171b11266e00b8d269333005c65d498d802e5af218dc0170635262600b8a98845b005c1164985802e45ea18bc017062d25fe00b916a92f7005c9134971802e44ea2d6c0170b5925b600b91ea92d3005c8fd4965802e455a4b0c0172495239e00b88e68967005c25944a7802e129a181c0170605257600b91f492b3005c8d04953802e46924a7c017232d00c600b8030810b005c042480382b6200a4a5c6d711c91e8e4a587a3223612ec88947a3897e1e8a4a5cf431e7e12e479e494786da10524a2c28304fe3cba49fc09f096924f63909296926f1d8cb4b4933ae3647dc9e749318e261c243879250925b1b8c36d8236924f450c6344925802e124c917492182b6157c2758dea923714bc8dd491982fa47423dbc6d10f6d2456202939c80ff03a403f43918e5e0e42487c4012e4923be20092868fb700dc3ed48e58e5e2392357c75d27690a26357828891b71d9c97a47c58a121f121f9c3f32eb90fee34883fa91971b4490f400782ae001a257c0fb2ac901c6257807088c7102c231452b8a5635ba463c0e12e1122ee3ae939a916f1d6445b48ab813a4672427c75d2ba10a261d5828890931b2cb64483d8eb2597a3adc75b2d9504a61d79674815705ec676401987ce5ada006c6a72b41001e0868128800b12ec00387bd0156001400680188c4f0f24313480b8e7a5192402c3bd26991f7600b844f0a6a0c0c25380b109c91f462948563274a21d4444411f86d6047caea47b9aa9635740bb916d0cb91ece8dc81408f5f07047be47a58a5e163c2a947318392074481b45379e4e437c25d90d88a0b014402685370e7a15f227fc50509fe1a7a34ec161032a07922bcc1670ae2502c0a581510af25112333c0c50d9a13cc27886810dde4dba326c01717b918c60df81428037006c58a8d750b7a34b200dc01b0b8216ec57c462787860f1c539428f89760a3a2d8d53b29ae156220fca3d0d7e266220ec0910b5e061a194c07d00f619aa180c7290d96116432782c38c6222ec276418d802e1c243ab825f1911036615c82b72201034e7da8fa9056a3f1203bc35b2b5e4f9203ad3ef0e7e499a039c15b028501c613b80d30141010644c916718cd00fe00b9238807b005c918403bad6e48a4b02401b95a616fc68b4019807212ec23c932a802f0634194801b01b2005c1b68d7f0f32) (q (ReplayFast.packedGroup 6 0x4be472d8d7d139235a2217c0032e82372472b8e55085e369221ac7632c86190421a863e89c71b042714b8791fe40642c2c1a703563bea1b2c1a3034e3ba2128c0cd0b2a16643b18b23052e0a7c148858504ba49f45c382fb0d3e453c9a282510866505c01383652b49302e0d88f1a98130fcc5a683ed16b9300637182de8133009c04c949097f31b8c98c4bb185e60bbc5d84bed82fe1ee220fc41f00611a9635286a917d92fc6674960f1af92f9e14b82fe97b3125c90c4a7394e62f62511c1c7038a3f0a024c04914452f765ee81c3037e410a5eed081038e40725edc43d0006549c9984a7381de29ca5ecca7301e603ac7914bcd8c92194c6554ba187361c625ccc003054e36ac7438e97132a398a4facfa113ea40f25cacba11732193c5ca4bbba0c2071c89749f583a2434a2b4c9f50ad12e863298ba092bb1a34b364125824a25725dcc1cd20cd2e1e19487410db610dc3224b5f9f1607148114b1b85de2c6a4f7cf7b0e62415a2b4c56913de3e040e8901a964709745184b1d9fe2152c86f4435886a119200ec1bf00392b6e027824f01092ae6294882c953f42e484181bf20892a6654c908103a2407254cc1cf0396410a549c4910452139a547c68d04e609ac8b04a35951e28d214dc29b2cc1296e23c844281532a445298a57011202a452d49978096265a548cf230dd23ca2547ca8f038206fc7af4a8f9f9e072c7b149f593de27d40e481c71ed92a36374904895033ec43748fb694ff3d143748f3e94e729cc07480f11e7d29ce78d80ed2171038e0718a7f14e5295652a8f9c94ff03b40738ee294e73c8c0708f9c81c703a407880e31dcd155e1818557024a277252dd0370dd240f252cd0750dd241ba52bcf9d0dd23e8252ac731219d294e7f886e91fed294602580f50109293e85c86e92179287680086e91ff9284e50e8a131ebd2936241956e949720440e29042948f1e643c98a5a947f28fc527878f14b5291617982ef1771119e24884310452196c2334a3f8f1a1e5452a46898d121a642714a3b85de2ed251bcff11fa607147b44a2182ba288251acf611fb207147e6409b84ee026c16f4a318cd648140424a2f80a212140424a2d9f1e28ae0e290269453091c9214a278a52280a511c0431ef110de95e8465086e155a401c045100528860af81572071287e0ac81611fa928760e281c91fa1286e50a8fc71433071c7bf4a15838a072482e498f85e60bbc4c74a13838e3d9a508c6ef1eb12836377901494171a1c34a84e080ef464403b4a0794d6029c59348f5887e06a447a43b38ca60eca501c49d2c7d27f67ca9067039640ba4fbc199033a3bb221fd295087d27d68109069038a3e224f7c9ef039e070c0e68f6e93df15a40e081bf1ee9002e15b800a8adf4b6c2b749ed8a7e15624f4c36d265102a666380a88adf17cc39c87610eae05c412f89e90916253ca4d85ef26221dec99191e12a521c642b784370bc611924f4c5ef0e721d5c4f4919900fa526c0b887610eee4c443bd86850f1254a41ac8719290a14fc98f49e98e721d5c12f85ef0eee4c4434292bf09cd279e1bb840d07b5001623c800493c31e44589410f8626043c56189df866254324eec4470061043e189810e938f088422c89c693b71b8c3c449d98a524c5c95a49d782fe22648b3935322811d263048749062127561eb915a816b05fc05a49d382e2041432649cd84d6272e30386bb0d3d27262df85bb1599271e06286d923be32b441c8681248d271638b85509387009406a49c180a2122c0a2491b9236574a4dfc4d3020212340b5953b1102533404280290412526226cc4d9280d26f60b092568f8303ec02581750c9910be238842f09d6543c22e88650f8126ee08384950a4926e67c29065038a40724dbd44f229a4f224dad5a306f526ce868900f031e425a191c027064507be0f78238936300b4a4c49afa3361d4c2a949ad826e4aa40df81c51f2126ae86a84bf1e4526a67ce90b3056e42e24d3c17d16c526965c98b689347088446f49a18b9a4774345954a9067174c2cb8832933b11fc2c5499781f202124c1c4a50dba141a191c025064504b6185812c928b05ec59248c5928a260a458c6cd0d961b1c61e451d8a3e147404247ab8f56231240ec55f1039170e2e188b12289265614286110fc9264e58e8bd902f629d24c8c9910dde1bac8524991a1061ba48434983a1e20a047a3497985023d224bac45925d5250e0fa8b4892771a34342975e926b00e401b80331e59247e0be85290a2d232610b93a28b4b168c24e85a5156e05ec5af487786260f54a2547e58fca30443c98c0a8fcb17845fc89430fca2f3439b891f17761dfc2f1893b16462fc460486d108b2232443b8c0d2d72302a48fc943126a247c60449358fca2f345918735044217845fc89350bc62fc249ad5e312851f963f28c091646177449a8c008fcb1f9460549438bba30023f2d1431776250c2068bdb0ebe099c3cc8c0f25b6178c2f08be717e21f945fc49438e8a1e24342879918f2303a49dcc11123f2c8c3a085e323c22fc42f083e5093e2fe42948935179a04fc48f8bbb018a5c2c0bd8a7e926b17845fc85290bc62fc48f09143081a2eec8f68bda923f1cdc09f852924162f6c47bc17f061e44f2464c6e30a52127c39c95c72416450c1f28bdb179a05fc187813f0e6e16ac27b9640916b) (ReplayFast.packedGroup 6 0x574c2a585f10ec615fc12e829101b22a8412987851bfe0ce413e8dbf1c86387ca5c8e5e81b303643748250852337545ca825084bb150463f854d0ec618a46da862517ce095454787851be9094612e82511e3206ac854425d952229640cf90e484a735bc869903d039a2962128c191032a3d7206cc0d904a2428c0d58f1284a306440ca8f5681b3437c548819f14b102e600d95d30bd617cc2f185970be2094498880d9092e4e54ad6866300f6094c31b92bd08ca31e4014868d0d7e02e406b8a2d05be2c6c3d1829081b317cc2f889910bd61f1400d95d30bc617743b180d90aae38140ca85410afe31fc6ea42518036165c1288d350a9a150424b8c7f04ba19aa148c79b16e5097612c8763067231fc3c28663244a4d143468df484a3165c2f885eb1c0a26442f98557032a1f1400d95d30ec62c7406ccbdd0f0a0ce2054ca7f0dd6284200ec6eb20c1006e2f580d90b2e166400d8c792a22450caf7401b8b2a16642f180cd01b237e400d94fb24d60b444cb82f91be9006e2cb85f101b217cc6f780e30b3216542ee85e311ea097406687630ad21ebc3c28787003637fc13e8297053e0a4412880a928721a7ca938b5f003a1e5456a425d819a10dc12e81691c0123d658e847719fa26b400d850b0f2a2dd221bc477135a1ba45c340d98b2e03644d093110be603342f8857f0bc6165421b8169184a56b44c88e050aae06544c88dd5154206fc47a86ef20912f765ee8556943b1e6c3cc8baa941b28743758a0c963b29ac3ca8a6c81b316642f885f30bc6177406685971bf203649ff8a2d1bf6382c67e89ad0a16377a06cc0d91c162c7470ac79b0035382e6fd8a6514be16ec5364dd594c237545328a63133e299a5eecbdd0dd635ba00ec4b9097e00747834e098e464e12702ce151c1537067cc8b5f96be07040df8f76945b26e470c8e051c1228b24d6c9ad1b823fc26f7c29d2bf92c7658e86ef1bde437a6fdcdfb1c2d37e69b085711bf137ee6fd8dd49c2b1bbc70a4df9a77a37e247ac8f51321387617782c09c37182430393b10f8926b64d68cc69c331bbc4dc4e17a1be10ac88d4e158dd24472705d11b0dd644ca704c1c1037e1bbc7bd4e058dde37f24dcc9b91c07380c0e081bf1ee1380e7c981cb20592c7682395ff210903669578b1d0dde036258ec6ef163903664d680d91fe138063d78a350362069c0cd8f0a9bff0bfc90583de9bfb40dc7ce81cb20dd23d60df90608ddb28743768a0c88ef23d423b4cc7a146404c0c790de935b069c0ca8fe08f5f331c4d687af255137ee37792ae9bf351441ee4c0f9322155c607818f0dd640526e3c1cd1f85036647f8dc081a703640698dc7221d1f16a4787c50dd63a3a6fad66b07bd303e8418ffd031e42e2527d0131eae065c8514557a1c2293a29ec5570a7a152450587188aaf0334607427b834e06b40ca8fdc84f30e5413d82790aad37c681d81d11f3d37be85181bf20bd35be6b79099037e41726f6d0cf206e07348374de9894a4c026f3cf4f034640326e4cde71bd206b46e44de99e3606d485d4de7a21642d40d58f388957379c2558eef03523fe26f3d0b51e3606bc7f44de5897a3c02255c1a3034a3ce2050c4ab0141378e7de84eb224d0fee8a783fb260132b66568aa09b531b1c3658ade9b4336846d48f4b0322423a6f0c1a1036a3c2a6d0c193035a36826efcb750b7e2db26ecd01903463d725f0c3c9078a2f826e6c1ad03563d1a6dac54d0c0e0cec3144c0b981637340d581a71ddd0feea3a83fa8133026406b4da39b4637647f347cb9b6a1f2c0c88eee9bbb4af42278c249bb3068c78c4dd794da1e5c5354dd594c2142c52f4b1d963a374477a81911fc137460c781a31e252c768378f23032e2c721b2c3651ed537367a181a31ffd1376343869509b927763138a87077e2a9a20fc4a713ba107a6e5d0df225206a47ab4dc983523d0a6e3c2bb21f119063b195ea886b190421a92bd12b9049638a8713024937160cc90729b83066c8374dbb82265aaa024c0450091331e4d69028925b07b449649f7853e4a6247ac8ff1fca064477c437d82ea0df20b4c169198d10fe47a843f13ee5a147ec4db58f963f6a6d9c3af07922d9a6d8c1a503523bd26d1c18f03223bea6cfd29f1b4a5cdc6cf818f1b4536a60d581951e1d0ce619c814098ff1d8c3048741231e0ce619c89c884bb09744cb4bcd87e20fac5e68c7e9b4306a478b4d9d9e4e06748394d999e12068c7eb4d899e4606c486f4d7d8f3229b26b7c1c3038e40aa06cc0d901a535a650981c906c9349e77a81ab2025302e85d8c0b1fd1348e05880b32b190abe3438697055d346e852912b034244ca149c29305421a7a19dc16f237e0cec0a045a98b524282676ccad19d333a46768f4d035a3d72676c1a9035644b2674cf29219606d48724cc78ec605349b087452889193e533864f14d53316ac680b6997740140c7908a995b077c5ca4c89991232b40d281ad203132b689681a7201532aea5f94512c2d32268658ff703664392635c68b26d131a6342969c98cf31ac6338c691dda06d47fa4c6b98d606a40d281ad1df131aeb1381a703563bc2634c1b32c3e3c9a633cf1d2c3e3faa61ec6530c9e346a21ad2f708692e1e5c38aff9fee3ca40cb907495432bfc5504c11891211aa607d41709bd30360cb8f22939305bc984463fae82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x286247fc767270123a677f81b11f9d1f2677181b11ec51c46388871506711e0e1fb83ed1851155e61e85568a6f52d4a84439b8a6e0e6c4d5412b82ba04aa361d5710831193e17782f3176d09ee361864f04f63fd40c98fe484f709ec0d08fd88c9f1b0c32781a51b891b0e3618feb04f64022361c64f2192063c84741ad8d86064c0d68e408d873ac40ca8e308c4b372c6e686248c7f260c2c2447788ee23fc31f8f0b03623f6231fc19f03363bb2317c62f1b123fc2317cd270346069c7ab4209841250e2314cf6b1dd2065c7c845a983362f722c2c4a5284218bc26f456582f205ec6714557a9ca347a22dc11527a110d667486eb1b9110be101862a879b1e6c53543438f920f72194c1a3079904b6391812c853305a437787ca82d305a47f08dd120dd05a60b48dd103223bd20b4cc0d1fe1039694293e28037006c0b48115065203940b4854b0a9a116a072c01b02d20454194801b02d2045407285dd219903962ee81690a9a165c2f8801b0a96039430686090d0e181c34787070aca1ddc53187890f8a23a42f9834326960a6431f43438f8a181c3048c55106209f4217829999da23d2072c2990e82507c14c87850f061c2c0b4801b022a0d0ca0280e4868705a42a6801b022a05bc3b18135068618a40c38189013a49741ea86c28533006c0b4854105324aec0c4439b897a12e479042a39f720714827429982d251b400d4169873605a42f193fe82d317ac00d859702d20e6c066829914c21d041518329812217740c342a38ec6504a14cc59702d2033400d839b0122501c19485dd0e8219020b4c5eb02d2006c1cd809128e60a8c96d85f10be6165c2ab4169854617c42f1801b0736165c3608435012217740c3812103122754a9f80b30be217cc3b185990b2a0334978855728b20a6456d92e111ea1e146449417195a1ba40b445578aae38142c28a0c8547006c1cd85dd05464d2c2f885f30b2e58f42ab8a0d1c0a069c2d442a380360e6c04880bb0be217cc2ee801b0736165ca8582a30ef628744ae8a4b2c7a286a151d459054606242ab8e05141a47e42c2c1a711e914f636091a703110e6e00d839b0a7a17742f1818926160e4c8d4453d80360e6c2ee85e3031254fc4e442378472450c11b439b8b0a165c00d87630bba178c2f885eb23fa508426f9541087a123c001839b14c256b430d853c8737006c2ee85f10b0a17ac0c485970be6542c3b192db14a61e141cd4a53943a257452988f48a7b1d0404e864087370e6c29e4a63892e56b200ec01d2089295e6b1813f196516162c292d90035294e6b48ef294971bbc3758bba943725745258a808b0b17ac2f98597003616141c98c670b531dec47a458580361774a9f85eb0be6178c2cb85f12a1615fc8f089c90b524c44331858512ba32b450d45858cc637545ca85851bb243922c2c58514a606c454845a991ea28747798d6912ba295424b927d0b5127268f092fb25fa4c2c03d91430dc609d4a4849c78f0a2e824c8c6e90dde44324aec9f50dd229522d4c6ef1815168618f8030888b10144e34169a1aa42b422290b28173379c867401b8036178c2f985f10bd605a40b785a10f0a165c05c84971a6a29846ee84df12ba4ffc546876302de125c2a0871913920cec8dc92bb229e56b420991b5180102e696d854d0a824bc426f84dd27fe1d8c38c95d302de272419c91b9062a02e451587af0b5223d40d681950dd2424205cc0b92c8647141488dd6817330445ca80b9163916a63748b148b4305a42f585f10be6178c2ee801b0b2e16849ff8c248b431684ae98990817316a468d80b909d6378c52b81ad1f9526462b492db0b2a153426f80ff0f2a00fa2d0d5d30ad24784530857f1c0a264414885a094c3125c33582592b01193e0d9827b0336419a2d0ca6514c629846d4864f14ce16848f14437a3c2450c5fc416994fe1e142cb84370bd617c42f985e3003616642ca80cd02d24b6c9ff8a1d11ea28ac51686e9151a303c6444a7f8b2e178c21b93ff0bd617cc00d92db019a05a453f4c0f853a37fa21bc01b0be217ac2f185f3086d29d6b198a75078e2b0a21bc4df257a123c96d8597089e56b421b88f48f971f2c94d46ed8aae2644607818f0dd930962a684de97cf5d5cb2d48ff91fe11dc0ca81ab1dd504960259443011e04925eec1b103663c3a5e6c6c105592e1e360826d05552d7e34296c296473e9c27590f6945737f459181c114552c8e7c781bf1ef52c6e58d90271f1e074484a4b1b9636371c7bd4b1b839e072c82b4b159f4241d40e5903c93033eac83f81cb20811e564c08795130d2a3e3cc879b1a592a3607f8b2294ff15a450e4a598f0e1a7a518d04f1f72072c8454a1195aa142c57246379bbe17046ef85bd1721006e2f5859700361dec31b88f4935b0b4493548f58f361e6458a46378b2a16642f985dd00361dec2cb863711ea533412948f59c2a097231bc5f1052234d417c854104be32ac51846259e4606d486242f9a55e1bbc14bc9ad198d0a462ab8991032a381212ecda11b3a4322129c0ff007d09463778a8c81b3064c0c7900a81732e0c3ca8b80803702e42cb85950036150463f927d1bde17cc2f185dd2ba6152c2f887630afe03649888c7905221a1c35f833905fe1d143c293c304a632b43748bcd219d036605c85970b2a006c2a08c7f24fa37bc2f985e30bba) (ReplayFast.packedGroup 6 0x3f720c9ce2b0332064c0d28fda9c5742d47fc818f20fd389e988933a9c4b04542644de39bc62d9258dc9ab0dde2c6a503ca0716e5378e0be8b8e819b03346f14991932244ac3759106911711e444585189c3f34a43c68d2a9787133c5e14e1d8e9e2bfa70cc883103d368e2ea86bd2c5d2a461e587911521325e1378c96997740147a381a32189179e65d85e68337066c7c04aff9b462bfa3d5c3b90f550a0687a910f05023d4270bc1911eb5375e96d8dd69c2b15f411485509c1718f4b264ded9fde066c8354de1a442447a266c4cd086536860d581a71dbd21ae080886a944305b4b9046618cc22882691cf4b1bda423a611c4df094e348a4eac04513a9303e61385bf1845097612e8da11bc2303a644d06903363fb2510ca211912056c7e74cbb99763bdc0c88fe29977068c0c78f14833306648324cb1996232ea700ce0121ba11ec86a4e0188fe11e486b4dfd88fe37f2169c0ff05a6580a6ffc47508f644c26fec47b224137ee1748c029bf301140218f72979342fc844818f2005189e3138bc89beb37d47f5815f218d37d60b0815d200d32ee65d90c49be3536c726419983323fa2005cf95205e42c400590b4996332c40c981a51fc132c683781991fe1318e1e08c6281b332c406c4bc59eca063c7c3458988fe16225d8cbb11789247e1d7891e9bdb065c80448b380f622ca6f3c16b2611378eb04855898c70ebc1e48c629b7b065c80b45cd8b9a331a6c4c7170a4e1164399888723e236221bdc6a906f511b6608846c9843191c6de43958d7a1d8430486dd0e76308439d91a3072a25ec38c4ddf831e3daa6eec7931a19376629492e49baf02ecb7580bc9bab37546eb81ab032a3c326ebd08503223d0a6ead0652176067c78d4dd180262fa26e6c2e917f5372660584211b91372e5228c489b9311dc1c98ef29b8f5cacb8b446da46611b21bdc26306f537163cc95329b7b4bc45f849b588b226d260ac7931a5113ce368845910ea22f42798c152e3536666cc84928baf165c2e8914f089e175a052c0a50f3d36d61329629102e22648b391729b531e6c6974d99ad0259da68dc7931aed33a63cd8c1c876b0ed467444c78f3635da175c2eb2402131a674c7291a352eee1398bba97e32fc4b084c5d98ba1e4c62b49a384ce0fa470e403b87ce05f401d47ab84ca1eacb144351861e4d94922835090931e5c66b47c785764e92373c78d2e5100666cc80188d5f5bbc6b146518b7e268a235d1ab08d513b641e884284d3116436887330c0214a424f8ce9113e227443a88bd110e13cc2768849238e15842b186e70a1a1944ade86af141a1f1c13480c69b3b1b7c11786449b3348a46744d1b8a5205f468d8ce88fbb1b043ee4d89aa9a5c6a677c73704420fbc6774ced99da16aa6b7c42b271522de2948601116d35a6299934e9a4f57ec1b548fd91fa5722161c45905850e4618683909a370c3438f8ced8ebe5b92674c17d2c31331e1a1877a916b1c1c45a403b8a5200ea658ccb1032606647fb4cb19fce069483a40d9a12203648654cad81ce58024a5c3f7129532ae79584bb21dd327e187939893b311644ec4c898cc228847f941e993ee07a2596d45706323222505c003087a282a4c1c983165e0f9c5964c8992f60e9a63fd6fd0aa522d638a8713116930f661e8dec94cf299c7e2905b0396425a533ca671f2207347be495992b2547a630c1c9039e41ca13bc2770141315639f831086cf1d4438c411d823a0d9c0a94c3d987a070c0df9056987b42540e39026985307040df8f72984b0c0c9a7803094cb29946f8968a981f3c740cf9066885f1aec21749798202303c440427f84fe43cc4bc9108981f325c2654c0d8e1215421ddc53122725a62146cabf16220eec541428385060a324e6c6e513992fe66308aa316220edc55f4be18a62154a5eec101280d287e03e96f6851b19749bc8ba8850719741ff840716c509fe13f8f41050a43b213fc28304fe3cc20dec033051a06f2359c6b3143d2eee11782de976f1e446964ba1a076436c2af90e2972b0fac6434a4b86ea292a53aca752c662f825a6c26d00612c7608a96a095b74e7c98e4a81950207441b249e193c20f2a54ccc9f24a63392548c3cb19e6494c6584a8d9cba06446de4a819b3240ea20fc0b1083d0d961b28f9e8573403c84b81971ea10ad654082b505723e0a540cf89056e41ea53fc003097e12e46db47c382ea0de4a5f94bd12b21f0a533c1cf03a240a2532ca65038e07147e24a65a0b607247be40eb94ca42ec0758f2694cb03bc0748f4294c70fac1f48b3a94c30fb41fb8b2e94a70fa4b6b4a4b86e6021250fc6ab0fc9286e01394a085934b1c16442cb85a60b2c32242c7858e0b4c34f49ab953226aa50cca191f3640d40e5906c943328647c681c5204928660e081bf1ef10ca60c7832884a31fd43fb87d7249a548c0a1401d84a20072318c1110c61284e0d38a12800b03b4002411f8e2e047a3dbc75d0f6d02d61ff80b4941b1d74b3c407786b601da318c1590c6101fe0d1807e93eb1cccaf1492d82ae4e4a158c755056119860ae8a1e84131984104424d849a24b24eac15b2dfd08b6205822c91771b6445d42c38da20b0a4c4c1831311272685486eb210926ae7d68f71039a3e12408d69510223dc40e38f9291ff23fc0c4498387de0fa45a6422387ea088a4aec9f5142a)) (q (ReplayFast.packedGroup 6 0x2dd21adcbaf0f322ea20a8c1512cb2054a195ca2d01b90abe001857884830904ba4428f8d82175a142d13508d504be041812e808f174402340118e12004208fc709023d025604a84cc84f31b7c5dd42539bd20fea116c39904f1005e189801683e71c244d741a98e6e21b2097c06d0ef9042639985388197039c490405d88ea200a023c6b91331004629d822c800b100c4db4003800617cc023400380ba121c02385f1008e182430580030b1a3372001c3d103e60174001843d09ba004472f8e570972001430486070aae3474bb18d20802300441e881f300ba000c21e84dd008e001438986070c12182c142858d2d8e04240658a7f097237bc76b812f1d4d032e001843d29aa017426e857f000a1824065832b0bc6006c67f81a91a2a34844cf8d0c82130174001843d09ba001430386090bba48ac129832b0e1a042453f8556850b0f44001843d29aa07cc02e84dd000a181c30487c5079606a476b879717e106a600280030c0e182425c81a91a3a348443f976310aa20ac768425380ba000c21e84dd0bba48ac3868a7f1c3d07ce02e83d11dba3b5400286070c122fc43748d7e835312e428c419d821a07148e1412f8ee22fc2023c04700bb17bc2e9805d0bd604bc025804d000a28fc2ee92a717ce1e52097d1c9000a2ee4028804d0c0e18244fc8a2514665d8c097405d8bda0172084ca0b000a000c76b8dbf0976032e3c68bb680bb17ac2e985ef00ba0674065405d8212282c02e80050006032c12982af106206a41e88b0906b63b5c6df8e71050a12ec53b41a984a620c42ce8005051e34d400181f306b606a46db8dbf1b4e092432c435b94160014001843d0c0e1824b97841b1d6a155c68e42afa9960aba129c0050c0e182433194cb04a50a366d9828c8213032c084819d9a8e0014383868f06b61e243b9410980ba032ca41819d000a05b412d91e9021257ba1e8c607000a34ca146ca6d076229720cec6970e2a0e9400286070d0e182433194cb0f8a0aa4a848be7033a2c241468eb4833b001430486070cc62c945cb83d1083504268a1877280bb001402e80cb0212096c9f74109867e042202ec0cb000a0cfca5f94ae800b067402e80048837000c73386111d69094e0f9842b173109063c68c14800b165c00241f3855e000c303866882131a5c343948922e1001600287070c0e18243ab92492645001645a825329961ec4304860d000a106c8cd832506da51dc0848d470b390426a6480e312da1d3400180390212490c3bc94c11b7104264b6810903e610a472282411c8d07ce001843d0d2a1a1c27086072e5e399c3ed81f315991de64b681090e9a000c01c87ad2486493476995531b71001634387b10ef2094ca6588b5055e000c21e869509c2042434b87150c0e0e9453a972f1d4e36bc7338917159a29dc0f98004916b094c02388b5022a1744a4049179c9a058475548b584a617f4383875729de52bc1b686870f621de408485d12a7a351c45a47db9cce1f6c73b459d922e16724b6c00308f211ec76947b18f620cfc12948b597ce35f4534481d8f261e3458847b18bfa1c1c3ab947f290a0424347881d296a1ec41ed481d8d1e0f743d8d3bf06561e4c388c0dd14d11c36001843d022a152c26e94808cd339147268da5132a397a147c28f1cb1167672c815b1c0d0426084819d8bd61c32084c6691b6a1d3438386090c1a1d5c129816d299606748cf81152a36106c38685c506da0abc2f68d4728ee061c04395f102110a3e6dc81a91d550426a6480e32996000c01c86070c12042499189c108de0a3c72a8e591c92381c8558802851f1c442ce8917000600e43d892430f7a0a3c76947119d0e06a46d5419d8e0e094c0b6875704be19a40ce86970e2a1a1c1d2833f18f20f8ca42896d272e53bc182428f9b720a3c73746698b2e094c6da8669290622d42e894cc8cd31c1c3ab8253033a1a5c38a83a5008e0cfca7794ae84a7000c21e9742833b36d43a687070d0e0674129870d0bd61d5c2e880cb18f25334a9e94cb24821c4407f96a9295e2704237836d1a8e2f9c6d986691c5e044470747118d2e1a1c15494ef017919a66d98eab1c1e2074751459d848e090c7304253833a062496b8711296a13240108003087a38942ee80911b6a1a5445a859d0be2094c662807b1c3619a41ee836d082a0a0c7288df7034e3af2334c6970d0e0aa4a768415050619a474d48b58e0e181c30487572e7217f20cecdb5116a06746cf868718f249020ced4db1be236940ce8e20916b4b5c386c70d0b2e22d26dac5f3259253bc8cc43b9877236d26d0c11b099132d64c18bc8835b06b472e8e230342393a61cc189280a46f21e8c3b907a22d9a5dcc06f00da5c8a3c1c78318720fa46614b1d996a0f9c67b48e991d24d7c32e492d946a0ca449692ce94b311fc6ff469b8d261a6c3468b1c91d31974b718b628f930c0c2a947319eb636f48534711800610f4aed95f909b916d63858710873b1d9c1ce8a5886cb027c2da8186817302e451b873114aa068c77341b5836a3bcc0e481d111d229920dac3651b421f220d2c1a5036a2ee48174e2b82fa2d92713c7af1b8212e45154e17a5b6389a50acfc7142a434a702c43f0b5e319a5e2cbc51f2916a680f81c51f0d06d60e381c3203d069685f904b037e42220cfce1721c502a605481b51c0906662d48ef1033e) (ReplayFast.packedGroup 6 0x1e1c65a429987ba0c8c459853882a3000c3b18331062e10fca8c878701b504b606c84912641036606c84870795036ea9e8150817302e42a28a1d1afd02e6001803b0316178c95e85430a9e17143b1843d0e724ea4951945725764adc323831f064256942f188b301b6516c2dc8adb025a0a6406e83b5083a204437780b8825b178c0968b4f16a219742bc800c825b1d641e78b6b16da2d045988b6f0a5204b21e7c6b109ba15e40068b8d16922e241e78e088af3219c434889911f25c5c5a392cb168913762f18b7916f62df45a18733116d0fee54c8d7686b70fec5d342d385a62ea20c5c18b05470d6c3c984dc831700ec2c582a325ae077c2dc85c50a861594711877308ce15e43c983f91ae233c46af83af031515e62b281df19f25b541f5906720d2251c1ee42a38b1600ec3b385430546119c3b942a38a86171406e85b90f26000c0ef8d791ace05ec15188a30fe614ec65b94570ee5119e00185df0e7a49e42bc84670af9162e2a285c50f321e346b98d2b19e6127435883eb123115163cc80dc8a73556421f44e1952e47b456143d18e0604221cec39d1ae90ef66c292b4876b000c3b189c6873f10fca9e8bc4873b05ec6a692dd18b50b261e4961282d32eb46978d7702d230720a8c1510ad105a60ef817b271500ee01d85c505920f2c1ce8d71162234a43c88d97093a2e9c0bd85b90bc6178406e85a71a92357c678889f114614a439483b523ca31cc0b48d81268e305c35a8c7104ca0f94506971282d32e9c2ff871d0d5a5c3c416816918ad0e7601d8d7f059300ec47a803b0b8a1e6416482f58f3635d2164ca1d0f3605ec3cc85c503be1dcc696849d0b72178c2f085a71a9a227c285887526ce41bc0718c5b2d220622151c17b293a51ec2d3849d1a0a177c68940e38eba358c6968d4d1b1e5274353849d0e66038a14dd6a70b49038e4da889e816b05ec4d2403b807617142dc80b515ee2b445888a690e222afc0bf936307621bdc2c940b5816a038c96085c50b721e346b88ba71abe03741fc8cf1075e4e42071c0b5000649cc384870f0a4e4b043a685c501c61d5c2f185790cc2047c6b88ba702f603740ef879d0312242c83590711122498208fc11f171a354c69e80dd0792077c0c48cdf02f25a3c80d8c49027e05a68a1865c823f16e49b985a3113a228c8f2811f02f603740c483c902d219741b683dd087e407c833953d038a2f120b4c3c902f6201465e8cd50b2604fc1f886f2823f1e9c47d889f117a191c5c48b7f0792471c49e8b9f0cb62e5a05ac545034a4f3405a873d0a8a06942e2927902da067408f88a102d249043c68d71174e33c40bd83af1c6105a66b98ba91b2e33cc0bd83bd248238c205ac0030b8a15140d280e32ba602d41b6873f28ae318c1ee875709ba06240b4819c816b171432e878d1ae22e9c6af80dd016a33c2071cd731752365c6958d6102f6127406e86b10a52371c6798c7512320db4141403b81c6151401d81a58ec61ce40ce93a8807711ac07185450b8a00ec93c873d0bbe06742a2873d02da047c0c481a505361e2c1e88b67172205f471d429b83122e145bb8b690a162e4c71d41a58f261e646988d791aa205ec2858e3a833b000c0b6933306cd047e001876725764c2201dc0e30a8a574c08f8793000617140c4803b06da1cfc63183dd0eae0d6c0d2835306ce05a67088e4f037e38c201dc5c50f3234c46bc8d6719f200ec65b411f8b8a038c001854528ae574c3c9953906b6047c08a841d0f32359c65b81df027e3bfc81b84bb2065047e3c995d30f32077c6bc8d67196e05ec09f901a81c7000c0b492730a6a1c2438792c10b8a1d5c2bc8d7d059210741b290cd01c654fc0c4825f0e121c5c23585e324160a4c08f829f146e0a6c52a842320ae06747e1429b800654fc99b846b03124d2c1ce829b135210a415142c9800649cc6be870f0af211ac2f1829f1456138454f944314e610ac17a8e01206e16dc7f8429f8f322842149d20b065d05a600192730a6a1c2438792c10b8a16e43c987570af214e4330825f0e121c3c3a682930bc60e7c303859d0bae05a421f85e70dde11fc1ee83df0b161f2c192888f053e1f3c496926b000603e4164460786da450c9de83dd18c6077c21f8cb120ce54f48f486ef1c050e7e001825f0e121c5c0c494052a7e10741b290cd2416047c303839f073a0a6c25586ef146e32ec0d78db11e450a6e12f939f0536462a303c39301721bbc40882ff07a62b6a08fc40d124e047a2ebd53d065615a415091e88b3b0a6490584fd85fe586c56d42938e1e149c2f495390f3235e46b381df02f658149c588a3183e1fcc14981892a7e10741b290cd09fa32dc29dc3f122a513f600181df0e1e0db463d83c121820e4c08f80b90dde204431c89f68527000c80d906f20d64c3437784bb0a06140427e89b905263c2a29cd2730e121d5c323852706b6178c3cc8b9116ea2e0c1fd84930d4e1b2c8ed889f0146229c0b486f10312482cb0e44e1945626b461e44879c3a179a150c00305410366376848701b237bc57f44dd974e13363c68ba8890f1ba43768cb11bde05a21ffcb6507fe2d62169cb770a162e12150d5fd05420b4a195d53d02a228b214cc0dd053254f40a8832a87f72e0c2858b7487a31e2c1fd83d088d720749c48b188837318c5e443fb8a162e0a1e8cb710f16))) (q (q (ReplayFast.packedGroup 6 0x1ddc35f92db297e02f2148c6df0ba61dec0a683d50eee1a343b085970be60a4423b85410b6a0e9c169c31f06f10a462e986df0ef605341ea92db0b32165c2c693cb0726467c31782910bb617740c182d3245a3722169c1b5099e0b4a148c5990ba61dec0a683d5233e0e4c2c693cb25b64bbc2ca859723fa11442b587c2829b1b7c2e987770d7e4b6c97785950b2e16340a685310bba5a64aca85f30be21144148839b098e133cb3944c7899e1e6cb3d42918522133c37d4291899e34aa0a6c6df0b1a174c3bb86bf0ef64b6c97787610b2a16642cb8189098e22041808def017602f49ec8029004e009403d8a1f08a2083c0a682910c1232f468a8b711a3a077c0be8dc120c6184458a46099c4e2c945c68b630b6e1822263c6df0b1a174c3bb86bf0ef60ea496d85970dda1bd437b84c70df632f46868b710b6e34ac132852907d6485c2f193728df7006c6d444c7898e345237bc189014e1bdc2638b8d19be077c0bc85f31e15131e00d84c68def16f478b85a70f3616da37ac1890dea1bdc2de86fb0b6e2c940ef85f320e51bee00d8ce88def2fa400d8bee8deb300c00d8c068ddb165c26740b58b4e1e3c05a42138426009c05d46df8ba61ddc35f86850ef64b6c97785970b1a1b7c2ee801b15ee2bb41e58ad115062c04394871d0bfe14a43ae83a90dda2afc1ea93bf154629c455746ed8a52595c1328aaf0e8a1e2453483e514051b7e2cb86688d6b31743c686b48d931c3c2a946b58f32316234fc27116991a6e5c98ac5016a339234bc78d1ac11a562f586588d1f17fc39281a88d0f1c149be43ff87fe100c6758b6485830314412887526ce1bbc1604671948a37ec6e54669899e5bc458b4661802628ec6e846598ba6162a320d1ed0dfe5c3a31ccbe90f362faa306cf11038e3bf2305c5d50b9246a49e1877523fa178c49f835c8c0f077c30346099ade0ee2303c3eb18bd175e5d6879b175116de0bd89a68b4f05ec71545a596e61e3c5b845a3980a5a6c637459d8f362bb22c9c8f51afe2c422c5c5ed001515f639982c28af305fc8bc457382f605f45b34003800621aa2a2c0032411150e001869a8a7b000c6f3453980061eca27fc00316590d9e001836683d3000c0f444ef8006315226ec00312f10c460018310858f000c16344cb8006550a256c0032c0512ae001853c8923000c320433b80060cea19cc003067101de00180768137000c04d44878006246a225c0032c1110fe00184fe8837000c46d43cf800624da1dac003101505060018140873f000c6ae439d8006457204ec00301390d76001921486b7000c9d64355800612b21a5c0032b9d0cde00195be8667000c95d433180064c22195c00328250c8e0018332863f000c1ae4317800655d218ac0030ae50c2600194448603000ca2142cb800646c2150c00328a10a66001945683df000ca0b41938006132a0c5c003228d054600191be825b000c338411d800647ca071c00311550376001869e81b7000c38c40d982f651ea005c5d1001502e63cc8af68127450c39c93bf277a103418c86db23cd00ee22c9644801b1b243678d8a8017024c2f0803b0126002c00680d90b8a10f42dc85e3017223d4a9b40d9801a00ec2e28093001610f42dc85e301b202e656a8afb15e22b0c536963515ca527444f88690171036600180930ec600ec39c92b7001a002c18485c50b721e6455f8af726c629a2006c00d001623d4388400d800600ec2a185c501261d8c005843d0b721ce49d485e32546515c14992b70c8e4af4184831f2b4a1c444588d7d01b2031406d800d15910366556840501b1036e062800d1596232c567400d89360034285886710de13ba06ccaad26f62b7a05cc00d1621024e235800b83161784001803b0a86153c2e2818b0bc6002c04992d7017251441ee8c6319620d6c2b29686817300ec0c5800b01264b5c2f185c50172038c96b92bd0a8616e406c87410db647848c7864507ca104c1658309023a0b6451680dc81b34b5c2a780d901b604b208fcd8f08b2358a06cc00325ae150c3b185b907ca1e14209871906120364150832b01bb33c46b8891f1abd03662a7843f01b20f7205cc0030a9e17143b185b90e724ea495b849128b60c2414c8a4b066210fc658953d01fe0d6c195856919e235c46af83e5123d024e001803b0a86062ca2e800b0076062c2e2809301720374071ca1d174d03769e185e30b7203743cd839c8173000c04993c30bc64af42a787630e724adc2ce8309063e2d6c5c58b83167a56946778ba28127178c2a1854f0b8a16e40bb83b523c202e404980dd05ea1e6c07140b9800654fc39c93a92546571c95d88ff2b622b6cad4935725aa12aa049cb9117462e9c1ad8b8b17062eac24f83008017000c0c5803b0a86153c05c92d7012651441ee8cb12682000ca2883dd18c60e7c073843f2a7a37d43b187450e32450c1a382af06ba0dbc1aa8569083647a4211800a8127024c9a040d98006150c2a7843f01b20f7c19b84910cc61aec135927d0555024e001803b031602e496b85e3257a153c2e287630b721ce49d492b70922516c184829906620c54525843f196203fc0c986ef0126569404a83c90cba047c36d91e10c8a1bd437d83e5042e0b5c1a5869f106a1a849d3409380060cc421f953d04be12443b1932303de112c30d831702a2024ca8c8db31802) (ReplayFast.packedGroup 6 0x16f44e843d780d201bc26b43558d8601a4010801f00de48142ee85e10bc6061c38e83d706aa006c2bc85d306a915e62fe84d7a5b614921aad2050bba17842f186c3003e0bf401081870e3a1684025804d06aa17b43d785bf0e510f5e4fc83d713d50d5600f8021030e012c02692051456007c17e8021030e1c7402584d70af205ec0ef83551f021e6427589ea8e5b014402690a7213e157c814472b88b243fa2e0c2fd0b8216fc4b3913912e5194617e895f12ee25bc4b5895b0ca225ca394c35514011c7e8ff946a86ab0d544f8466f8f261e345214345881e0d122d0c9f3141211644f2458f80d601a4036806f13161e2c4c3457993f21e6450044d7941e1e6450b435d8e8a103426b4345868a24ec1ae45058b7615e226bc31925590f5e22c8a3286ab116451c42fd8d860bf4337895085fb01b417e806b06fe48141aa85a1129a01bc4a0916f264616449ba42fd86aa135c2d0894d0042007c3378951081a1044488818527720bf21aac4d70042007c8c189110752135c38e871f12921cac3a383d7123a0f6c1aa8411065e099c39443558b42253435f891d12220ea426b805112a2105c135913712721cb43678847125e0d5449484591256163c28243d789ae16844a683d708160bf23a3c06b00da0dda17ec91300d2012c026806d065e0bf417489b88e571c7c4a4891109ae16844a683d5128e16844a683d5123a0f64489826507521ca626b83e50b42253496d85dd0bc2248c4978a2712551c7e3cd894089af135c010801f0d860614025804d0ad2244226bc4d7122119be3c9894089af012c02686c30ad2250495385a1129a19bc1eb85af09ad19be034806b03ce012c026806d12260c1c17988108b431684337471d80a2012c0268a188b4301ac03480510042007c025804d240a24e42f0892b1222079c2f185dd1252061c22c8a18824304842d08184879f0f6c3958a8315ee2afc4ef8b010eba0c3c94683cf0bfe1c7442088e315d91c661748a828e2b3734622461185de0cba2bbc5770c21198e36b93c88c2318446318ac28c230ec41e18c63153517963a08d9d0462104a2e1cc11284a1d5a2a0c2670a81145e0bf8529061e0ff4308876b0a2d155e2ab8c770f320f2a2abcaa518f10ffe2f7869487f70fe41f58cc2865b295451189ee850f2cac9778b9d05e61aa45a58a6f07821c943cd81f5175a4b6c5bb80a7050e206441988a52d8902d696d92ef0ec24dfc233832d090e174c0a685e1134217943a587470b862a4405a879307f502d605a84150cc6155c3cd83ff1639155e84c90970b7a155a2e1c5d310ee0de2233d2db08cd0cb697785d3065a5c1c43b839d029a4cf421e85e10e2a19745418b0115460c2c1df85c28e2b1c543c78b05156a2a24af48aa8865b4b6c2f08467065a2782233c5d3029a4cf4297876108cd0cb69bf81270bc2177c4d087150f1e2b145378afd15ce2b5c2e986cb065a1c5c544432d85aa135c55483a9061a1c7c1c5832c8e2f099424e817f07d60eb450186ff0f711c562678b16838342dc7d681c121010fa659d83e916c50f9e1f883e716c5130626087768bcb14bc70a459b875e077c0bc934d107e14ea2b6c319073d0c26184856d26c10da62f2801a8213116408441f98b3607e42ac83692b151c4e08d93488e230654aa7470f88e655aa386c10d034e5bd2280c50125791c1e5658ab702fe297a382c15927e11bee0d894092b0513d627a92bc8def16bc08a90cc8deb097c4a746ed805a385a343c7370d0d1b7e65590f08d8701ac03481e68017002c2fe416382c62582341c5970bf919be3c689508c73413c6f290508c5f407c614902e8c231cdc55c430986124702304d36f093e226c41045b582fe127c9d945918b22006a2c6c1512629059e0b384ca8b1717bc2f5858a82a70c240a943cf8a5e0f3a072c3e901ca294a2a0c7330a8114b6133840122ea20fc979438ba2ce05fc1f5838b13ad0eae1d5875f04ca0bcc212448185e612043c985e117dd12061798b1f09022f2c1778bb50f262fbc37182c50b1a2f942da8bd5081e14b22dac5290e6e04fc1f888f68b1b0bcc3c985dd17dd14b63c487390c71120617982ef176a1e4c8a18bee87471b0c1d143b3853214fc41942c5858a377468942c587660b1465c92a30b690ece686852d1a220ecc2c6879b1a1d0ece1628cb90a5a34442ee8d070eba2dacb41840d277e450c2f18be31a1a47843628c3319f64f143548d0b04c6127c3d486010d050b162ee8d0716d6273c1d983472286178c6198cfb09020b121d9c3b30b6b5bb468743b38a5a34442ee8d0707663194564969b17c609945b583af13a215bc2f18cfb2d121a54293814d034a154a1d9cb6b07d614b468885dd1a0e05fc9d088450f4e0ecc68785e319f6127ca3d85ab0b72149ca86814d2752154c12f926687672dac1f5852d1a2252d49778be31a120ecc686458d9a1a006c4e8856f0cb2343400d87390eae097c2b78c3305de1ddc3bd86850d7e499c3c482ff08260e4c9578ac88a5b1e646864481875631941d683b117c65a6c68842c5893e1b6406293c104ce10040bf890f11de210c422921701de209443a87f10a5a0b14b22936703b6090c23981590901150622c86010ebe14a424f88e12a4a233c43887c70cdd131e3dd88c685231e4c5d6414d8ba61dec0a683d50b2e131c2f88290898f)) (q (ReplayFast.packedGroup 6 0x12401380cf2ea23002024c4b70536012c04a86e322861ce42f083cf2752097c2cb83ff0bba178c32d865f04f20d74135820b0c3629d40c4931f138a154430e868d01be170c3a6826102c61d8c0a98789009a02ec0f8827f05b2012421985f50f4618e436f8a5902b628a2219c25d02422b0c2dd87ae84171ce437187630136082c06e827309ae01340ce426b8206569c2fe420b886612d421c855081371b8c3b180272ea2026a04ad1430dc60ffc2f185dd0e721d8c13589cb0d76188c2cb93a904f24d1c105835d012a523213cc8b3290a14940b885fc82c7337c3cc8ce280970ffc02592bf00960a6c2f987390eae097c8a184b702c6499c1ec416380960a6c2f981710e721d5c12f802301ee058c99182790bba062417e9143290a1d8c24982a718d6563c191c04d0645124e025829b0dc617cc0b887390eae097c01180f702c64c8c13c80df0bba062417e85f522861d8c2f08153079e1e243a68a75041e18e46fc827f02b61b8c25b849315261e8c36f89351bfa28a2249c6e30ec612dc16b91b517b629643d186df126a28a213fc27f13264232025d143053617841e785e30bba12dc39c876302a6165c9d485fd04be12544dd83d924ce4cd41a0804b01f604040c482a704ba29d40908abb155604fc31743d993da154a1e7c4b70ade1474988877b0b2e4ea42fe825f092a499c63f429b8536174c2ee8cc70ef60f642f6855b22861a7c24993110ca6124c8a186c30d7a1e6c1e746bd8b7a1af2361cc7d0b7a2aaa329c6c30e3a04fc329471d8f362d8a361c18920521e6c55f85b719bd1af63cd8cde8ca71e6c64044938bda450c64185dd16ca338424987eb0d79124e2ee8ce10a5247fc2498ac08537177436186530bda14a48a184b70e3a32145b38ac30b7a15cc14d872991461fcc1c2471d8f2e1b0e2f185ed0ab6450c3718c8319ea338466587370b7614a495a889d106e221c5b2813f0ac6114c6ad874123c219141f293708d7b2b042d383848ca71e5c67145ed8d7a178466c85dd0ba652d49778cd719a233543298bd7199e2d8425b8abb031216f40bd80a7215217b478b46bd8bc2212234fd5d326c224c42a9469582f65c72337c6590f3630aa32ccc2d0cb230c43c98c2a8cb330ac32c8c2b0b22177439c85d30bc215bca5a950d098217f417f8bb327ce56e459782f3269626e232cc799185d0a5614a81928ca30e0c1118b3e8c9b26cc7ef8c888c4b053498d45ed943e02f22f3c8250fdd173e0ac9255028d172e0908a6f0f2629a22e0c26f2c3646148b1946f01fe096c025845b0b2a32a22d6c73d03070f3493c401fa272060c2e5801e879b14bc0ce87a4824329a46be8a6902421ce41e6412198f21af435b950d0ba6053435f86850bc61e243cd8a6b275215bc12f85fd092a5b6c63f833f13cd007e00f812087ff007c1ff41f9803e07e2005c01f0015162e00f858a8b1f007c34f4579803e196228ec01f0d2900f600f803c89ff007c4e944d7803e1f22259c01f18450a3e00f828e894f007c27f441f803e30921ebc01f083d0d7600f8a4a845b007c1164355803e14721a2c01f0fb9063600f818c865b007c4924329803e19320a2c01f0289005e00f8016808f007c023431b803e2632183c01f06350c1600f89888023007c0084303803e261201fc01f007d0bf600f9506836b007c4bf4185803e25ea042c01f12e101be00f85ac80db007c4b4406b803e2592034c01f11cd014600f84b2809f007c253404d803e0c0a025c01f236d00c600f80308047007c0424021992e50ca00fc01f030a008c17e806b00d20144027804b00da01bc026897d121a25bc4c592050bba178c4bb897312d609a422c8963068a0d74328895b12be261c110935d22060c144c78b22803f008c010801f12fa17641948187016906160c281b500d201bc2ef84d6830b17d40c281b500d201bc2ed85cf0a4906162f681b500d6008400f8187060e061409a4307860e007c17e8021030e17b423b94cd0a3617a2183c1b500d201bc2f184d6836b008c17e8307121a261c0da832912de189490285e30bba25dc4b5865112e609a41ae89628653008c2f0858e836b008c4c3830700d601a4036806f065217840da43298046261c00f82fd00420ca40c385c112e617c42f6896f0c4a1cb41a2817d12c50ca62ee8624860f008c4be41b58f16262a0c2c02312fa0bf4034801f00da0b548bf830712aa0bcc6ea404d80461e4c4be402386aa013495385b30b5e0534011806f1c2d01360c28355065a1b0c17e806b00d2008400f804b009a1c740a6936d26ba04d48bf8328830b0d5436182fd00d601a4010801f030a05342bc85fd07ae146c05b81b5026a168619f825c8af3174c1aa41b585fa008400f8477036a06121aac3550c490ca651a85e70652157c967432d86aa0cb42d08729065b15e402586c3009a0cb42e987ae865b15e436180690042007c025804d00de061495385af0bb2176c53283930cde2804196915b0a4919be95385d913f20d543c58a048af315e4337872986aa291a337c2fd13f2290c2ec85bf141d189652385a18cde29220dac2fd0096013423b8c67072606d22bcc5b90af20cb41aa80b5140a1e4c4fc432d8d860bf40348021003e012c0268185254e17642ed89e313f24b6c05b89d10a160cb41c986248af301a403784d705fa176c2ef851b13e6) (q (ReplayFast.packedGroup 6 0x21440858e4b02b238b442a87bd02ba3ab4085857f0af10576074857f087a16e40d5952b0aa2021c8c941598fae018470680450c0a180c31881110abe1e7c750808d0116374cab68dac82170494085414990b20184706804500a612244cd823f00ce03cc01f8e84824b11e423e8ea509fe3aca085c8590faa214442d803900c2383402286050c0618040858df3021a56243cf81251c5a195c6d680891ba6566407b84e908ba217c75041259be601846cd8177032e02346d681251ba5042e428803900c238340228d9b0c0a180c0a4810b022a1e7c21c8e2c829300e40b58857100e10f430185ff026a0564754854b1d5a0524716815d1b5a12fc2fd82e31d4a137c2cb814d01be2a3c445415d864a18142ff80fd2b26555c13e81fd1cca081c100899b07ad052642880611c1a01146cd86050c0604440a441598bde3ab4429888f10fa018470680530bea160c9308ea50abe12e43a78ea1103e3acc742848b00d105062158e848237022c6d6411380a6160a031c1a3031e069c6d68e2d09aa3ab2030cd9b055d015e23d844280a7366c0298e4b02ba05840ac8df31d52383402b835706c6050202bc0531c960564706815d1be6044c0b08ea900c6180c30085ff1b7615ec2ad854d1d42541474e405380c6018430185ff0236014c3898e0d02ae37cc1e6880910b2089a029ce2d00a6015c6f9414988721e7a02bc1571c1a057c754811b1b360c22029c11b00c6366c301860106be21740298e0d1b7652dc2ad833508be0c54750405380ae014c03180610c0a180c2ff815b02223aa41be81490ffe20243cf8859011a022c6e98dad2a7a12dc220815486fb0d7c461811b00c601846cd86010bfe4c54ab083171d660df432a825b2dd10d7e03180610c0617fc4008853029252dc706822782b6110c75481558a9a3a720a4c6050bfe052208dc0610c0a18042ff834702363aa40af815b1be638341af8e75044e203440094b702930c941a0814882370d1c02b805300c2366c30286030c02046c70681571be6055473a8227101a20041e68e2d02221e8421cc08d0116374c1808dac879b18142ff970511a60f320aac11b1c1a055c6f981551b360d8429c43cd864a05260fd8e6482370d1c02b805300c2181430186010292374c21c810b023638b404687a1101a0f3221cc34700c6018430286030c025184a06855b1d42117c4318813079b089c21c414980c60184301860101ee0524a30940d0ab63a8422f886310260f3421cc35f1ce90526031806102aa18143018601005a00940a489c301ae0acc274835f06c639d4112881510ca117475084890dea25621e6c6050c02089411382b3068e035401291c083675ab40d381b3217d08d61898235031654fa04ec7632c360274248434f8986476496542c388ce11ac0d2c467087212dc25085910f32069439c87570ec617741ff83cd15f62bc429485cb012a024c8a184e0834b128439c85910f321d8c23384390936124c25b836d156606941a78b0b0e6a0ffc3ab8647079a0b0c578434f8e721d5c32d83ff07b1069639c87570c8e126c0d2852f0a6214cc5788afb2b86172c39b88cb027e0fc458586db0c8a085c1a78839106a21d48ff93672e220cbc149804887a3111409f845907a1128647a8467aa1a0ffc212c3a908ce10e424d86cb0f36133c58b85dd0eee4c4457c86850d7e2c0c3ae8a850bfe0bcc2508ac107aa155c9df84251562098c94782930e822a82250c2652c4a210c5e3812088cf31e42e984670be2119c25b96db09821dec35b86bf0872126c36584930d4e12843c982f3160a170c32384950de2235c452861515520cfc63f45c3a4f21d5c57987270e762c3432482c289831dec35b86bf0d0a12dc39c95c70b221d5c12f945313cd119e233856f0b2217f2233c6bf08ce0bcc250c7931511119e35f84930d6e1a0c2f9868b0f26128423385e8894312dc9ec85d915e60594afa87a3208a4464114855f222910e625b879915ca1e6c571879315ce1ce425084c10eee1dec35f8a7905e61d84157856f0bba10e42c8934b2db64fcc9ba85cb0652167607d89b889431e6c571879915ca1e4c573856f0b2215e2249c7990a161424572879b15c610e43c98ae6887315bc2c884338af217f21e7c1b12b110ece576839d873a0ecc5798abb0b3a2bbc57685dd15d24b6c16285e315b215bc00d86cb0af21ddc35f85cb0e2e29ea1d9c79315d90e763cc8af0872b1cf43b08182864317e42bc4211a87e084214dc79919f109fe63a879918f509e625084a30f3d058e0b1815284d74b6c95f8877029a1d84130853d02d604d438486ec84c34afc0a6931118fd05a643b93bd041605a426785d682d321dc10593bd272e5c1c5e1816884170a64988883325b614fa0b4c87702d24bbc13584ce82d321dc1ce9397277a082cb83931104c24ef443b970725b61e6c0b4826ba5b60eca130cc59183235846b985291b324b6c695420bae0e0cbc1058a8915522bf4589826126222c12130c6cd0eba1aa413183a90bfe1e6c94484250c92213c58b849d161a2b9c1ca8ad684174c443c986d707ea2bb45418aa3160223f49e44163a6c2351ca1140db8a6a0c8406d40cfa5b6178c2b785e10b2215e40499375012b5d3413c404b82f64ac2024c4b70536012c04a914307fe178c2ee85972752097c32d865f04f20d74135820b0d1a) (ReplayFast.packedGroup 6 0x38b42a780ad1d59015e2bf80091c9600040318ea508fe018470680450c0a180c02b80cb1c5a02946e980e702262234449879f10c2030c04485131b5a12dcaab40a59d4a0024725800100ae032c7168053018e37cc6cd83011b5a5664274857f00c60184706804501da11fc30286030b06498c6f580a51119032e0638df308fe17bca7f8eac818f001c74e80c70a9e3ab2063c57f00c6001c74e80611c1a014c0568e2d0396374c065888d018e1622065c0611c1a01146cd86050c061e7c180811a815b05ac23f80532e0a0c94056858280c7001c74e80611c1a366c01a8037006637cc7328dad0a9e03f41808dd3039638b4b8281152aae0244466831b03fe107a02bc0010012392c75280071d3a0184706855b0abe015c7508dd3090a14040e581d11c5a3a642f78ead00c600d40778df280c7014c0318df30df6195c6d64063800e3a740298d9b02d65c1408a80e3064a02b4526899d1d661d3430d95ca800300247258ea5000e3a740318df30a9e00247258ea500c637cc0b5847f000e3a740308e0d00a6366c2ff8ead019600040888e2d2e0a151c19280ad0b0626742ad855f027a1d34750848508624af491b85cb0f7e176c3a48b5516a62d7422785bd0b4902b623f80071d3a0184706804500a62234447889310b6493443080391d42121407982fd145e36b406f810301ee12f490d8e851ba6146417880ac81e72254403889700c2383402280530c0a17fc11f806703f603cc73282551d09032e752847f00c238340658dd300ae528a065cea50012392c0318df308fe018470680cb0192528c077c0091c9600cc6d680fd006e39940b580071d3a0184706855f1d42095c51740c981ce001c74e80611c1a011402986050c061e8406487d909d213ac0a18ea10ab64af2065c0631be611fc2bf80071d3a01847068d9b010e02240468dad1c5a0454aab9593083e12dc226844709b6528c065826d0ab60b2c7504063800e3a740308e0d008a00d408680630ab6157c02b8ea11ba6121495e8501235a039c27480c9011202346d68e2d2aae564c2ed84aa8193181430180c880c70184706847f11da018c3ef40c78e9e50c475940099d4a11fc07880091be600d42bf80c71b5a03bc0308e0d021a0774a2a815c81df018470681c502b2374c43293ff0072140c75040c780c2383401a81a3018e03bc0e28dd300ae018a077c1a300c238340868035008a014c302860303ca1fd43eb879f11da022402b8dd2818f014c3fe815903c9018e029956280133a9423f80611c1a366c00481bf038a071c7168dd31d321bdc0a78ead1d0a0c046d68033097a38640ac4057800e3a740308e0d0ab6157c01fd4f71d41002675280f108fe001c74e80611c1a153c75680090ab6157c75094f7257a374c27485db00ae1f3492c88830fea144c34e84bd007d015e0308e0d2a26551401fce2d08b636b2004c0611c1a014c6cd87010df219dc33f89bd2946160c4ea81ab001222346d692590fae0c040a38dd3018e0bb410d83ef2bb100e630186010abe117a003c6030bfe001c01c80571d5100e600386030bfe110c01f80631d4a018470680391be6043400386030bfe00f42fb8ead28aa017c221403d80c200f470640638c0617fc0038a5a8073001c30185ff00723acc23e84428073001c30185ff0886019423c84711d4a3a8401c803f824a392a01cc0611c1a00e401ec1bf038a38b4ada8dd2807300e43e08dd2807305bc0da8e85092e05143028601020236b401c8e75056e131c11240398c7a507a003c03900c23834428885924b21f540858e4b007a11bc23d847908fa11c47548ea51d663a8401f8e85000e37cc0a280fb0202374c6d681c5118e551415982b709d239d4adb802f1c15001e3eb80611c1a01143028603021a001c3cf81c5010e12bc6e9400780c2383403194e7000e0d1c1929560807f00f423e8eb308f23a9423d8ea90216392c42c87d500c2383402981b502de063c6f9403d8216392c0958ea9007e03bc0788e85007a3a9201fc03f1be600e442c812b1d520184706804500a6366c03380ff1d0a090c12582471cea3acc732875512a60d04b588361067503fe0308e0d008a014c42c803900ce08fc0958ea9007e37cc0b7810b1c96056442887d710b6214c3018601065a3a9407f8dd301f2265c4cd84971d423acc22e95cd049213a473a8e6525f60b34a268e2d068e1c1207fc12b1d5200fc6f9816f0216392c42a87bd10a2216c01c815f1d42052407f8dad0112554c2a581ab1d59057e301860103f900fe01c88590216392c0ac812b1d5221443eb885b00c2383402280530c0a180c300810d0f3e021ca73834703da019c0b0815f1ba63a140448dad01fe00f401f8ea509123a840fec4eb08b907b60858e4b10b21f540308e0d00a603c4752818f80c650420b0c0611c1a0564a7383470faa0114029806702be3a140b08e99029e50b4716416181f2018470694e7068e0d2473a82cd12a6513475982491cc9057e6cd82430496091c73a8eb31cca55840f6863b064505660308e0d008a014c0df81c5038e38b46e98e99029e3a1407780670486092c1238e751d6639940f6835905b24cda095c10b1c9621643ea80611c1a15fc0ac8df3021a04ac0d3815d8af23ab20acc03910a2042c72581591c5a10f40ae8dad02be15fc466855082bf045420e415d8072))))) (q (q (q (ReplayFast.packedGroup 6 0x57cc83440ad811e4bfc05684cf1b5102b6056808f25fe0b5404687770d1a1a143bd83a907aa251c1b6879319862fbc5bb8c8f07f6077c0bc928d027e1cdc42283510fe2085cb4f81d2815b023c97f82d5090202343bd83d505fe1e0c3cd87931a5e330c5bb841703be05e41b690b72102323c38981890bb2410c09f82c4811f4bfc16a84810eee1a143bd808f0f3617741d483d5015a30dc68b8cbf16e6243c68040ad93d2571a047d2ff05aa1204046877b07aa450c2f0801b058a1e6c04780a58ade17f419f888127e6302a047cc8b197e166c5b9408d8eee1a843bd83a907aa4bfc16a9311011a2b4455f8b011506277c0478aaf251a210c0528ae1015a176c57b40ad811a1ddc3bd83d526222c0416a8a83011e2abc1d486a125fe2b4455f89df251a210c0528ae10bc62c4c4f082650bfe1d8430c86cf160e1cec2cb83d9066e4c7a052c2650bfe1d7c24d875b2ca22c4c58385dd015a463a047c77b07aa1ddc0468abf05aa2a0c1329311160217fc97f8ad10d420ea40478ae1014a2c4c2ee82a1015b2bdc09085272d1102961d483ed0711023e04685e316260db4267408d811a1dec97f8793011e2b5c21280a50bb62bf2052c77b25fe023c56b83252da60f541d485cb093a2b141328bc7108a0e543d397110765023e3bd83d525fe0b543b085910bba178c2b793750bfa10942e58375055e4fcc194818909021672046c77b25fe133c3cd8b1715a6178c212408b865e184438c408986a60d9ca9a4087861e099c36982212542236441d88c103965b6203bc6b1093a141203ac64f0e2901ce03e81f880cf06cc6f0406587f22982031c16f0a71018603d812e80bf1d9c06d405d8bee0c8202dc6c9019901663848d8880af066469140559bc6169c0bc8ce0808b174422793010d72489418140399c821d840224035806a00e41808537008b1d9c3b18765007f1a6c3c680378aca00da01cc0351c820c0201ac0352eb200d412e833f006a00e401ec025262900e601a93152ad217f401c9569214600b478b907301d2097472080350672159c2a6909b08f212ec01e909f2af2214c43e881f0a264214274922c807b1224a7e4039806a00fc01c825d151a121c01e816d067e4c540128119022e0b4c18b8367066215441a18045053201d439d80eb047e551c0cf8a8d00ae53dc02a81bd00b9015e1da94bf0bbe035a02ad0db03223d52029c5b72d7e337a01fc039006a097401f9315022e0d0c1d3868d0eee0e82022d315004a03e412d80d524ce4e5c1a1403f8072097419f8034807b3c240c8903a80735d6401a40378ae62e42003c007024e028c01ac45508ed001e09380a308ee001c2f98730800f049c051819708ee00e400390290bea293c01b80352c15001e09380a3000e11da01cc3f1057100de09380a32ce211da01ac0a3024e065c314813714ce11fc076803720fa00d41ac86ef0cb900d60518127032e11dc0d78d232afa055c01a8045068e04fc01c85870e9a4d4201cc477048e234483b40378146049c070847702ae0adc1218035008a466408285f3149e1cc4377847f00ce0bdc44180a7103d00ce8cc80f700f605c41bb8777198e1a1435f92c51761005621490508013079cb1588b30e7e14f2003d57d00ed000601b8ea90012018470680151be604340198001000e3a7402286050c0600f403987d90f4200e4043953b1b5900f6000803d0bea392a01cc03700c2383400a8df300021f3c1e783211d5900de2f88000802b001c74e854d1d52002400080071d3a018470680530c0a17fc2a78ead002a36b401c8e4b007a03a40d58037137a173c0f28ea100ca120c1a387f70ff209442188eb31002224425b95170b0239943a681fb064a288201cc5f5000100560038e9d0a9e3ab40048033000212340308e0d008a181430185ff09a62f7471681110072392c0b589bf05fa54ec9ec8e65047e021c13e80148013156c00440398e22017c057403788ea51e401c40098002001c74e806100123832019c001000e3a740308e0d006a00dc019805900b601546f98e651b5a26fc725803d0a9a3aa44ea855b0013157c27a8ea08003001c74e80011d52002401a8056801300fc0448dad0012392c0008ea90bd63ab40d585ca807f018c01f80091c96018470681c71d32053c0a04089807e018c04b8ea50012392c07880011d52001c74e80611c1a01142a680f51be613647568089038e035474c82d905a2217c73a8e851d42090c239870c81133a940048e4b007e001c74e806301ea136475680011d5215346f980611c1a0434044406380c637cc046808b1d5902360008ea9000e152474e408b80c2383408680091c96374c0e28ea5011303c4a2a406380023aa40038154807f00247258ea500c238347168111037e00fc6e9808d019100fe0048e4b00c2383471681bf1d4a03c40038e9d00c6021c0458dad01ea022404787110ab600fc75280091c96014c07880071d3a0004754848f00c23834022870f047e05d4528408f800e029474e4089800e02b474e40638012392c0308e0d037e044475280071d3a011402986050c061e843fb80631b5a03d40478089015b0654052d5591d5902260048e4b00c238340df8ea500a64f4a031c0f10322079202bc54d1be5002600085f31d51000675280071d3a0184706857f0012392c000806300ae0434088813b1be6) (ReplayFast.packedGroup 6 0x226067957d070203541a98089073e0622044c0cf2be655f41c092bf05fa079c07b80d506b25c14450959b081a4a4404480c901b6035a070cc190f1a305a06bc0d72a1a1ad206bd50d07fe16cc87e80d701bf4b542df867081b7543431340c9854e4edc2d980c881af3ce40d88ff881ab5c1494882b107fe228439f832b01aa2a54182940481ab2f840c440d1856a4202067d57d06ed03360b884c481972bb46a985bf1abd0326abe8210818f15642999498802b031c00a96712075031e823842720a102ee2f98558816b447c82881d11f75002e2cb800a8063165c2e885530a6a35a401881870f4a17a428d84a50ab21134364921125b60abc06380b50d82138c2c780bb087e02cc8cc835d0ad20f7413d85ca816b165c2e88559089e4b6c05a8a7507be015caaa827a818f174428d84a525b60614a1f95e501760f8c1b6837306ba0cf420c81f10dca0344b1c85750a0d02ee252835b09c61064059806a816b02ec2cb85d1016a30342ac815102da4c541b983030c2e137a05ac5d1016a4b6c05d859f08d611342cb8d690e724ea42f1818304be4c8c95e86db23c2139c0c485e506b25c7c16b82d9089609dc018815109ad02ee96d876308d502e696d80b1150d02d696d80b50bba11aa014d475005102d696d80b915f502c63cc8a82815f35a43608c91015e09c42c7813109ad02be3608c9105520ab410380b10166013418d40ad954602b43c98aa8803f007c0c540ad815e2a8c2f182c3153a4bfc05640af9546178c1618a9d0baa02b63cc8aa6814b4d6ca3540539a06232c5ba40298c8a570c3214013a92e12dc00981dd014a004c0ee814d005201060b680070ec20cc4029848d181900ce0ef8012805305342fe4013802616f425b8029014e00cc02080a5829a4c4463f8559091a17f2020c00723361dec00383430eee1a2caa581691bae52dc77f814d0bfa02d40208379171a033c3c9828680833c2c0e581cd1dc63c7cadc84fb081e17a2019c00700665c140474033a62212dc0124029896e00a40198029000e466c25b80292bb6001c988876118ce0f6c1cb8dc904b64fcc1cd95bb18fe475c3a981ee8053004c2de84b7000e4c440478041110202f46eb80bb052e01f401484b908a237b2020c00704ba0f6c4d08c030f361e4c60280cf180d004e0098041011f001c3bd826b0685023684286ef2145010600984b70067001cb828260804b4afc0a68c7e8027001c019919b002600cc25b8025014e0104051877b0752598c3bb868b0d0a001c3b08dc90cca488c0f981e90f4a132c5404041a6221dec592879b140e546c2cb83d88067009405380a3096e001c988803508ee52dc3d78033045215345d080b5164100ce00380250026028c12e89a102d220cc1bc4025896e001c01280330081014e0038135005a14d470b40419e4e2204b8086ef21bd00ce9ec95f51e861bac3778f5d09fe3d5a012c4b7000e4c443b080130082014c0198f270602576c05e80bb2e0241cc03c8025011a023c4a18b96811f41cc7cf87af039e05ec0a590d1081619c2046c945180500ce003931127b257d4abe8f43006602346018b2502f60f042108f171e964d2c7a8408d83ea0232019c0331e8502361748421189e3d440b8840b06ed014e02993d92afa085479940539e4e084c8574041896e010479395db134101064d080072e0a16cc3124013998e001e3bd82d525fe0f540468055000e2f7c65e80a716c6077c047805319be06242de8f1727b241ca003c0a5011a001c1f680130ce605f4254859f0ef60f5497f82d5031202bc1628395099d004e00383ed0efe0234052817d0b3e01543bd83d525fe0b545f485bd0312425c4a384ce800f029404682d525fe01540098be90b7a30640be859f0ef60ea41ea931103122c940ef83eb008241cc84b87e10ade55f495f812903720f2c336800721521974193967e802702942cf8055011a1dec1d483d525fe0b540c480ad015e2dc406391430bc6004c61a890f19fd031e5b8865d0bc2166c16240af82fa029c2de83b91e2e02f407e842b20e502b60be8d2b175216f430340a580aa0b5419280ad014a30642ee96d0814b015404687770d0a1dec1d483d525fe0b54988876104ca023c68a8b8d00a6062405381df2d1a21143f381b7029a049c0528c7f257e11da056c77b07aa02b42ec8189016902b60468055011e2e346a9859b099e0db432e40a589ba02f407e85fc80ab1e4c02a408f8ef60f54aca92ff2622053429888bf1c2e526495f85fc80ab015497f877b26220534a29405585aa4c44052808f011a1dec1ea8325015a06243cd8b270b4601540ef85bd20e655f495f95f50cda2722056c5dd19d10296047808d0ef60f5497f82f3014a1e6c05640a585e6023c046877b07520f540638189014a251c1b6869b015e339464385bd07e6425a052c08d25fe0b543bd85910149031e04680a70eee1a2c3bd83a907aa4bfc16a85dd0bb2251c1b680c704ca02bcb148179102e2d748b3928c818f2da466d8c8703be0fcc09f93db1a8e48340b2864c815f09943d5962916ba205c8b3968c815b029c1d480ad018617745d68cf702f202ba061cb8f00aa3384057c3eb04ca5abc63840ad8b3e169c2de81891e2e37bc842408f811e4bfc16a8481011a1dec1ea80ad058a17640c4879b0f2634bc5bb869b128e0fec0ef908106ea)) (q (ReplayFast.packedGroup 6 0x1c6cb4183800e307a0bec00719e105a60038d4082cb001c6b84161800e362a0afc0071481057600383e282b3001c1f04157800e34a20aac00716e9054e0038c8c82a3001c660414f800e34920a6c0071781052e0038bfe8293001c5fb4147800e2ca20a1c007182d05060038b9a810f443c0439046827b001c1ee4135800e03ec6c9412f800e164a095c00709be1e8c1204129800e5832093c007187616fc62140399f3e00e43d78f91090e377a01cc8a10071046e08d81a70335049697693d50bf90386003879901c100d601a87ae823f227c45188750fe64d9c0eb85091bb503fe00385e10b1617643b980ff0ece16b207fc007054603fc0bd87730312047c1b683dd18c638c42d6411f800e0a8c0bd8773082a031c71985ac82373d8c0ca8f608233001c07f4103800e040a08bc007179e1e645e94113958e0b0c5704111800e1dca086c007175e04fc65b410b875a09945e340b9817229da06ecd95183103461f3865c818f0fcc60483f91729019620c841b0829000e9fe80028063019401840a181420342020c307073d00a613980dc804b453c2248028800f010400392ef0049010696d805d25de053402080c70aa501060a6805d008100962e9814d25b617f42e9950d068600941354105863e1052012d705004903fe07f81038f261e646bc40ff9ae61e346b840fb8f260a6a07cc0f90f32350207cc799189a346406287fa81ef1ccc4ec40ed95ca033e3cc8ae081872afc3cc8ac2810f07340e881c7210a3ed485d843f2b31015620286c7061e2454043822100aa20e2051c40302fe0e4202ac6eb23dd01261ff8f7c807f16fc0bd91d3293900ce2008459018a3f02009c79b01da1e4c06780490f2600fc01980ed002619a468d817b03be4e2c96d8d2e8027004c00380a325de0bcc02a85ff0cfe180437f8b031af605ec3a091e124160f943048c5080ab001c35484e9109e030c96d80548187155c0bd81df27164b6c61b8d1f228617843928c8b03520b12051c557077e1aa413e83db22de00040514013800e2be4179855701864b6c68b80130b72182c1758c4a81872be41e2827d01860f6c8ad8d1680931e4c01f803301da012407b94b5180903de3c980ed019f17742e4866925b6004c69740498092001e1ff8006809303ec07f80cf01ee4c4407c85d50c16012465f40ff983a4d7467b40fb8aae0e0c1f5817f274221143d3947b0b72331a067c55701ee03e48a185e1019e4d745e88bfd0d1e1f9207ccbbf26ba19ba07bd4b507ea031424f8a8502f6077c05285e117f9028e24f83bf0d96213c05191430bc2033c1f58bec819f320c673868f19ad028e32c83ab18a101560d28ad2807f03b41ff85cb00264b6c5b94033806600fc2f18b80807f0a44019c033007e346c2ed87931a9d00fe01985dd0bc634fa019c0330f2600fc66585e319ed00fe076803f00aa52d42f18bf480ab0eb41c5881725de174c02a85570bc60a246a1403f82fe0fac3c98d4f019e210c422881b0f4e52d460e82f3075a0994354828b0146368c697849d2e2200fa067d3432742033c60e403381da1e4c9ae83ff00aa4c442ab80f725b634bc019866881ef178c2f08bf51a8634e417981f50d1e324c20693bf277a0c648a18745239a310417f824d07ea43a2076c79901d903d6444856281e71cdc3ac85170ed203a2077c0ef1086227c2da40ef84ce0b02076c79b143a1dcc07985e122861b8c6b180ef19661cdc07a8d4d01ee482c20782750bba1d04076811f1b1e14a424f856309e6222207bccb319ea166c47a40f58bc61dca079c77301e6178c6a640f38ee603cc2f08d6281e7287462d80c509d20fd496987730ec6156c079801b01de32cc07a80f71046209c8f887f10c96076c0ec8d8f02ee07748f087410866054c20992ed09fa380a07bc0c50cce0af4229811f042e1d049d140f5818a0fd44398879106e1fcc3d4937d03b64f144d1855702ee306cb0d8cf481e7287462d83f50d9a4b4c2ad87730bc61d146a680c501e6210c44f80f50db6047c6c7873301ee21cc43c91f10f5218d44d1821719ea4ef42068319239903de06286cd09e2199c374882323e2471a07ac7730bc635349df85dd19ea16d407640f3818a209443a8667057a114c464811e81df1e6c52b40ed9b8a0bd2075d23308d103a618783fd0a5219f4b8885292d45037e0e481c31f09022e17f8a651022037c04540e799fa032457285bb158d038e96c841481ab2d8c0628cc8819f5a6c2ab40c995960b0c57b40a1856a41e415d8f84811f32843c98ca70f361e646518ca50b22178c2b792db26ea15e4003809481130b242e5401180220a62042c171001100fe2ef8d648063088c3288b68801300c43b2800907fe17cc5f0403187fe0224af9957d0702033c39f92bf05fa023c93b8031010a00243b3876303ee318c01f8e30810b0ffc04785f30176154c1ec861f0c360324042818522e100c6abe8381019e1cfc93b85f307fe02240f3810501ee4afc17e86892866011c6b480090142519c26b80310f7e08c2064c3dd18c6015a044d5f32afa0e040f38105019e4afc17e97050112032406a91fd2a7e0ffc05d83ff07321cfc105805f24ee0f8c1b295b109c60aac35d845081b7036c6a487931aa1036e3cc878d1a95035e69d87991a6d0356abe8381011203240678397073d03260c485cd07b9) (ReplayFast.packedGroup 6 0x33542b484590e6604dc3e840598eb2028459d8b9f16fe2e241338601093e03243da8b4900b20c42050c56902fe04dc0508c53187e311422c849f0e6614a43db9093070e33b2050c17f01be100421590688067337c6a98b8d189234f40198d6c812b02542b4813701421c0c38086fd01ee337c6a98c491a7a35b468a826708b220f407a40f78b7630d40a8864119fd033666f830d18d902860508cdf189234f46b68d1504ce1004b6b860109d902862dd8c3502a233fc6908541058902565c685bb16e1018e03a874507fe1774aa4805323c217842f1876327fe4bb498593d5024a50842bf806308ee2bdc5838aed0226073c07b40758bc6025403a92ed27aa002a03ac0952b8e1b142f185e123c2014c32e85dd010e0ffc094808b00ea034405080cd0ee2109c88740cd8252197407c80cd1ab21f4c66a40f9973e1f4c5b140cd8a5203cc09f8abd1992088408440a18cde2cec0798c4480eb178c2f091e100a619742ee808707fe04a404595e500ea08f42df80d3167630fc622817b0e525c3204ad1e10bc2178c11b828c8117581c04540938b7e0482045c0530116178c93591e10bc2024c32e95490d8a177404a80a10ad22d8c59d81b1171a2e7c5bf8b8901922d241b6824e81930edc391830d0a81028602985dd0116062204bc09707ea0fa204bca630cdd02562ee808b03121784ae983ff0bba022c17385e3273e15c41508249027a09ec0908ae1065e2bdc4878abe8127014c04591e10bc2178c1a388e90a3a1774049920d2ba6193403a409385ce0d1c094809324d606242b440938eb20d1c4748b6316762e345cf8b7f04ce0afc24f876f2405022e2ee95e5273e0bfc92e809301161972049c27523c2178418c93bd2796349a045c34715b5021e1058b8c80eb172c5708b0715da0a6419740538bc2006c1ff80532c0e17f402ac107284d014e2f0801b0026177402a80932b8e1a4c1ff85e3024a014c0e0807501160aa203ac05524ba178400d80130bba024c8f080530bc60ffc2fe88b32e9a4ea42928013051e4c8a029c5e10026177402a80932b8e1a4c342865700a6497406682aa80a7004c2f0801b00a6478439c92bf26461d5a029c5e30bc2006c09280130bba015404993d70bea0aa458d81772b8e0ffc32b9421047e1a4c342873923c21d8c9ba8647012a46f4199833d0a4e18ac21e80530dde088c3308075069e2912029c8b1010e03e4073849f0b56227c45386f104fa142c2df82c500a6053a02ac0130bc247841ff801b00aa17f4ae085dd03121ce42f181250ec6025c1b6837106de04f4198830304f6172c19782c3073a03b406483f50e0e047a04bc23b28b615a44c18799012e07ea02ac5dd0bc6178400d81252c0e015400995c701420db409e865718d102862fa85dd031217848f085e304764f5c58d812102961e6401b80a0829719bc59a8b39166e255c1348b32829317845d24125824a4f542bc40558552178400d91e10bc60ffc0928013055a1e640a5814d03e606cc0d78149080201541d6910502b206f20a6c2b10cde05341128265075a07f4294963a856303141128fac8297035c0a581c882b30db40ac42ad8f32088a154c5e30bc247843cc81f10537072c0fd81b5028e07bc3ae849f06f5073e57b81cd0b762b420e0d3272e064c9206fc1c101be41940e080df039e3e4a105cd53189234f414c8d6c823f0314294849f0b560ffc08f414b83f2068c17780c505fe052c6e786a9109d045e0de81bf0416045c06286a904c6373c45d41298252068a13ac78500f5093e00983cb0f2e06c203dc29b0e8a1d0439c85e300f608de00983cb0f2e04a632e81b1032e066414c8160812f06d4094872b03e101ee2f187410e161b8c13a938f0bba093c04b92fb05ba01ecaf28236849f1774af282750dc61d0441482e5049e08da151c5bf166d0a7e82e874f20b10a6e3a1873905190a6611086d307a1054665e879902a1043608681a8852f0cfc042428d80260f2c3cb828c8523165c46685528087010c656417582ea008a061d42906b9005e189920f002d001e00380c2851b001c35740fb800e03ea076c00701d903e600380f88117001c04540e7800e039a005c00700150a2e00389dc81b7001c06d4241800e090206bc00701ad032e00380ca8113001c0444037800e00da029c00700a509fe003827e8513001c2bb4287800e1ad2006c007001909f6003829e84e7001c1514271800e11aa136c007051909ae003862684c3001c6314255800e303a128c00717e109360038c208497001c3194249800e2fe2123c0070c6d090e0038a74847f001c3524231800e0e82114c00719f9089e003961c844b001cb164223800e4b5210ac0071479084e0038d868423001c1ef420b800e32720ffc007193107f60038c4c83f7001c5c541f9800e311a0fbc00713fd07d600389fa83e7001c66641f1800e2e0a0f7c007167907b60038b5a83d3001c67a41e5800e2bea0edc007150d07660038ab283a7001c57841d1800e2b920e6c0071621072e0038b908393001c6aa41c5800e31ca0e1c007175d06fe0038c26837b001c64a41b9800e32da0dbc00716cd06d60038ba28367001c6a241b1800e2e9a0d7c007188506a60038d66834f001c67c41a5800e36420d1c0071abd067e0038cae8337001c6c04199800e35220cbc00718ad06460038d30831f))) (q (q (ReplayFast.packedGroup 6 0x66495e84591e09023e04781a2813300140e640978346071404a830b080e04fc39b85db03324e1c9b58902812b05940d181cd02f6077c1c2916d0fd619e438f409382f60732031c5e30332068c32e81b100c617740b2406380660f9409f8529093e018c2078197039a03140bd970a80c71d7409f873700c605f2047c17d0b360732028c1d3027e0762025c197115e068a008c3ff00a1003e00780330221003e019827307e20fd41fc83eb050e04d4008800f272d004632e87990371003e019827307d6108c210813507ea0a1c13883f90e7e118c18c800f06da03fc8e68217011e09c42df85bd034a06a412089f500ee036a007d59b0632118c39f8767006609c4025800f00220cac0c38119013e0db40ae80ff012627348e681a50352036c10b88de812700cc08c852702ee09c413f815d1b8e0a3c120404b8066012c6c187990425012e39f8319006609c41b680ff239a085cacd815d08c609cc025824100ee036c0498799127a36344548d6081271b040c781a50352092c465845902320d2c2e382cf050a445a025c3190e7e05dc019827304fe1c94025818f034a092c3638093012a03fc0d440958ab659742aa40938d8e1ab445c91f1115a1f8c46b9449151606ea025c3190e7e24f447888990316012c08c408f873e0462041c19f0106022e9cb817c81132af46648cdf077a3352041c18f07ee065a029c053030501f637381a70f2207a201bc0190385006e0b5817307fe154a00cc019044e178400c81ef006e051c13181b100261ce4366801b0066178c2ee875707ca01ec0e5829b0eba127c03e865b0a120504219964f03ba212c044842c80ff196c9ba40378362004c39c85910eae06c400985e103f617740e585290e72178c03d849f00661e1c1f28591003207bc12f807d0a12142c219815502e21b0403f81b704ce00da03fc06d013a0dda03ec6470362004c2f1807b0bba072c24f85e103f600cc1f2801903de1b342be81b50cb6050435186f111aa23748ff884d256a51ac2e581a1032a10b200cc5e30bba072c2f081fb006610440f6803b036e01ec00c85ca806f072c0db85cb04da00dc90b407b96fe1e640f840778ece566c1ad815c80df27f461485a880a703842f1807b00de014c03b803b0f322fa45f98a83177a16ec9bb407780f600cc1f2805300de005c3cc8bdf00ee2fa203dc5e300de014c00b93410f324ea432385e1096e2fcc5fd88cb18262d5c35987e50e4200fc05c40538bba014a037c799164901b6206803280a71e646014017879204bc003c3c90b960f241e180ad06da014c00b83a9000e0f241d883c3015a043c037827526260ccc19785e30a4e0fd4036961b071e05dc57a808f15ba127c062970b027e1784575406f879209c2029c3c904e2014c30780170752001ca1f83c907620f0c056810f0ece09d4989971f00da586c8fe832b030e0244037851d0bc248342cb800b08521e64aaf8ba115d901be8fe85e32afa4afc2f0960708ca31a427393a880db0f241e380b080a71e3430780170752001ca1f83c907620f0c056810f078e014cb0d92e100da09d498991fd0bc617849d483752b865694a3381e70186002a036d61b0b7250fc3b38119083216ec56b85970d8217040578207058e0bec036831a802f001c1e183c9075202b4037961b0302005c13a827080eb078409c81d480df0f241e18007015a0f1c037878d151101be1d4827500de0cca003c3c9000309c400081cd000e00cc2f185e107ca07441d9807503b2450c2ee832f0b9603bc0f240758e6e178c0e8803307ca1d7c2ee85cb03ca04fc24f806381d213dcb88400184e2000409787990b9617841d9800706da177455780f315ed000609e800707621e64056872300ea09c42f085cb07660004294806280030004186875f0d0e2abc8a1832f23da018a03ac0cf0bc609c2031c5dd15ed008e059802280c3113c21783450aa1016613a829280a729f40ed85bb017100ee207803380a600ec01991430dc647842f1807d0106026421b403b8066450c37195c713b61d8c1ff85e102c600ec03d91e126420162029c03b0066276c8a183ff0e1215443b185e102c61b8cae3807b23c2014c93e8059802619741e580d1049e0a3409f829e80a7020c2469351086500ee8f085e30bc23044019914326c217c42f986e32b8e004c4ed807b07fe197401d93ff01a2093c146813f20b641548188f0320ae11cc07884bd0a3221f403f95311fa21534829403b8b3200cc8a186e32b8e01841bf4033a3c217842f1805300ea1d142ee8033036206640d1819702c2059424f80c50e6611644fa803b0fa2085c438813706d647fc18c971102f900ce019805900ea17743a291e12bca0c640a48d2680b34b64019c06300ea1d141ff85dd2a921b14342808b00a647842f085e30ec64ef402c85f50066024c04a80a1167605fc04b90968127178c2f091e100a601d4aa487450bba0ffc03193bd01161a14362876300b217d4019876d0b7e024c55f85bf065e16fc3208ae080671a1466f8b8d189234f40198401018a14048c48fc51f863efc25c8d1480b301640648cdf171a312469e84012db9032604a80a1167605fc84b8c611f210286069821701422e7c5c488df16fd02860bf8401212d02563378abd01aa33244ba8cd480b31da43b8876d012a462401980590cde2af45b180d51992) (ReplayFast.packedGroup 6 0x1a1a011c751033900560128b13004a005407f8d60802b010c015801102f6005401280050d2a00fc451871b0e461c843f483cb18ea360c0dd836d0046037432e838f01e633ca021c1df0055005601280050d621aac00a402b805601ec2f182728057172c0028017002216fc3c68ba90bc22e24b86889f0f4e22f447d9341127a4ea45cb86470cb6018200acd2b0046360a008c027008a012c2e280430022552c258801500560d1c89c8597117e2f840ae806b0412499a035d52729324afc0054043808a17142cb8be12336005600a80450b8a165c19f8be0802b01142e2853100960ccc39d80430bb611b43b2802b068e01ac0b1827500ea04fc00a800501b61dc482684590f1a363203ac0430d2e0012035c045000a1774266404b809617740224061a38e2e7a025c02b068e0a0c02287650086001420a8273026a17142ed8597117e058c95e8697061e00143ac8737027e416482a905b1c2615743b488e1105d01165c681190b2e010c6a9802b027e00143b180330e724ea42f1816707ca191c69e804519be00ec02f801715ee3124043812511e6077c062865b0fde1fb47b98f6f00920ffc6b592750de6547405d876d0c25011601983e50086354c015813f0e6e0014187834d106a452c4028af6808717642f08118805700ac64d804302ee001400b8dc50232450c03685e318920db466f8d3d0db22e3463680cd018a14b421580e4808700ac64d81192286178c9de8b8d189234f466f804b15ed00ae29887650cba177408885c50b2e0e7c2779211063a4c52013c3cb0f2e0012012c78d0009008e01280230ba2453c1018345288d009601180432606453c9788259089e17442b585590b2e16645ec830304a5008e90992f1004a008c24b85d100c1008e8a7802504064bc412c844f0ba20d142a8816f0046011a012d2f1008600ac981844f0ba200940408595092a01140238c0d0d3204b42fe40258ba2453c9788259089e19ac0128c0d02de10ea012c5d1229e4bc412c820d004e113c012825316be148c8bf402b851e00aa031c017000900ae8a792f104b2010c106802b00864c52027c5bf0001010e2e8800da29e08149788259089e1ae400694470ab214d424b804f260213940808174801b453c10281310266013c0224005800a03fc0e64005801a176c002400d801a0624021400d800a018c0cf800d0dc20442006c00d02ca018c2b6819e801b0014031819f001a1b840c7400d836207340ef81a3000a010c0bb8063033e1dfc1fc800d0b7216f40ab851b094a4c040cd806b032e198c482890710361fc40eb80bf00ea1b7408e81432b92027203ac0050a36167c021858508b60a44088406b812e01da006c1b107f2010c0bb8063033e068c4a588e5032e118c006400583460664035818f0e5e0014021817700c6067c0e681b103be0fe420493cf032e241c48484630816566c3f8884d02c20ea40eb8933017e085c16d82e7085901ae002806300da067a002c17d0332010c031819f034606c40e696310096065cae2808f02c2063c3688005038a0db48ac404380c6067c021818f00da00cc0be84110bc6065c0d88199039a012e0ef83af2d1d010e04a85db02ca027c04a81a30e5e018c0cf81b1012601ac0218453226e029c0cb821728be012c6ec40438362024c04f81a3012a018c0cf8075120247fca35849d0096085c02180a6809712740ab84990d02025436e81a3010606c404984a90efe022c20b804b023a088a045c063033e4e5c119817d1c52042c1ad814280eb068c3978063033e517c3c8819707964e5c1b6817d01460712021c0a1034614a439785610ac604e409d81370c5a020c04984a9012a13a4031819f042a057c0ab851b00ea144443f887b101e010c045946b0f4e241ca2f8781032e08ac33d939703d645540be408b842a057c3408279043207ac0cb91550115010e23f872f008648ec04c80a50fe619e49744075812a1dfc031819f0a0628ac088836d010a0732035c165012602840d18529012a13a4041872f00c6067c10a815f02c2003494588e5120a240448385b9117a47fc3f8946b00ea12740ab851b00d6158447586350afe191c1228483013242748c486b904a21cfc3ab4099808648ec0eb406b812a059404981a301060584945890123fe51ac24e81570a36128c24c852b120a22f400688e50b721cbc031819f0132065c0579195230e050c271965501661134035824c8133018c0cf81a3272e02640be40af8346115c041928b120e1fc410a8197043a087c05792350182078c0eb40af810607540ef81cc814f1b74a1e40a18106068c3978063033e221444391ff1206517c3c081970cf24e5ca35817d02fe06c204fc0830362027c050817d02fe38cc15740a180c6067c25384ce813f06c40418063033e027c0be876706324e5c1d3868d0d2609bc17f822323aa15144d5409f8efe018c0cf81a30146027604b81c4812b066404a81b081071dfc03183ed01050266b9381cc812b02540be86d50346027404c81c4813b1dfc031819f012f0db408840958daa068c39783f90f02241c3f88063033e0c649cb8197039a1e4405583cb073e0592047c0632286067a031c1b1068e023c031818e811f025c26781a3027e0d1c04a87650a62023c19981cd0e76077c0b0800d22da05dcb0d91390286055c2cb85c50bb6029c45f81630776)) (q (ReplayFast.packedGroup 6 0x90a00bc003002e00cc00680e2802f004c00a800b022a05dc0b595f3002e06246698a1b0a86176c0ee8011000655f420a80fb01b60ebc17093dd050d005e009801500165c14450816b2be60ffc18987931aae005c19b8297068204ac15386ef118a014a00bc013002a002c6ab801b2eb203fc3c992bf2afa04541b2816b2be6165c1ff873b01d6008c00b401b80260054005816b2be60ffc05482971321005e1ff80ff002a000ca9f801f047256cc31f8419050e00b406940158bea01742f8803f0026005400b8767001a006c23b810117c2154c2ac801f0a66562c26984f909a212b200dc015002e00343b3801b0202325c0108193007a02da010c03f0d2213e428a801e803701742f8803f04ba0054009815d002e09bc001933504be096c12b93150412562c23089b10aa1005602e8003007e004c00a87390186040401c4015802a000c0108d4700350086001803f00ba031c20a864c80370054008805d000600fc00d833f035a0c0420a85688037000c01f801100ba00d400a80c7082a03ec0149692802b017401f80132c36006c00a847680372204080852106b9005601f961b001a1d9c02e801509ba0eec27c801e802b00fc02e85a0800f1e1c01940038006005400340038056001c001801101fe0ffc00d85f5004e0db49cb815d008a56e4010827a804f000c00882110486097413d95090043574c037401b804e0ffc003800306da057400b8009008a0c6403c816b00ae0e9401080bc8007001c00a8003007e002a001c00300624eec00d4031806e000c018826f074500c600180370022005c018841706da00ec844817900f900ee00b836d075e01f201bd3970037005c00d8004805700fc013c0270865000e0028013000600561b68084800700ec18c83d3000608c400a800a800700ec1ff806d07a61d9c1c9840b006e11dc14e800508ee0c040158011050e0be4062800309f2036a01bc73f0b1900ae0158010800300dc000403f802a012400a85f10bea0ffc0038041000a00fcac5816d233e15441b9848d06060d548b28bdd086900fe00385f5002a010424a803f001a008c00f851f0289008e45085b3004500fe00a88a10086062200ac5f10bea0ffc026803f002a001a01fc03f18cd00562fa88a107fe56d40028115009a03fc2f8816d23360cd461c8373117e176c2d98303091a459400a404daa3617c401f804c802b00445d2836710221bac00a404d875217d41ff800f1de501264508048808322840208049a6960e4c021c5dd0b660412020c3ff18ce17c401fc0910b6100ee1b680168073168423b4037801a09c2017c26f179a4edc228402d823216fc2de8190804f165c003401b86da004a00bc027002e000400481890b66006a00bc0270312000409e802d04c2176c8cd81890b5e22840088e0500ce368418080171426518c817402d800a009c0c4802d012258c401784150082004a017c027005a06242d784c9024638941b48552805b009c0c48001027a38148cd80268057046c01c4027827a009a014c1ab032a1832013c3ff004e0a24000801104ba09ec0d694b7060201ba013c085000100964c086ef1461007e07f85e88033043481f8182800709ec23b8295054a000a008c011003209ca00ec531009a12d4014400d8066178c2ee800d081e0cbc206801f004a039c12382550bc2007200fc03b0bba007c2f18025802200340fe800d035e0cbc3bf806d006e06fc0ef80d902f6228c3f9853b0bc207e200fc275003e178c006877f00761784036805904aa049c00e82a3006d0076002801d0f3207f200ec5bf02f6127c0fc872928d5005e88f9051016a071cacc90c8802b257450a400d8efe00143cc8037000a0bbc15980070b2200543cc85e3006604942f0840d001a031400b8f9303be01449f38f70802f001c2f182b3006600142c88125001a031417780151f661e642f0840d07ca4afc9eb85f51ee23ec42858051002e04fc2af81531f5e17741ff87bf257a045c016802f0965005e00385e3056600cc0028591024a003406282ef002a3ecc2f0840d07ca1d340ef879903fe07dc0fa8f9327ae3dc40ad85f51f62143c28685870bba086c0e482bd0bce02aa00ad607284e041c219400d8bc6178406b800505de001c2f18033081a0acc13a87670bba0054006813f0f3206f200ac5e102cd003600285910bc600342198055205a077c076400d80661e1c20683ff000a16442f18275257e581cabe85f5208e00743cc80ed045205a46b4817b0f7e021480e800d046a139a008c7990009001e0098005802a1d8c008859f000a00ac01985e107ca009c2f187392752191c00b806d063e0d6429995c3004a4e8c044800702fe010a012c015002e01b4002804f0021005e00a85e10bc600cc1f2802b0022167c002865d002e035c57680cb193e4ddc66a803b1889005e015865d000a00440128001002200ac00280150bc61974012803b065e005c570402582f60e149ac8694802f005401385e30b2e00ac01d81250e72017c002865d0022005c39b813f0a524ea432385e10ec6059c01983e50eba167c465811f018a05dc0bd87d100923dcc6e184fd160e114c2dc876d0ed216ec0e787872a3a08b401f884f2b4a02e402d80ad04022e1a00ac0050022018c00a85bf0049012e0408072808b09ac1454025804a2c4a021d177071a19d4587403f8616) (q (ReplayFast.packedGroup 3 0x4461c925d07520cf4029800f003216fc140401187260194017918b0c42083a003c013002a002c2cb83ff0012154c025818d01fa115403481712b1614cc36480bb000603fc9eb80111636005c2f1800d000e1efc209801b0a7e01fc30d809b0039006e006804704ee519c2f284d6802f004c00a800b07fe002402585970aa601a400180ff27ae004422a8b1b031a03f45f08415003e040c20c818502f601c437282df011a1e4c26b822f0b0a00b2004c01700260054005816b2be6000c07f93d700225d640048b1b00361054189833f2525006e0b580092eb2355caf9800301fe4f5c0088015001a0a5c1a08025054e) (ReplayFast.packedGroup 1 0x4002801307fe03fc00a80030016165c9eb80090aa6012c5f09211017614cc29a818d02e201a4042837301fa001c0c4953f06ca003400f81030f26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31495 : (runProg 6 (evenMask 217) (s31495,get4 s31495 0) p31495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h92 h96 h106 h111 h112 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u92 Z1394 92)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31495 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7116,(R u1 Z5 1)⟩,⟨Z895,Z4616,Z895,Z895⟩,⟨Z1567,Z5166,Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6154,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3692,Z7334,(R u68 Z172 68)⟩,⟨Z1088,(R Z4763 u78 78),Z1088,Z1088⟩,⟨(R u4 Z1837 4),(R Z5427 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),Z6430,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3882,Z7601,(R u68 Z373 68)⟩,⟨(R Z1231 u120 120),(R (R Z4890 u78 78) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u111 Z2020 111),Z5660,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2927 57),Z6754,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z644,(R Z4112 u79 79),Z644,Z644⟩,⟨(R (R u92 Z1446 92) u96 96),(R Z5009 u79 79),(R (R u92 Z1446 92) u96 96),(R (R u92 Z1446 92) u96 96)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z5858 u120 120),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3237 u47 47),Z6917,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3538,Z7179,(R u65 Z25 65)⟩,⟨Z935,(R Z4677 u120 120),Z935,Z935⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5204 u120 120),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2605,Z6234,Z2605,Z2605⟩⟩,⟨⟨Z225,Z3739,Z7381,Z225⟩,⟨Z1118,(R Z4794 u78 78),Z1118,Z1118⟩,⟨(R u53 Z1888 53),(R Z5495 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2753,Z6541,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),(R Z4002 u78 78),Z7742,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z4912 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2067 112),(R Z5698 u120 120),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2951 57),Z6785,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z662,Z4182,Z662,Z662⟩,⟨Z1496,(R Z5048 u79 79),Z1496,Z1496⟩,⟨Z2302,Z5962,Z2302,Z2302⟩,⟨Z3319,Z6944,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3593,Z7228,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R Z4715 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,Z5265,Z1735,Z1735⟩,⟨Z2660,Z6280,Z2660,Z2660⟩⟩,⟨⟨Z289,Z3792,Z7445,Z289⟩,⟨Z1153,(R Z4823 u78 78),Z1153,Z1153⟩,⟨Z1943,Z5530,Z1943,Z1943⟩,⟨(R u117 Z2789 117),Z6602,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z514,(R (R Z4036 u78 78) u120 120),Z514,Z514⟩,⟨(R u92 Z1328 92),(R Z4940 u79 79),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u106 Z2166 106),Z5730,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3036 121),Z6824,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z707,(R Z4354 u120 120),Z707,Z707⟩,⟨(R u32 Z1512 32),Z5071,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2368,Z6030,Z2368,Z2368⟩,⟨Z3380,Z7002,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3647,Z7281,(R u4 Z155 4)⟩,⟨Z1023,(R (R Z4740 u78 78) u79 79),Z1023,Z1023⟩,⟨Z1790,(R Z5336 u120 120),Z1790,Z1790⟩,⟨Z2707,Z6350,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z335 4),Z3835,Z7477,(R u4 Z335 4)⟩,⟨Z1179,(R (R Z4855 u78 78) u120 120),Z1179,Z1179⟩,⟨Z1973,Z5563,Z1973,Z1973⟩,⟨(R u117 Z2846 117),Z6715,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4066 u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u92 Z1376 92),(R Z4970 u79 79),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2210 u47 47),(R Z5813 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6885,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u32 Z764 32),Z4510,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R Z1551 u78 78),Z5113,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z6082,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3451,Z7062,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z7133,(R u1 Z12 1)⟩,⟨Z903,Z4632,Z903,Z903⟩,⟨Z1573,Z5178,Z1573,Z1573⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6178,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3721,Z7353,(R u1 Z176 1)⟩,⟨Z1098,(R Z4767 u78 78),Z1098,Z1098⟩,⟨(R u68 Z1853 68),(R Z5450 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),Z6462,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z384,Z3886,Z7647,Z384⟩,⟨Z1235,(R Z4895 u78 78),Z1235,Z1235⟩,⟨Z2030,Z5674,Z2030,Z2030⟩,⟨(R u121 Z2937 121),Z6760,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4118 u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1469,(R (R Z5025 u79 79) u120 120),Z1469,Z1469⟩,⟨(R Z2267 u48 48),(R Z5863 u120 120),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3259 u128 128),Z6923,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,Z7184,(R u65 Z30 65)⟩,⟨Z942,Z4682,Z942,Z942⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5223,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R Z2610 u122 122),Z6244,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z249,Z3763,Z7393,Z249⟩,⟨Z1124,(R Z4798 u78 78),Z1124,Z1124⟩,⟨(R u117 Z1905 117),(R Z5499 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2757 53),Z6549,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z461,(R Z4008 u78 78),Z7755,Z461⟩,⟨Z1308,(R Z4919 u79 79),Z1308,Z1308⟩,⟨(R u57 Z2095 57),(R Z5703 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),Z6791,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z666,(R Z4237 u120 120),Z666,Z666⟩,⟨Z1500,(R (R Z5053 u79 79) u120 120),Z1500,Z1500⟩,⟨Z2320,Z5978,Z2320,Z2320⟩,⟨Z3339,Z6967,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,Z7236,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R Z4720 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1744,(R Z5288 u120 120),Z1744,Z1744⟩,⟨Z2667,Z6302,Z2667,Z2667⟩⟩,⟨⟨Z303,Z3803,Z7449,Z303⟩,⟨Z1158,(R Z4840 u78 78),Z1158,Z1158⟩,⟨Z1949,(R Z5538 u120 120),Z1949,Z1949⟩,⟨(R u53 Z2808 53),Z6622,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z535,(R Z4040 u78 78),Z535,Z535⟩,⟨Z1358,(R (R Z4948 u79 79) u120 120),Z1358,Z1358⟩,⟨(R u106 Z2173 106),(R Z5748 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3040 121),Z6843,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z713,(R Z4405 u120 120),Z713,Z713⟩,⟨(R u32 Z1516 32),Z5086,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u112 Z2377 112),Z6042,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3386,Z7010,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3675,Z7298,(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4747 u78 78) u79 79) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1815,Z5370,Z1815,Z1815⟩,⟨Z2716,Z6366,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z345 4),Z3854,Z7503,(R u4 Z345 4)⟩,⟨(R u32 Z1184 32),(R Z4868 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1977,(R Z5577 u120 120),Z1977,Z1977⟩,⟨(R u64 Z2876 64),Z6727,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4078 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1384,(R Z4978 u79 79),Z1384,Z1384⟩,⟨(R u111 Z2222 111),Z5823,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 Z3170 64),Z6895,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4538 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1555 32),(R Z5134 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6106,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨Z3458,Z7070,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,Z7148,(R u1 Z16 1)⟩,⟨Z914,Z4637,Z914,Z914⟩,⟨Z1597,Z5182,Z1597,Z1597⟩,⟨Z2576,Z6196,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3727,Z7360,(R u65 Z206 65)⟩,⟨Z1104,(R Z4779 u78 78),Z1104,Z1104⟩,⟨(R u68 Z1860 68),(R Z5460 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),Z6471,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3976 u78 78) u79 79),Z7661,(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R Z4899 u78 78) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2051 u48 48),Z5678,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2941 121),Z6770,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z654,Z4141,Z654,Z654⟩,⟨Z1473,(R Z5034 u79 79),Z1473,Z1473⟩,⟨(R u112 Z2274 112),Z5868,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6928,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,Z7193,(R u65 Z34 65)⟩,⟨Z958,(R Z4694 u120 120),Z958,Z958⟩,⟨(R u65 Z1689 65),Z5234,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6256,Z2634,Z2634⟩⟩,⟨⟨Z264,Z3780,Z7413,Z264⟩,⟨Z1128,(R Z4810 u78 78),Z1128,Z1128⟩,⟨(R u117 Z1914 117),(R Z5505 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),Z6556,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4027 u78 78),Z7797,(R u106 Z476 106)⟩,⟨(R u92 Z1315 92),(R Z4925 u79 79),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5707,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3012 57),Z6801,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z670,Z4250,Z670,Z670⟩,⟨(R u32 Z1504 32),Z5057,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2328,Z5994,Z2328,Z2328⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3632,Z7253,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u92 (R u68 Z1004 68) 92),Z4725,(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1761,Z5300,Z1761,Z1761⟩,⟨Z2673,Z6314,Z2673,Z2673⟩⟩,⟨⟨Z317,Z3809,Z7457,Z317⟩,⟨Z1163,(R (R Z4845 u78 78) u120 120),Z1163,Z1163⟩,⟨Z1962,Z5553,Z1962,Z1962⟩,⟨(R u53 Z2818 53),Z6646,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4048 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1367,(R Z4955 u79 79),Z1367,Z1367⟩,⟨(R (R u106 Z2183 106) u122 122),Z5752,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u92 Z3087 92),Z6852,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z722,Z4480,Z722,Z722⟩,⟨Z1520,Z5099,Z1520,Z1520⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6054,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3415,Z7044,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3682,Z7302,(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R Z4751 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),(R Z5412 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2723 53),Z6394,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3873,Z7525,(R u4 Z352 4)⟩,⟨Z1195,(R Z4874 u78 78),Z1195,Z1195⟩,⟨(R Z2002 u47 47),(R Z5582 u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2882,Z6738,Z2882,Z2882⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R Z4090 u79 79),(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R u92 Z1430 92),(R (R Z4998 u79 79) u120 120),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u111 Z2228 111),(R Z5833 u120 120),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u64 Z3174 64),Z6905,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z859,Z4548,Z859,Z859⟩,⟨(R u32 Z1559 32),Z5142,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6122,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3465,Z7076,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,Z7168,(R u65 Z21 65)⟩,⟨Z918,Z4646,Z918,Z918⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5189 u120 120),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2585,Z6210,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3733,Z7368,(R u65 Z213 65)⟩,⟨Z1114,(R Z4783 u78 78),Z1114,Z1114⟩,⟨Z1871,Z5479,Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z6533,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3990 u78 78),Z7673,(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R Z4903 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2056 u48 48),Z5685,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6777,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z658,(R Z4173 u120 120),Z658,Z658⟩,⟨Z1481,(R Z5044 u79 79),Z1481,Z1481⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5872,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u64 (R u32 Z3279 32) 64),Z6938,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3577,Z7197,(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,Z4704,Z967,Z967⟩,⟨(R u65 Z1703 65),Z5257,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6270,Z2646,Z2646⟩⟩,⟨⟨Z277,Z3786,Z7428,Z277⟩,⟨Z1137,(R Z4815 u78 78),Z1137,Z1137⟩,⟨Z1935,Z5523,Z1935,Z1935⟩,⟨(R u117 Z2785 117),Z6578,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z500,(R Z4032 u78 78),Z500,Z500⟩,⟨Z1320,(R Z4932 u79 79),Z1320,Z1320⟩,⟨(R u121 Z2126 121),Z5722,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3026 121),Z6819,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z675,(R Z4298 u120 120),Z675,Z675⟩,⟨Z1508,Z5065,Z1508,Z1508⟩,⟨Z2348,Z6010,Z2348,Z2348⟩,⟨Z3372,Z6995,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3641,Z7260,(R u4 Z150 4)⟩,⟨(R u68 Z1012 68),Z4730,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1782,(R Z5309 u120 120),Z1782,Z1782⟩,⟨Z2692,Z6330,Z2692,Z2692⟩⟩,⟨⟨Z330,Z3829,Z7464,Z330⟩,⟨Z1172,(R Z4850 u78 78),Z1172,Z1172⟩,⟨Z1968,Z5557,Z1968,Z1968⟩,⟨(R u53 Z2822 53),Z6674,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4054 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u92 Z1372 92),(R Z4963 u79 79),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z5807 u120 120),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6872,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4498 u120 120),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1544,Z5107,Z1544,Z1544⟩,⟨(R u112 (R u111 Z2428 111) 112),Z6069,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3424,Z7053,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3688,Z7320,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z4757 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z5416,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),Z6414,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,Z7574,(R u68 Z366 68)⟩,⟨Z1209,(R Z4880 u78 78),Z1209,Z1209⟩,⟨(R u111 Z2011 111),Z5586,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2920 57),Z6744,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z602,(R (R Z4105 u79 79) u120 120),Z602,Z602⟩,⟨(R (R u92 Z1442 92) u96 96),(R Z5003 u79 79),(R (R u92 Z1442 92) u96 96),(R (R u92 Z1442 92) u96 96)⟩,⟨(R u111 Z2234 111),Z5837,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3206 u122 122) u128 128),Z6910,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z887,(R Z4608 u120 120),Z887,Z887⟩,⟨(R u32 Z1563 32),Z5159,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u112 Z2495 112),Z6138,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3471,Z7108,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z7128,(R u1 Z7 1)⟩,⟨Z897,Z4618,Z897,Z897⟩,⟨Z1569,(R Z5168 u120 120),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6162,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3696,Z7337,(R u68 Z173 68)⟩,⟨Z1090,(R (R Z4764 u78 78) u120 120),Z1090,Z1090⟩,⟨(R u4 Z1838 4),Z5428,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),Z6442,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3883,Z7612,(R u68 Z377 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4891 u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u111 Z2021 111),Z5661,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2928 57),Z6755,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z645,(R Z4113 u79 79),Z645,Z645⟩,⟨Z1447,(R Z5010 u79 79),Z1447,Z1447⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5859 u120 120),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u111 Z3254 111),Z6919,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,Z7180,(R u65 Z27 65)⟩,⟨Z938,(R Z4678 u120 120),Z938,Z938⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5214,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2607 u122 122),Z6236,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z228,Z3741,Z7384,Z228⟩,⟨Z1119,(R (R Z4795 u78 78) u120 120),Z1119,Z1119⟩,⟨(R u53 Z1891 53),Z5496,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2754 53),Z6542,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4004 u78 78),Z7744,(R u65 Z431 65)⟩,⟨Z1282,(R Z4915 u79 79),Z1282,Z1282⟩,⟨(R u112 Z2071 112),Z5699,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2953 57),Z6787,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z663,Z4185,Z663,Z663⟩,⟨Z1497,(R Z5049 u79 79),Z1497,Z1497⟩,⟨(R Z2316 u47 47),Z5966,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3325,Z6947,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3594,Z7229,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R Z4716 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1736 u42 42),Z5266,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,Z6286,Z2661,Z2661⟩⟩,⟨⟨Z296,Z3794,Z7446,Z296⟩,⟨Z1154,(R Z4824 u78 78),Z1154,Z1154⟩,⟨Z1945,Z5531,Z1945,Z1945⟩,⟨(R Z2805 u120 120),Z6606,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z515,(R Z4037 u78 78),Z515,Z515⟩,⟨Z1331,(R Z4941 u79 79),Z1331,Z1331⟩,⟨(R u106 Z2167 106),Z5740,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3037 121),Z6825,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z708,Z4362,Z708,Z708⟩,⟨(R u32 Z1513 32),Z5072,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2374 u42 42) u48 48),Z6033,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3382,Z7003,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3649,Z7293,(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R (R Z4742 u78 78) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1808,Z5338,Z1808,Z1808⟩,⟨(R Z2713 u120 120),Z6354,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3837,Z7479,(R u4 Z339 4)⟩,⟨Z1180,(R Z4856 u78 78),Z1180,Z1180⟩,⟨Z1974,Z5564,Z1974,Z1974⟩,⟨(R u117 Z2847 117),Z6716,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4068 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u92 Z1377 92),(R (R Z4975 u79 79) u120 120),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2215 u47 47),Z5814,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6886,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u32 Z766 32),Z4520,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5129,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z6086,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3452,Z7063,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,Z7135,(R u1 Z13 1)⟩,⟨Z908,(R Z4633 u120 120),Z908,Z908⟩,⟨Z1590,(R Z5179 u120 120),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6182,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3722,Z7356,(R u1 Z180 1)⟩,⟨Z1100,(R Z4768 u78 78),Z1100,Z1100⟩,⟨(R u68 Z1854 68),Z5451,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),Z6466,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z3889,Z7648,Z387⟩,⟨(R u57 Z1239 57),(R Z4896 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,Z5675,Z2033,Z2033⟩,⟨(R u121 Z2938 121),Z6764,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4120 u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1470,(R Z5027 u79 79),Z1470,Z1470⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5864 u120 120),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u64 Z3266 64),Z6924,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7186,(R u65 Z31 65)⟩,⟨Z943,Z4686,Z943,Z943⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5231 u120 120),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R Z2611 u122 122),Z6246,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z250,Z3775,Z7398,Z250⟩,⟨Z1125,(R Z4799 u78 78),Z1125,Z1125⟩,⟨(R u117 Z1907 117),Z5500,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),Z6550,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4016 u78 78),Z7757,(R Z462 u42 42)⟩,⟨(R Z1310 u28 28),(R Z4920 u79 79),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u57 Z2100 57),(R Z5704 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3003 57),Z6796,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z667,(R Z4238 u120 120),Z667,Z667⟩,⟨(R u32 Z1501 32),(R Z5054 u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2321 u47 47),Z5982,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3341,Z6972,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3617,Z7248,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),Z4721,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z1746 106),Z5289,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2668,Z6309,Z2668,Z2668⟩⟩,⟨⟨Z304,Z3805,Z7451,Z304⟩,⟨Z1160,(R Z4841 u78 78),Z1160,Z1160⟩,⟨Z1954,Z5539,Z1954,Z1954⟩,⟨(R u53 Z2809 53),Z6630,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4042 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1363 u28 28),(R Z4951 u79 79),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u106 Z2175 106),(R Z5749 u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3041 121),Z6844,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z716,(R Z4406 u120 120),Z716,Z716⟩,⟨Z1517,Z5090,Z1517,Z1517⟩,⟨(R u106 Z2379 106),Z6046,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3388,Z7032,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3677,Z7299,(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),(R (R Z4748 u78 78) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1816,Z5387,Z1816,Z1816⟩,⟨(R Z2717 u120 120),Z6370,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,Z7506,(R u4 Z346 4)⟩,⟨Z1186,(R Z4870 u78 78),Z1186,Z1186⟩,⟨Z1984,Z5579,Z1984,Z1984⟩,⟨(R u64 Z2877 64),Z6732,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4080 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1393,(R Z4993 u79 79),Z1393,Z1393⟩,⟨Z2224,(R Z5824 u120 120),Z2224,Z2224⟩,⟨(R u64 Z3171 64),Z6897,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4540 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1556 32),Z5135,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6110,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3462,Z7072,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,Z7159,(R u1 Z17 1)⟩,⟨Z915,Z4638,Z915,Z915⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5183 u120 120),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2581,Z6197,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3729,Z7363,(R u65 Z207 65)⟩,⟨Z1105,(R (R Z4780 u78 78) u120 120),Z1105,Z1105⟩,⟨(R u68 Z1862 68),Z5461,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),Z6474,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3980 u78 78),Z7663,(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z4900 u78 78) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2052 u48 48),Z5679,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2942 121),Z6773,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z655,Z4145,Z655,Z655⟩,⟨Z1476,(R Z5035 u79 79),Z1476,Z1476⟩,⟨Z2276,(R Z5869 u120 120),Z2276,Z2276⟩,⟨(R u64 (R u32 Z3273 32) 64),Z6934,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3570,Z7194,(R u4 (R u1 Z36 1) 4)⟩,⟨Z961,(R Z4696 u120 120),Z961,Z961⟩,⟨(R u65 Z1692 65),Z5249,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6260,Z2635,Z2635⟩⟩,⟨⟨Z270,Z3782,Z7417,Z270⟩,⟨Z1129,(R Z4811 u78 78),Z1129,Z1129⟩,⟨(R u117 Z1917 117),Z5506,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z6561,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4028 u78 78),Z7838,(R u106 Z482 106)⟩,⟨(R u92 Z1316 92),(R Z4926 u79 79),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5719,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3013 57),Z6802,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z671,Z4272,Z671,Z671⟩,⟨Z1505,Z5059,Z1505,Z1505⟩,⟨(R u111 Z2334 111),Z5998,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3355,Z6977,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3633,Z7257,(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),Z4726,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,(R Z5303 u120 120),Z1765,Z1765⟩,⟨Z2677,Z6318,Z2677,Z2677⟩⟩,⟨⟨Z323,Z3823,Z7459,Z323⟩,⟨Z1164,(R Z4846 u78 78),Z1164,Z1164⟩,⟨Z1963,Z5554,Z1963,Z1963⟩,⟨(R u53 Z2819 53),Z6654,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4050 u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u92 Z1368 92),(R Z4958 u79 79),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5792 u120 120),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u92 Z3088 92),Z6859,(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z726,Z4489,Z726,Z726⟩,⟨Z1531,Z5100,Z1531,Z1531⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6061,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3417,Z7047,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3683,Z7303,(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R Z4752 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),(R Z5413 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z6402,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3874,Z7526,(R u4 Z353 4)⟩,⟨(R u32 Z1197 32),(R Z4875 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2003 u47 47),(R Z5583 u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2914 57),Z6739,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4092 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u92 Z1435 92),(R Z4999 u79 79),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2230,(R Z5834 u120 120),Z2230,Z2230⟩,⟨Z3183,Z6907,Z3183,Z3183⟩⟩,⟨⟨Z877,Z4592,Z877,Z877⟩,⟨(R u32 Z1560 32),(R Z5144 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6129,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3467,Z7077,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z7173,(R u65 Z22 65)⟩,⟨Z922,Z4673,Z922,Z922⟩,⟨(R u32 Z1608 32),Z5190,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2598,Z6214,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z214 65),Z3735,Z7373,(R u65 Z214 65)⟩,⟨Z1115,(R Z4785 u78 78),Z1115,Z1115⟩,⟨(R u53 Z1874 53),(R Z5484 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),Z6534,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3994 u78 78),Z7674,(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z4904 u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2058 112),Z5693,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2947 57),Z6781,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z659,(R Z4174 u120 120),Z659,Z659⟩,⟨Z1485,(R Z5045 u79 79),Z1485,Z1485⟩,⟨(R u106 Z2282 106),Z5914,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 (R u32 Z3282 32) 64),Z6939,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3579,Z7198,(R u68 (R u65 Z62 65) 68)⟩,⟨Z968,Z4705,Z968,Z968⟩,⟨Z1706,Z5260,Z1706,Z1706⟩,⟨Z2648,Z6272,Z2648,Z2648⟩⟩,⟨⟨(R Z279 u78 78),Z3787,Z7430,(R Z279 u78 78)⟩,⟨Z1146,(R Z4817 u78 78),Z1146,Z1146⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨(R u117 Z2786 117),Z6582,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z506,(R (R Z4033 u78 78) u120 120),Z506,Z506⟩,⟨Z1322,(R (R Z4933 u79 79) u120 120),Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z5723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3027 121),Z6820,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z676,Z4306,Z676,Z676⟩,⟨Z1509,Z5067,Z1509,Z1509⟩,⟨Z2356,Z6014,Z2356,Z2356⟩,⟨Z3373,Z6997,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3642,Z7261,(R u4 Z151 4)⟩,⟨(R u92 (R u68 Z1013 68) 92),Z4732,(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1787,Z5310,Z1787,Z1787⟩,⟨Z2694,Z6334,Z2694,Z2694⟩⟩,⟨⟨(R Z332 u79 79),Z3830,Z7470,(R Z332 u79 79)⟩,⟨Z1176,(R Z4851 u78 78),Z1176,Z1176⟩,⟨Z1969,Z5558,Z1969,Z1969⟩,⟨(R u117 Z2843 117),Z6682,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4056 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u92 Z1373 92),(R Z4964 u79 79),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2189,Z5808,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6874,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z731 u47 47),Z4501,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5109,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2429 111) 112),Z6070,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3425,Z7056,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3689,Z7323,(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z4759 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),Z5417,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z6418,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3878,Z7576,(R u68 Z367 68)⟩,⟨Z1211,(R Z4881 u78 78),Z1211,Z1211⟩,⟨(R u111 Z2012 111),Z5654,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2921 57),Z6746,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z603,(R (R Z4106 u79 79) u120 120),Z603,Z603⟩,⟨(R (R u92 Z1443 92) u96 96),(R Z5004 u79 79),(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,⟨Z2235,Z5854,Z2235,Z2235⟩,⟨(R (R Z3207 u122 122) u128 128),Z6911,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z888,Z4613,Z888,Z888⟩,⟨Z1564,(R Z5161 u120 120),Z1564,Z1564⟩,⟨(R u112 Z2498 112),Z6142,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3472,Z7109,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7131,(R u1 Z8 1)⟩,⟨Z899,Z4620,Z899,Z899⟩,⟨Z1570,Z5169,Z1570,Z1570⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6170,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3718,Z7339,(R u68 Z174 68)⟩,⟨Z1093,(R Z4765 u78 78),Z1093,Z1093⟩,⟨(R u68 Z1848 68),Z5429,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),Z6453,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,Z7643,(R u68 Z378 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4893 u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u111 Z2023 111),Z5662,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2929 57),Z6757,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4114 u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1450,(R Z5011 u79 79),Z1450,Z1450⟩,⟨(R (R Z2265 u42 42) u48 48),Z5860,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u111 Z3256 111),Z6920,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z7181,(R u65 Z28 65)⟩,⟨Z940,(R Z4680 u120 120),Z940,Z940⟩,⟨(R u32 Z1620 32),(R Z5218 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2608 u122 122),Z6238,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z237,Z3749,Z7386,Z237⟩,⟨Z1122,(R Z4796 u78 78),Z1122,Z1122⟩,⟨(R u117 Z1900 117),Z5497,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),Z6545,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z436,(R Z4005 u78 78),Z7750,Z436⟩,⟨Z1288,(R (R Z4917 u79 79) u120 120),Z1288,Z1288⟩,⟨(R Z2079 u120 120),Z5700,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2955 57),Z6788,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z664,Z4206,Z664,Z664⟩,⟨Z1498,(R (R Z5051 u79 79) u120 120),Z1498,Z1498⟩,⟨(R Z2318 u47 47),Z5970,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3331,Z6953,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3595,Z7232,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R Z4717 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1738 u42 42),(R Z5281 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2665,Z6294,Z2665,Z2665⟩⟩,⟨⟨Z301,Z3797,Z7447,Z301⟩,⟨Z1155,(R Z4825 u78 78),Z1155,Z1155⟩,⟨Z1947,Z5534,Z1947,Z1947⟩,⟨Z2806,Z6610,Z2806,Z2806⟩⟩,⟨⟨Z517,(R Z4038 u78 78),Z517,Z517⟩,⟨(R Z1339 u122 122),(R Z4943 u79 79),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2169 106),Z5745,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z3038 121),Z6827,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z710,Z4366,Z710,Z710⟩,⟨(R u32 Z1514 32),(R Z5084 u120 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6034,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3384,Z7005,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3651,Z7295,(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R (R Z4743 u78 78) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,Z5354,Z1813,Z1813⟩,⟨(R Z2714 u120 120),Z6361,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3839,Z7484,(R u4 Z340 4)⟩,⟨Z1181,(R Z4857 u78 78),Z1181,Z1181⟩,⟨Z1975,Z5565,Z1975,Z1975⟩,⟨(R u117 Z2848 117),Z6722,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4074 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1378,(R Z4976 u79 79),Z1378,Z1378⟩,⟨(R u111 Z2220 111),Z5815,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6891,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z780 u48 48),Z4524,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1553,Z5130,Z1553,Z1553⟩,⟨(R u111 Z2439 111),Z6094,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3455,Z7064,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,Z7139,(R u1 Z14 1)⟩,⟨Z911,(R Z4634 u120 120),Z911,Z911⟩,⟨Z1592,Z5180,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6193,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3725,Z7357,(R u1 Z186 1)⟩,⟨Z1101,(R Z4769 u78 78),Z1101,Z1101⟩,⟨(R u68 Z1857 68),Z5452,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),Z6469,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3898 u79 79),Z7650,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z4897 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2036,(R Z5676 u120 120),Z2036,Z2036⟩,⟨(R u121 Z2939 121),Z6767,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4122,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1471,(R (R Z5032 u79 79) u120 120),Z1471,Z1471⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z5865 u120 120),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6925,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7190,(R u65 Z32 65)⟩,⟨Z954,Z4689,Z954,Z954⟩,⟨(R u32 (R Z1627 u28 28) 32),Z5232,(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,⟨Z2613,Z6253,Z2613,Z2613⟩⟩,⟨⟨Z251,Z3776,Z7405,Z251⟩,⟨Z1126,(R Z4802 u78 78),Z1126,Z1126⟩,⟨(R u117 Z1911 117),(R Z5503 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),Z6553,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4018 u78 78),Z7764,(R Z464 u42 42)⟩,⟨(R Z1311 u28 28),(R Z4922 u79 79),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u57 Z2102 57),Z5705,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),Z6798,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z668,Z4242,Z668,Z668⟩,⟨(R u32 Z1502 32),(R Z5055 u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2322 111),Z5989,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3351,Z6973,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3619,Z7250,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z4722,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z1749 106),Z5290,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2670,Z6310,Z2670,Z2670⟩⟩,⟨⟨Z306,Z3806,Z7454,Z306⟩,⟨Z1161,(R Z4843 u78 78),Z1161,Z1161⟩,⟨Z1957,Z5540,Z1957,Z1957⟩,⟨(R u53 Z2810 53),Z6634,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4044 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1364 u28 28),(R Z4952 u79 79),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 Z2177 106),Z5750,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3052,Z6846,Z3052,Z3052⟩⟩,⟨⟨Z717,Z4414,Z717,Z717⟩,⟨Z1518,Z5096,Z1518,Z1518⟩,⟨(R u106 Z2380 106),Z6050,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3390,Z7037,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3679,Z7300,(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),(R (R Z4749 u78 78) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,(R Z5393 u120 120),Z1817,Z1817⟩,⟨(R Z2718 u120 120),Z6374,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3866,Z7507,(R u4 Z347 4)⟩,⟨(R u32 Z1187 32),(R (R Z4872 u78 78) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z1998 u47 47),Z5580,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2878,Z6733,Z2878,Z2878⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4086 u79 79),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R u92 Z1424 92),(R Z4994 u79 79),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2225,(R Z5828 u120 120),Z2225,Z2225⟩,⟨(R u64 Z3172 64),Z6901,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4545,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1557 32),Z5136,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6114,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3463,Z7073,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z7161,(R u1 Z18 1)⟩,⟨Z916,Z4641,Z916,Z916⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5187 u120 120),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2582,Z6202,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3730,Z7364,(R u65 Z208 65)⟩,⟨Z1110,(R Z4781 u78 78),Z1110,Z1110⟩,⟨(R u68 Z1863 68),Z5462,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),Z6478,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3982 u78 78),Z7667,(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z4901 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2054 u48 48),(R Z5683 u120 120),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2943 121),Z6774,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z656,Z4165,Z656,Z656⟩,⟨Z1478,(R Z5042 u79 79),Z1478,Z1478⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z5870 u120 120),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u64 Z3275 64),Z6936,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3574,Z7195,(R u4 (R u1 Z37 1) 4)⟩,⟨Z964,Z4701,Z964,Z964⟩,⟨(R u65 Z1698 65),(R Z5254 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6262,Z2639,Z2639⟩⟩,⟨⟨(R Z275 u78 78),Z3783,Z7424,(R Z275 u78 78)⟩,⟨Z1134,(R Z4812 u78 78),Z1134,Z1134⟩,⟨Z1919,Z5507,Z1919,Z1919⟩,⟨(R u53 Z2763 53),Z6562,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4029 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 Z1317 92),(R Z4928 u79 79),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5720,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3014 57),Z6812,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z672,Z4293,Z672,Z672⟩,⟨Z1506,Z5061,Z1506,Z1506⟩,⟨(R u111 Z2336 111),Z6002,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3357,Z6978,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3635,Z7258,(R u4 Z148 4)⟩,⟨(R u68 Z1008 68),Z4728,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1770,(R Z5307 u120 120),Z1770,Z1770⟩,⟨Z2689,Z6322,Z2689,Z2689⟩⟩,⟨⟨(R Z328 u79 79),Z3827,Z7462,(R Z328 u79 79)⟩,⟨Z1165,(R Z4847 u78 78),Z1165,Z1165⟩,⟨Z1965,(R Z5555 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2820 53),Z6658,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z546,(R Z4052 u79 79),Z546,Z546⟩,⟨(R u92 Z1369 92),(R Z4960 u79 79),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5794,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u92 Z3098 92),Z6865,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z728 u47 47),Z4493,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1533,Z5103,Z1533,Z1533⟩,⟨(R u112 Z2388 112),Z6062,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3420,Z7048,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,Z7305,(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R Z4754 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),(R Z5414 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z6409,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,Z7535,(R u68 Z361 68)⟩,⟨(R u32 Z1200 32),(R Z4877 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u111 Z2008 111),Z5584,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2917 57),Z6742,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R Z4101 u79 79),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R u92 Z1436 92),(R Z5000 u79 79),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u111 Z2232 111),Z5835,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3204,Z6908,Z3204,Z3204⟩⟩,⟨⟨Z882,(R Z4605 u120 120),Z882,Z882⟩,⟨(R u32 Z1561 32),Z5145,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6130,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3469,Z7078,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,Z7176,(R u65 Z23 65)⟩,⟨Z924,Z4674,Z924,Z924⟩,⟨(R u32 Z1609 32),Z5191,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2599,Z6218,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z218 65),Z3737,Z7377,(R u65 Z218 65)⟩,⟨Z1116,(R Z4787 u78 78),Z1116,Z1116⟩,⟨(R u53 Z1879 53),Z5486,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z6537,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3996 u78 78),Z7683,(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z4907 u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2061 112),(R Z5694 u120 120),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2948 57),Z6783,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z660,Z4177,Z660,Z660⟩,⟨Z1487,(R Z5046 u79 79),Z1487,Z1487⟩,⟨(R u112 Z2285 112),Z5954,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u64 (R Z3285 u48 48) 64),Z6940,(R u64 (R Z3285 u48 48) 64),(R u64 (R Z3285 u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3589,Z7200,(R u68 (R u65 Z63 65) 68)⟩,⟨Z969,(R Z4713 u120 120),Z969,Z969⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨Z2649,Z6274,Z2649,Z2649⟩⟩,⟨⟨(R Z280 u78 78),Z3789,Z7432,(R Z280 u78 78)⟩,⟨Z1150,(R Z4821 u78 78),Z1150,Z1150⟩,⟨Z1939,(R Z5528 u120 120),Z1939,Z1939⟩,⟨(R u117 Z2787 117),Z6586,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z509,(R (R Z4034 u78 78) u120 120),Z509,Z509⟩,⟨(R u92 Z1325 92),(R Z4935 u79 79),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u106 Z2163 106),(R Z5728 u120 120),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z3028 121),Z6821,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z677,Z4310,Z677,Z677⟩,⟨Z1510,(R Z5069 u120 120),Z1510,Z1510⟩,⟨Z2357,Z6016,Z2357,Z2357⟩,⟨Z3375,Z6999,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,Z7263,(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R (R Z4737 u78 78) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1788,Z5312,Z1788,Z1788⟩,⟨Z2700,Z6336,Z2700,Z2700⟩⟩,⟨⟨(R Z333 u79 79),Z3832,Z7474,(R Z333 u79 79)⟩,⟨Z1177,(R Z4853 u78 78),Z1177,Z1177⟩,⟨Z1971,Z5561,Z1971,Z1971⟩,⟨(R u117 Z2844 117),Z6694,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4062 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u92 Z1374 92),(R Z4965 u79 79),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2191,(R Z5811 u120 120),Z2191,Z2191⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6879,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,Z4502,Z758,Z758⟩,⟨(R (R Z1549 u78 78) u96 96),Z5110,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),Z6074,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3427,Z7058,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3690,Z7328,(R u68 Z170 68)⟩,⟨Z1076,(R Z4760 u78 78),Z1076,Z1076⟩,⟨(R u4 Z1834 4),Z5423,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),Z6422,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,Z7593,(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),(R Z4882 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2014 111),Z5655,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2922 57),Z6748,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z609,(R (R Z4108 u79 79) u120 120),Z609,Z609⟩,⟨(R u92 Z1444 92),(R Z5007 u79 79),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2239,Z5855,Z2239,Z2239⟩,⟨(R Z3208 u128 128),Z6913,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z889,Z4614,Z889,Z889⟩,⟨Z1565,Z5162,Z1565,Z1565⟩,⟨(R (R u112 Z2506 112) u128 128),Z6146,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3475,Z7112,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3495,Z7132,(R u1 Z11 1)⟩,⟨Z901,Z4629,Z901,Z901⟩,⟨Z1572,Z5171,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6174,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z175,Z3719,Z7341,Z175⟩,⟨Z1097,(R Z4766 u78 78),Z1097,Z1097⟩,⟨(R u68 Z1851 68),Z5430,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),Z6454,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3885,Z7646,(R u68 Z379 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4894 u78 78) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2026,Z5672,Z2026,Z2026⟩,⟨(R u121 Z2936 121),Z6758,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4116 u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1458,(R Z5023 u79 79),Z1458,Z1458⟩,⟨(R Z2266 u42 42),Z5862,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u111 Z3257 111),Z6922,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,Z7182,(R u65 Z29 65)⟩,⟨Z941,Z4681,Z941,Z941⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5220,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2609,Z6242,Z2609,Z2609⟩⟩,⟨⟨Z248,Z3756,Z7388,Z248⟩,⟨Z1123,(R Z4797 u78 78),Z1123,Z1123⟩,⟨(R u117 Z1903 117),Z5498,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),Z6546,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z440,(R Z4006 u78 78),Z7752,Z440⟩,⟨Z1305,(R Z4918 u79 79),Z1305,Z1305⟩,⟨Z2083,(R Z5702 u120 120),Z2083,Z2083⟩,⟨Z2999,Z6789,Z2999,Z2999⟩⟩,⟨⟨Z665,Z4222,Z665,Z665⟩,⟨Z1499,(R (R Z5052 u79 79) u120 120),Z1499,Z1499⟩,⟨(R Z2319 u47 47),Z5974,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3337,Z6959,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3596,Z7234,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R Z4718 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z1743 106),Z5283,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2666,Z6298,Z2666,Z2666⟩⟩,⟨⟨Z302,Z3801,Z7448,Z302⟩,⟨Z1157,(R Z4838 u78 78),Z1157,Z1157⟩,⟨Z1948,Z5537,Z1948,Z1948⟩,⟨(R u53 Z2807 53),Z6614,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z518,(R Z4039 u78 78),Z518,Z518⟩,⟨Z1341,(R Z4944 u79 79),Z1341,Z1341⟩,⟨(R u106 Z2171 106),(R Z5747 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3039 121),Z6842,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z711,Z4386,Z711,Z711⟩,⟨(R u32 Z1515 32),Z5085,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2376 112),Z6038,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,Z7007,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3671,Z7297,(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R (R Z4746 u78 78) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,Z5360,Z1814,Z1814⟩,⟨(R Z2715 u120 120),Z6362,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3841,Z7502,(R u4 Z341 4)⟩,⟨Z1182,(R Z4858 u78 78),Z1182,Z1182⟩,⟨Z1976,Z5574,Z1976,Z1976⟩,⟨Z2871,Z6725,Z2871,Z2871⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),(R Z4076 u79 79),(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨Z1379,(R Z4977 u79 79),Z1379,Z1379⟩,⟨(R u111 Z2221 111),Z5816,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6892,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4529,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1554 32),Z5132,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2444 111),Z6102,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3456,Z7066,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,Z7141,(R u1 Z15 1)⟩,⟨Z913,(R Z4636 u120 120),Z913,Z913⟩,⟨Z1594,Z5181,Z1594,Z1594⟩,⟨Z2560,Z6194,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3726,Z7358,(R u65 Z202 65)⟩,⟨Z1102,(R Z4778 u78 78),Z1102,Z1102⟩,⟨(R u68 Z1859 68),Z5453,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),Z6470,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3974 u78 78) u79 79),Z7656,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z4898 u78 78) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2040,Z5677,Z2040,Z2040⟩,⟨(R u121 Z2940 121),Z6769,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z653,Z4124,Z653,Z653⟩,⟨Z1472,(R Z5033 u79 79),Z1472,Z1472⟩,⟨(R u106 Z2271 106),Z5866,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 Z3269 64),Z6926,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7192,(R u65 Z33 65)⟩,⟨Z956,(R Z4693 u120 120),Z956,Z956⟩,⟨(R u1 Z1663 1),Z5233,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6254,Z2623,Z2623⟩⟩,⟨⟨Z254,Z3778,Z7407,Z254⟩,⟨Z1127,(R (R Z4809 u78 78) u120 120),Z1127,Z1127⟩,⟨(R u117 Z1913 117),(R Z5504 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z6554,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4020 u78 78),Z7785,(R Z465 u42 42)⟩,⟨Z1313,(R Z4923 u79 79),Z1313,Z1313⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5706,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3011 57),Z6800,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z669,Z4246,Z669,Z669⟩,⟨(R u32 Z1503 32),(R Z5056 u79 79),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 Z2325 111),Z5990,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3352,Z6975,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3620,Z7251,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z4724,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1755 106),(R Z5299 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2671,Z6312,Z2671,Z2671⟩⟩,⟨⟨Z310,Z3808,Z7455,Z310⟩,⟨Z1162,(R Z4844 u78 78),Z1162,Z1162⟩,⟨Z1961,Z5551,Z1961,Z1961⟩,⟨(R u53 Z2817 53),Z6638,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z543,(R Z4046 u78 78),Z543,Z543⟩,⟨(R Z1366 u28 28),(R Z4954 u79 79),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u106 Z2180 106),Z5751,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u64 Z3069 64),Z6850,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z719,Z4477,Z719,Z719⟩,⟨Z1519,(R Z5098 u120 120),Z1519,Z1519⟩,⟨Z2382,Z6053,Z2382,Z2382⟩,⟨Z3413,Z7038,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3680,Z7301,(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),(R (R Z4750 u78 78) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,Z5394,Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z6382,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3868,Z7523,(R u4 Z351 4)⟩,⟨(R u32 Z1191 32),(R Z4873 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2001 u47 47),(R Z5581 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u64 Z2879 64),Z6736,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4088 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u92 Z1429 92),(R Z4997 u79 79),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u111 Z2226 111),(R Z5832 u120 120),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u64 Z3173 64),Z6902,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4546,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1558 32),Z5137,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z6118,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3464,Z7074,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z7163,(R u65 Z20 65)⟩,⟨Z917,Z4644,Z917,Z917⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5188 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2583,Z6206,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z212 65),Z3732,Z7366,(R u65 Z212 65)⟩,⟨Z1113,(R Z4782 u78 78),Z1113,Z1113⟩,⟨(R u68 Z1864 68),(R Z5477 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z6486,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3984 u78 78),Z7669,(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z4902 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2055 u48 48),Z5684,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2944 121),Z6775,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z657,Z4169,Z657,Z657⟩,⟨Z1479,(R (R Z5043 u79 79) u120 120),Z1479,Z1479⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z5871 u120 120),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6937,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,Z7196,(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,Z4702,Z966,Z966⟩,⟨(R u65 Z1700 65),Z5255,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z6266,Z2645,Z2645⟩⟩,⟨⟨(R Z276 u78 78),Z3784,Z7425,(R Z276 u78 78)⟩,⟨Z1135,(R Z4814 u78 78),Z1135,Z1135⟩,⟨Z1924,Z5508,Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z6570,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,(R Z4031 u78 78),Z493,Z493⟩,⟨Z1319,(R Z4929 u79 79),Z1319,Z1319⟩,⟨(R u121 Z2121 121),(R Z5721 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3015 57),Z6814,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z673,(R Z4297 u120 120),Z673,Z673⟩,⟨Z1507,Z5064,Z1507,Z1507⟩,⟨Z2346,Z6006,Z2346,Z2346⟩,⟨Z3359,Z6980,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3639,Z7259,(R u4 Z149 4)⟩,⟨(R u92 (R u68 Z1010 68) 92),Z4729,(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1773,(R Z5308 u120 120),Z1773,Z1773⟩,⟨Z2691,Z6326,Z2691,Z2691⟩⟩,⟨⟨(R Z329 u79 79),Z3828,Z7463,(R Z329 u79 79)⟩,⟨Z1166,(R Z4848 u78 78),Z1166,Z1166⟩,⟨Z1966,Z5556,Z1966,Z1966⟩,⟨(R u53 Z2821 53),Z6666,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4053 u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u92 Z1370 92),(R (R Z4962 u79 79) u120 120),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R u106 Z2187 106) u122 122),Z5804,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R Z3099 u122 122) u128 128),Z6870,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4497 u120 120),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1535,Z5106,Z1535,Z1535⟩,⟨(R u106 Z2391 106),Z6066,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3422,Z7049,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3686,Z7316,(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R Z4756 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),Z5415,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z6410,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,Z7571,(R u68 Z365 68)⟩,⟨Z1205,(R (R Z4879 u78 78) u120 120),Z1205,Z1205⟩,⟨Z2010,Z5585,Z2010,Z2010⟩,⟨(R u57 Z2918 57),Z6743,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z599,(R Z4104 u79 79),Z599,Z599⟩,⟨(R (R u92 Z1441 92) u96 96),(R Z5001 u79 79),(R (R u92 Z1441 92) u96 96),(R (R u92 Z1441 92) u96 96)⟩,⟨(R u111 Z2233 111),Z5836,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R Z3205 u122 122) u128 128),Z6909,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z885,(R Z4606 u120 120),Z885,Z885⟩,⟨(R u32 Z1562 32),Z5146,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2491 112),Z6134,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3470,Z7080,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,Z7178,(R u65 Z24 65)⟩,⟨Z930,Z4676,Z930,Z930⟩,⟨(R u32 Z1614 32),Z5192,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2602,Z6226,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z219 65),Z3738,Z7379,(R u65 Z219 65)⟩,⟨Z1117,(R Z4793 u78 78),Z1117,Z1117⟩,⟨(R u53 Z1885 53),Z5487,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),Z6538,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4001 u78 78),Z7737,(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z4909 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2065 112),Z5695,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2950 57),Z6784,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z661,Z4178,Z661,Z661⟩,⟨Z1495,(R (R Z5047 u79 79) u120 120),Z1495,Z1495⟩,⟨Z2295,Z5958,Z2295,Z2295⟩,⟨Z3317,Z6942,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3591,Z7206,(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z4714 u120 120),Z970,Z970⟩,⟨(R Z1734 u42 42),(R Z5264 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,Z6278,Z2658,Z2658⟩⟩,⟨⟨Z281,Z3791,Z7444,Z281⟩,⟨Z1151,(R (R Z4822 u78 78) u120 120),Z1151,Z1151⟩,⟨Z1942,Z5529,Z1942,Z1942⟩,⟨(R u117 Z2788 117),Z6594,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z512,(R (R Z4035 u78 78) u120 120),Z512,Z512⟩,⟨(R u92 Z1326 92),(R Z4936 u79 79),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u106 Z2164 106),Z5729,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3029 121),Z6823,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z706,Z4314,Z706,Z706⟩,⟨(R u32 Z1511 32),Z5070,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2358,Z6022,Z2358,Z2358⟩,⟨Z3376,Z7001,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3645,Z7279,(R u4 Z154 4)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R Z4739 u78 78) u79 79),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1789,(R Z5323 u120 120),Z1789,Z1789⟩,⟨Z2706,Z6342,Z2706,Z2706⟩⟩,⟨⟨Z334,Z3833,Z7475,Z334⟩,⟨Z1178,(R Z4854 u78 78),Z1178,Z1178⟩,⟨Z1972,(R Z5562 u120 120),Z1972,Z1972⟩,⟨(R u117 Z2845 117),Z6713,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4064 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u92 Z1375 92),(R Z4967 u79 79),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2198,(R Z5812 u120 120),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6884,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 Z761 32),Z4506,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5111 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6078,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3430,Z7059,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3691,Z7333,(R u68 Z171 68)⟩,⟨Z1087,(R Z4762 u78 78),Z1087,Z1087⟩,⟨(R u4 Z1836 4),Z5425,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),Z6426,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,Z7598,(R u68 Z372 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z4889 u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u111 Z2018 111),(R Z5659 u120 120),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2926 57),Z6749,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z615,(R Z4110 u79 79),Z615,Z615⟩,⟨(R (R u92 Z1445 92) u96 96),(R (R Z5008 u79 79) u120 120),(R (R u92 Z1445 92) u96 96),(R (R u92 Z1445 92) u96 96)⟩,⟨Z2242,(R Z5857 u120 120),Z2242,Z2242⟩,⟨Z3211,Z6915,Z3211,Z3211⟩⟩,⟨⟨Z892,Z4615,Z892,Z892⟩,⟨Z1566,Z5163,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6150,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,Z7114,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31495 ok31495)
