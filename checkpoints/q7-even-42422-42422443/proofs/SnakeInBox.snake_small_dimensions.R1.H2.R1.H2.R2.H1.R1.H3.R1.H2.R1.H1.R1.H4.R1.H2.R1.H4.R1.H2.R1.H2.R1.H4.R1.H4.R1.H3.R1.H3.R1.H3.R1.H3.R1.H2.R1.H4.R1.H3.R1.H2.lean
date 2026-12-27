import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s28341 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539287) (lf 7969930296323065118788) (lf 155653)) (node (lf 3825606697) (lf 1135007169977679926) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301325) (lf 1022418280818081818) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307766132901) (lf 8191029990041315360788) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1646761) (lf 819749699107340332) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 1135009369001230394) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1022439174357893188) (lf 14698569875) (lf 14698569875)) (node (lf 15906676909) (lf 8191048005539336503318) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 1144027564110495822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916399583387) (lf 1035945568885194836) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 6125039685380314759180) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147497) (lf 999883785980215322) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478164998019837231116) (lf 9371765739143089799212) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1630279) (lf 1022399588180606988) (lf 1630279) (lf 1630279)) (node (lf 69825364418639) (lf 7231799294908138962958) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 8191291205416773091360) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3490145) (lf 8560289170271767347292) (lf 1204363)) (node (lf 11611234443) (lf 1026920778652483638) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 1022408385615937568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1108013067185963206) (lf 7010483405318030360596) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 5167751181) (lf 1026920779524898870) (lf 5167751181) (lf 5167751181)) (node (lf 1098979476094877844) (lf 8412679180088710447180) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 103367511432038939215151174) (lf 1130525567025397852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 990874387568001046) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 139647037456468) (lf 5972893717) (lf 5972893717)) (node (lf 1548461) (lf 1144039658134208596) (lf 1548461) (lf 1548461)) (node (lf 9224362949183415074970) (lf 846753699786522636) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8389369917) (lf 8191210137324945391642) (lf 8389369917) (lf 8389369917))) (node (node (lf 6375858203) (lf 9371873825534146887724) (lf 6375858203) (lf 6375858203)) (node (lf 5436416071) (lf 1022439170599796748) (lf 5436416071) (lf 5436416071)) (node (lf 1144037465621479630) (lf 8117261024846317568014) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424567) (lf 8560280132286187012132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 122887) (lf 3285391) (lf 122887) (lf 122887)) (node (lf 130303739076749) (lf 8486430117691059191866) (lf 130303739076749) (lf 130303739076749)) (node (lf 999912930287337614) (lf 1022438072698765348) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 893027) (lf 7010609506107596963860) (lf 893027) (lf 893027))) (node (node (lf 2214731789) (lf 1135009369605242938) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 1135019264605880396) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 666609713886167052) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056403) (lf 8191210135125922136086) (lf 2056403) (lf 2056403))) (node (node (lf 483355) (lf 1144034161046044762) (lf 483355) (lf 483355)) (node (lf 140200551866551) (lf 9371981935014948159574) (lf 140200551866551) (lf 140200551866551)) (node (lf 68725987057741) (lf 8191201122429109239820) (lf 68725987057741) (lf 68725987057741)) (node (lf 8523849849) (lf 828750296124882976) (lf 8523849849) (lf 8523849849))) (node (node (lf 2885984291) (lf 8412724198492798189612) (lf 2885984291) (lf 2885984291)) (node (lf 14564335817) (lf 124804502257684) (lf 14564335817) (lf 14564335817)) (node (lf 53332287299617) (lf 1044913185855242254) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 8117414170323392626744) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 1369121227708629008) (lf 8486484160886587736122) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101206733) (lf 1022435875017654328) (lf 15101206733) (lf 15101206733)) (node (lf 2056363) (lf 8191291198819703324692) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 1144026464598868044) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750265880) (lf 981897976518230094) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526426865737) (lf 7010438364923710062604) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523817079) (lf 7010483408616565243930) (lf 8523817079) (lf 8523817079))) (node (node (lf 6241345557) (lf 1135033558995271782) (lf 6241345557) (lf 6241345557)) (node (lf 14161600707) (lf 9371972933313251541088) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 8560280119092047478796) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 8117414157129253093408) (lf 3293449) (lf 3293449))) (node (node (lf 11342766243) (lf 837769594302578742) (lf 11342766243) (lf 11342766243)) (node (lf 44535388921925) (lf 1022424877619511318) (lf 44535388921925) (lf 44535388921925)) (node (lf 1013431976714764448) (lf 8117459183229922230286) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490127) (lf 7969876248729490063420) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 286727) (lf 3293529) (lf 8191345268403510935620) (lf 286727)) (node (lf 12416524455) (lf 963870383869182006) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132676) (lf 1022421579353014298) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9003074085041039229092) (lf 6789095454835348815892) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476770955) (lf 1135001672419213317) (lf 11476770955) (lf 11476770955)) (node (lf 12685041813) (lf 7896134317226884448332) (lf 12685041813) (lf 12685041813)) (node (lf 51133264076821) (lf 1022438074980466758) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523735143) (lf 7010483406417541988374) (lf 8523735143) (lf 8523735143))) (node (node (lf 819738705199775878) (lf 123151745449989) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224218816401005428890) (lf 1008926169741606996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825607806998102042) (lf 7010483400919983849484) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8120901689) (lf 7969822186842263846938) (lf 8120901689) (lf 8120901689))) (node (node (lf 6375612443) (lf 8486340038001930223660) (lf 6375612443) (lf 6375612443)) (node (lf 127008023060679) (lf 1130491476795719692) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025195735) (lf 8117243010447808053262) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309861) (lf 8560280130087163756576) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 9371981917422762115126) (lf 12550758563) (lf 12550758563)) (node (lf 114912858300559) (lf 1022420480244023328) (lf 114912858300559) (lf 114912858300559)) (node (lf 1908841) (lf 7969714097152671875092) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 1135007170581987382) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638441930803) (lf 9371909871923351961676) (lf 34638441930803) (lf 34638441930803)) (node (lf 103367511432038389123694614) (lf 5534662810227242549260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 679987) (lf 7305739397988488773654) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 1035945571099918422) (lf 10268893333) (lf 10268893333)) (node (lf 4228341815) (lf 139646433427540) (lf 4228341815) (lf 4228341815)) (node (lf 53332555817037) (lf 972854491231944716) (lf 53332555817037) (lf 53332555817037)) (node (lf 1139548161054572732) (lf 7969930273233320935450) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6375858191) (lf 94566053740588) (lf 6375858191) (lf 6375858191)) (node (lf 5973286981) (lf 1130488178395004942) (lf 5973286981) (lf 5973286981)) (node (lf 6510338141) (lf 6936696425724523053070) (lf 6510338141) (lf 6510338141)) (node (lf 3227961) (lf 855787287454646320) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1171591) (lf 3424627) (lf 1171591) (lf 1171591)) (node (lf 1062952877763674252) (lf 981886979388637242) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396644407632502259728) (lf 1022424878693253158) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 909355) (lf 8117414150532183326740) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 927853682350473292) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 1008919572671791182) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 7231790286609372577804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 8191246163922941165590) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 123154362990688) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819341473) (lf 1008926171352268890) (lf 12819341473) (lf 12819341473)) (node (lf 6241820749) (lf 8191210129628363997196) (lf 6241820749) (lf 6241820749)) (node (lf 211114689265760) (lf 990879885126139936) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 8338730055520019054755) (lf 8486529189186280128556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 1022425976996937748) (lf 5302231115) (lf 5302231115)) (node (lf 123710025212121) (lf 8117414147233648443406) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162439) (lf 8117450199120411656248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 1369121227708629008) (lf 8412724206189379584058) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8265082710607389065360) (lf 1022438074309378108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389501029) (lf 8560280123490093989908) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 963883579015348302) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 9298167932724164952142) (lf 12416639129) (lf 12416639129)) (node (lf 103972048137830297584074776) (lf 8191029985643268849676) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800679) (lf 7969714100451206758426) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214764557) (lf 138547525812344) (lf 2214764557) (lf 2214764557)) (node (lf 55530505183301) (lf 1135030259722158176) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690001999) (lf 6936642382528994508814) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277077) (lf 7305793446681575456800) (lf 3277077) (lf 3277077))) (node (node (lf 127005875314855) (lf 8265060179407863906358) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458639373) (lf 1022435872735952918) (lf 51132458639373) (lf 51132458639373)) (node (lf 827491) (lf 8117540248023215046670) (lf 827491) (lf 827491)) (node (lf 3293521) (lf 8191246184813662093372) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 8191327255104513048646) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 981884782378696758) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 1130517866014703642) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 57731273252903) (lf 7674539170375017906196) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 1144008872278605868) (lf 13624270987) (lf 13624270987)) (node (lf 12416491669) (lf 1008918473160163404) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632852) (lf 1022438075651555408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15839592656) (lf 7969714098252183502870) (lf 15839592656) (lf 15839592656))) (node (node (lf 963870385950048390) (lf 125353386082388) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860077) (lf 1144034160575987796) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733439179) (lf 8117288045344570212364) (lf 121510733439179) (lf 121510733439179)) (node (lf 1040507) (lf 7010609509406131847194) (lf 1040507) (lf 1040507))) (node (node (lf 4228128783) (lf 7896125292435443646508) (lf 4228128783) (lf 4228128783)) (node (lf 127008023109831) (lf 846753702403866636) (lf 127008023109831) (lf 127008023109831)) (node (lf 140202833862871) (lf 693632411162066958) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375405) (lf 8117396144929766834212) (lf 3375405) (lf 3375405)))) (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 7896125300132025040954) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439695047) (lf 1022431475360464928) (lf 122609439695047) (lf 122609439695047)) (node (lf 13282196222757367775272) (lf 8117315071340380995604) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13892722831) (lf 927843786745823290) (lf 13892722831) (lf 13892722831)) (node (lf 34638307680295) (lf 9371927886321861476428) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653084887) (lf 7010402336126691033100) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007267) (lf 7010609507207108591638) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 1135024762902249558) (lf 10805780629) (lf 10805780629)) (node (lf 1432213954964701238) (lf 9298140915524447191126) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 68725718605909) (lf 7969822179145682452492) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523735135) (lf 8191327230915257237530) (lf 8523735135) (lf 8523735135))) (node (node (lf 1318945) (lf 8265105209906579554348) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 1022424877082640398) (lf 7047159881) (lf 7047159881)) (node (lf 6510338081) (lf 7674566188674247294990) (lf 6510338081) (lf 6510338081)) (node (lf 3359035) (lf 936856480001851440) (lf 3359035) (lf 3359035)))) (node (node (node (lf 139271) (lf 3375481) (lf 139271) (lf 139271)) (node (lf 11476983951) (lf 102262635135034) (lf 11476983951) (lf 11476983951)) (node (lf 14027448525) (lf 124807723647024) (lf 14027448525) (lf 14027448525)) (node (lf 109412288176133264657432618) (lf 8117423157731438084116) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940559) (lf 1008918475777507404) (lf 14026940559) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 1135020364117213262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 8117234002149041668108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131109) (lf 8191345243114743496726) (lf 8121131109) (lf 8121131109))) (node (node (lf 119859250946186) (lf 1144037459715145824) (lf 119859250946186) (lf 119859250946186)) (node (lf 104466222612640) (lf 9298185953719744233562) (lf 104466222612640) (lf 104466222612640)) (node (lf 139103322218715) (lf 8117459182130410602508) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293443) (lf 7231952427191074488352) (lf 3293443) (lf 3293443))) (node (node (lf 15369281699) (lf 9298194935630231552044) (lf 15369281699) (lf 15369281699)) (node (lf 13893214411) (lf 1022439171136667668) (lf 13893214411) (lf 13893214411)) (node (lf 123710025179297) (lf 8117423154432903200782) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342663) (lf 8117504242315940200504) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 3959840787) (lf 9371954898024021098554) (lf 3959840787) (lf 3959840787)) (node (lf 5704933443) (lf 1022435875420307518) (lf 5704933443) (lf 5704933443)) (node (lf 8389500973) (lf 6789095455934860443670) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 1008919575289135182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399027) (lf 1035941172046774350) (lf 34638710399027) (lf 34638710399027)) (node (lf 123159866687688) (lf 6789095450437302304780) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986667575) (lf 8117306067439661121562) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241394701) (lf 1144052852743716988) (lf 6241394701) (lf 6241394701)) (node (lf 97926681079912863791333380) (lf 1135032458745413732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338127) (lf 8117234003248553295886) (lf 6510338127) (lf 6510338127)) (node (lf 3326231) (lf 8560172043696106668064) (lf 3326231) (lf 3326231))) (node (node (lf 8486322021408760414342) (lf 8043708257722201391158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939107644646129676) (lf 1022439171270885398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859779) (lf 8560289127390813863950) (lf 1859779) (lf 1859779)) (node (lf 3424597) (lf 8117540273311982485564) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 8191327260602071187536) (lf 1597573)) (node (lf 3959775243) (lf 8486511180285328752694) (lf 3959775243) (lf 3959775243)) (node (lf 61028331806791) (lf 1130525562596212762) (lf 61028331806791) (lf 61028331806791)) (node (lf 135805324288199) (lf 6125039689778361270292) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 100064484294710) (lf 1155085) (lf 1155085)) (node (lf 16443220133) (lf 1135019264605585484) (lf 16443220133) (lf 16443220133)) (node (lf 52232775721031) (lf 1022438076188426328) (lf 52232775721031) (lf 52232775721031)) (node (lf 1900752) (lf 8117306065240637866006) (lf 1900752) (lf 1900752))) (node (node (lf 3825410071) (lf 138546787287045) (lf 3825410071) (lf 3825410071)) (node (lf 12685107373) (lf 1135030259721961556) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 7231862344203410636812) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089211) (lf 8191201130125690634266) (lf 2089211) (lf 2089211))) (node (node (lf 4228079639) (lf 9371864818334892130348) (lf 4228079639) (lf 4228079639)) (node (lf 8486466157489772093574) (lf 1022425976460066828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140202699612367) (lf 7231817309306648477710) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260721) (lf 8117423166527531106340) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1220741) (lf 3309929) (lf 1220741) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 9298077849736501100602) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 999913480378728646) (lf 1022439171941974048) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 15638241481) (lf 7010591491709087449108) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 1026922978548154426) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 1026932873280389196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 5682263784414951669772) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 8191201127926667378710) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 1008926172358901850) (lf 14563942553) (lf 14563942553)) (node (lf 1564855) (lf 9298167937122211463254) (lf 1564855) (lf 1564855)) (node (lf 8389369947) (lf 7231970430594467725324) (lf 8389369947) (lf 8389369947)) (node (lf 140204511772894) (lf 738678303040503840) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 15100813465) (lf 8412697176895033917484) (lf 15100813465) (lf 15100813465)) (node (lf 15638012103) (lf 1130525561790906382) (lf 15638012103) (lf 15638012103)) (node (lf 6510321745) (lf 8560009904213916385294) (lf 6510321745) (lf 6510321745)) (node (lf 3506491) (lf 972891874627551280) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3473785) (lf 204817) (lf 204817)) (node (lf 11409866894) (lf 8486466146488078221370) (lf 11409866894) (lf 11409866894)) (node (lf 123709085573265) (lf 124809334456368) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941675) (lf 7969885233938512265236) (lf 1941675) (lf 1941675))) (node (node (lf 936836693155233932) (lf 1135019265209892940) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279136297) (lf 963883578008715342) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882133) (lf 5903633720499123699724) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 6125039693076896153626) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093911067) (lf 1135032459349426276) (lf 4093911067) (lf 4093911067)) (node (lf 4765294659) (lf 1144034160576233562) (lf 4765294659) (lf 4765294659)) (node (lf 138553499295962) (lf 8117540246923703418892) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178761) (lf 7010609512704666730528) (lf 3178761) (lf 3178761))) (node (node (lf 8412490009117514285188) (lf 9372080991117006307372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893197963) (lf 1022405086409916438) (lf 13893197963) (lf 13893197963)) (node (lf 123709890896033) (lf 8117450176030667472910) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457357) (lf 8560280143281303289912) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 1466515) (lf 9371972912422530613306) (lf 1466515) (lf 1466515)) (node (lf 14698602707) (lf 1022425980218163268) (lf 14698602707) (lf 14698602707)) (node (lf 1941709) (lf 7305604289999667413014) (lf 1941709) (lf 1941709))) (node (node (lf 10268876947) (lf 113258758340686) (lf 10268876947) (lf 10268876947)) (node (lf 94905178115550791936065562) (lf 9372081009808703979598) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627905540248) (lf 7674539165976971395084) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 846761396367917082) (lf 16577781975) (lf 16577781975))) (node (node (lf 6241624085) (lf 8264961094718503436332) (lf 6241624085) (lf 6241624085)) (node (lf 8412634141899923931268) (lf 9372081023002843512934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087639) (lf 675618012652552206) (lf 6376087639) (lf 6376087639)) (node (lf 3440927) (lf 8191246169420499304480) (lf 3440927) (lf 3440927))) (node (node (lf 3825541159) (lf 9371873831031705026614) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301381) (lf 1130491477735243802) (lf 121510062301381) (lf 121510062301381)) (node (lf 107598678076773038304280644) (lf 7010438369321756573716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408215) (lf 7969885257028256448574) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 8117504248913009967172) (lf 286725)) (node (lf 7046832169) (lf 1144014369366638646) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 1130504671874973722) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474179749) (lf 5903651739295679725588) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793767374980) (lf 1008900883591462956) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12685090995) (lf 1144016568390189114) (lf 12685090995) (lf 12685090995)) (node (lf 48933972369429) (lf 1044959921273897028) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980484301) (lf 720658406972850198) (lf 16980484301) (lf 16980484301))) (node (node (lf 118207768879251) (lf 117656670355540) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911211163) (lf 117655797940308) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961242) (lf 720652909414711308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131113) (lf 6936804518712649908250) (lf 8121131113) (lf 8121131113))) (node (node (lf 2214813719) (lf 8043618180232095678508) (lf 2214813719) (lf 2214813719)) (node (lf 56630687948871) (lf 1022401787203895308) (lf 56630687948871) (lf 56630687948871)) (node (lf 6376054863) (lf 7305586271203111387150) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 8117540257918819696672) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 9298185933928534933558) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 124805307564064) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1108013067185963174) (lf 7231844334202947633172) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 81000834017446539126980612) (lf 1035927978779656246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098981675118133396) (lf 8486466156383682871372) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 103367511432038939215151126) (lf 1044959922884509788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 999881586956959766) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 981902372551442437) (lf 3825475609) (lf 3825475609)) (node (lf 2072765) (lf 1135033558256894036) (lf 2072765) (lf 2072765)) (node (lf 9224371956382669815962) (lf 855760899175481356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852565098911132447113276) (lf 7969876230037792391194) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228046863) (lf 981879282807242796) (lf 4228046863) (lf 4228046863)) (node (lf 5973286983) (lf 1044959917515800588) (lf 5973286983) (lf 5973286983)) (node (lf 1144037465621446862) (lf 8191048001141289992206) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3522871) (lf 8191210143922015158310) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 927843785873408058) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 124805710217254) (lf 1712209) (lf 1712209)) (node (lf 893003) (lf 7231970434992514236436) (lf 893003) (lf 893003))) (node (node (lf 3288473613) (lf 1135009369739460666) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 1144026463994839116) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 6789068428839538032652) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 8117450180428713984022) (lf 2056371) (lf 2056371))) (node (node (lf 745499) (lf 1144034161180262490) (lf 745499) (lf 745499)) (node (lf 17114325179) (lf 1135024762164019286) (lf 17114325179) (lf 17114325179)) (node (lf 6510321741) (lf 7674701295563557027852) (lf 6510321741) (lf 6510321741)) (node (lf 8523849825) (lf 846764694902800416) (lf 8523849825) (lf 8523849825))) (node (node (lf 11208532131) (lf 1008900882584829996) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 1022420479438716948) (lf 15638077641) (lf 15638077641)) (node (lf 6510288929) (lf 8117396132835138928654) (lf 6510288929) (lf 6510288929)) (node (lf 3195205) (lf 8191201146618365050936) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 1369121227708629008) (lf 981886981401952314) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027432081) (lf 1022438074040942648) (lf 14027432081) (lf 14027432081)) (node (lf 1663147) (lf 8117540251321749930004) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 113258623828046) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262794264) (lf 9298140911126400680014) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103972048137830297584173128) (lf 7674521151578461880332) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8121147495) (lf 7231844337501482516506) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093861901) (lf 138546787581957) (lf 4093861901) (lf 4093861901)) (node (lf 8338874188302428700867) (lf 1035951067651424352) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034775) (lf 5534689832924518449166) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 8191201133424225517600) (lf 3326217) (lf 3326217))) (node (node (lf 100616656707747) (lf 9297996782744185028662) (lf 100616656707747) (lf 100616656707747)) (node (lf 51132727140421) (lf 1022425977131155478) (lf 51132727140421) (lf 51132727140421)) (node (lf 1013431976714698912) (lf 8560181040999756775438) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211601) (lf 8117450201319434911804) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548871) (lf 3359067) (lf 8560280149878373056580) (lf 548871)) (node (lf 15637749927) (lf 9298122883533751631926) (lf 15637749927) (lf 15637749927)) (node (lf 8117504253868195217548) (lf 1130507970409906202) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9003056068993060733092) (lf 6936669407425293664276) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624254603) (lf 1135001673023848492) (lf 13624254603) (lf 13624254603)) (node (lf 12685090981) (lf 9298086866831360507980) (lf 12685090981) (lf 12685090981)) (node (lf 48933972254741) (lf 1022439174492110918) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927759) (lf 7231844335302459260950) (lf 7449927759) (lf 7449927759))) (node (node (lf 963853893275631750) (lf 123154228576340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 1026940568519524436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350227) (lf 7305631306099873546252) (lf 122610379350227) (lf 122610379350227)) (node (lf 66527500640313) (lf 8117396139432208695322) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214780943) (lf 837764096744439852) (lf 2214780943) (lf 2214780943)) (node (lf 118211393151171) (lf 1022408384273760268) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025195727) (lf 8191029986742780477454) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 8560289137286418513952) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 1135007169977974838) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945543) (lf 1130506871300915232) (lf 122609573945543) (lf 122609573945543)) (node (lf 66527500755045) (lf 8117288049742616723476) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891447050372) (lf 1135007170716205110) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930791) (lf 8265123241897275113548) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110882003) (lf 5682236762817187397644) (lf 122610110882003) (lf 122610110882003)) (node (lf 111830139851395718072385586) (lf 7969822184643240591382) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 117656670634070) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705591) (lf 1144052852273938516) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725987057755) (lf 990868890009862156) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548160517701820) (lf 8117504225823265783834) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551960966120767406094) (lf 1135001672419541036) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7047028805) (lf 1022405085873045518) (lf 7047028805) (lf 7047028805)) (node (lf 6510338137) (lf 7010483402019495477262) (lf 6510338137) (lf 6510338137)) (node (lf 3277113) (lf 999902477677985840) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 1008908577555513402) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632368042000) (lf 1022435873809694758) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811083) (lf 8191201126827155750932) (lf 811083) (lf 811083))) (node (node (lf 5436219409) (lf 112159246417996) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 1026933971449708622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 7305577262904345001996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056518695862450) (lf 8191291199919214952470) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102264984453258) (lf 1135030260326170720) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819308705) (lf 9298167939321234718810) (lf 12819308705) (lf 12819308705)) (node (lf 8389369941) (lf 7969876222341210996748) (lf 8389369941) (lf 8389369941)) (node (lf 211114689232992) (lf 999887084515098656) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 1351717) (lf 1026915281094344748) (lf 1351717) (lf 1351717)) (node (lf 6107537483) (lf 1022431474555158548) (lf 6107537483) (lf 6107537483)) (node (lf 123710025212113) (lf 8191201123528620867598) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211591) (lf 7969885253729721565240) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 1466419) (lf 8486511182484352008250) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1130524465366270012) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 5903651740395191353366) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 981897977390645326) (lf 14161207443) (lf 14161207443)) (node (lf 1515689) (lf 9371954909019137376334) (lf 1515689) (lf 1515689)) (node (lf 103972048137830297449857048) (lf 5903651734897633214476) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800663) (lf 8117288053041151606810) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093911061) (lf 139646903238776) (lf 4093911061) (lf 4093911061)) (node (lf 55531042054213) (lf 1144037459111116896) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825498701911) (lf 7010429358823966933006) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 7674728328156437577760) (lf 3162391) (lf 3162391))) (node (node (lf 12282290339) (lf 918834387595395126) (lf 12282290339) (lf 12282290339)) (node (lf 100344827939109294114947140) (lf 990874388038123542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 843875) (lf 8191327224318187470862) (lf 843875) (lf 843875)) (node (lf 3342673) (lf 7969930291925018607676) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 8191345269503022563398) (lf 1138821)) (node (lf 1400875) (lf 9298140897932261146678) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1130522264061280282) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108203214782563847118798918) (lf 7969687075554907602964) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 1144008872412823596) (lf 11476885643) (lf 11476885643)) (node (lf 16443187365) (lf 1026932871938080844) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726246480931749908) (lf 1022439175163199568) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1933544) (lf 8117288050842128351254) (lf 1933544) (lf 1933544))) (node (node (lf 1253401) (lf 126452897726548) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 1026943867054456916) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 8191075021639542636556) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007707) (lf 7674692296060883664922) (lf 1007707) (lf 1007707))) (node (node (lf 6375612431) (lf 8412634126500250615852) (lf 6375612431) (lf 6375612431)) (node (lf 7896134315035445444742) (lf 1022420478901846028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140202833862863) (lf 6789095451536813932558) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457325) (lf 7010609514903689986084) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 59926672416781) (lf 8265060181606887161914) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 1022435873407041568) (lf 113813078204559) (lf 113813078204559)) (node (lf 15638257893) (lf 855765297221992468) (lf 15638257893) (lf 15638257893))) (node (node (lf 13892706443) (lf 102263507550266) (lf 13892706443) (lf 13892706443)) (node (lf 34638307680279) (lf 1008918474770874444) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110881943) (lf 7674485122781442850828) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007251) (lf 7305757412386998288406) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 1144031962022789206) (lf 12416393365) (lf 12416393365)) (node (lf 12819325111) (lf 9371927891819419615318) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 8117396131735627300876) (lf 6241869909) (lf 6241869909)) (node (lf 8523604031) (lf 8560262112390119358490) (lf 8523604031) (lf 8523604031))) (node (node (lf 270361) (lf 8412679162496524402732) (lf 270361) (lf 270361)) (node (lf 13490512069) (lf 1022431474152505358) (lf 13490512069) (lf 13490512069)) (node (lf 53332555800657) (lf 7969714093854136991758) (lf 53332555800657) (lf 53332555800657)) (node (lf 3391803) (lf 972885277557686320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204807) (lf 3408249) (lf 204807) (lf 204807)) (node (lf 12819193999) (lf 1135009369000935482) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573321) (lf 124807857881136) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941731) (lf 8191210134026410508308) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 1035940073541779532) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1144027563506171982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 8191020978444014092300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 8560280124589605617686) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983751221386) (lf 1035953267681312868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12752224416) (lf 9371972930014716657754) (lf 12752224416) (lf 12752224416)) (node (lf 139103322218701) (lf 7969930265536739541004) (lf 139103322218701) (lf 139103322218701)) (node (lf 3416479) (lf 7969822190140798730272) (lf 3416479) (lf 3416479))) (node (node (lf 11611218085) (lf 9371981911925203976236) (lf 11611218085) (lf 11611218085)) (node (lf 14698520779) (lf 1044959918052671508) (lf 14698520779) (lf 14698520779)) (node (lf 123710025113761) (lf 8191210130727875624974) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342667) (lf 8117540271112959230008) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 1499315) (lf 8486529196882861523002) (lf 1499315) (lf 1499315)) (node (lf 5704933395) (lf 990896378270679102) (lf 5704933395) (lf 5704933395)) (node (lf 7315497005) (lf 6936669408524805292054) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 1026933973664432206) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 9371981930616901648462) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 6936669403027247153164) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 8191093043734633545754) (lf 17114783975) (lf 17114783975))) (node (node (lf 6241624097) (lf 1144052852877934716) (lf 6241624097) (lf 6241624097)) (node (lf 97926681115941660810297348) (lf 1144039658134372452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523620447) (lf 8191020979543525720078) (lf 8523620447) (lf 8523620447)) (node (lf 3490077) (lf 7674737335355692335136) (lf 3490077) (lf 3490077))) (node (node (lf 1384489) (lf 8265069186607118663734) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 1130525562327777302) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859747) (lf 5682272796012252938260) (lf 1859747) (lf 1859747)) (node (lf 3473749) (lf 8191327249606954909756) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 8191345275000580702288) (lf 1138823)) (node (lf 1417387) (lf 1008906380142968886) (lf 1417387) (lf 1417387)) (node (lf 44535523106831) (lf 1044959918455324698) (lf 44535523106831) (lf 44535523106831)) (node (lf 135805324288167) (lf 720657307461222420) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3020005387) (lf 100064618512438) (lf 3020005387) (lf 3020005387)) (node (lf 846777896962130068) (lf 1144026463994544204) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 52232775720983) (lf 1022439175700070488) (lf 52232775720983) (lf 52232775720983)) (node (lf 958563) (lf 8191093041535610290198) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 138547391594580) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 1144037459110920276) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 8117306059743079727116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 7674701303260138422298) (lf 2056411) (lf 2056411))) (node (node (lf 6375563287) (lf 8412643133699505373228) (lf 6375563287) (lf 6375563287)) (node (lf 8486466157489704943750) (lf 1022431474018287628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140202699579599) (lf 7305604285601620901902) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309873) (lf 7969876235535350530084) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 9371864826031473524794) (lf 95119232770189) (lf 95119232770189)) (node (lf 936862535504150670) (lf 1130525562998865952) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15638241449) (lf 7231952420594004721684) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214731791) (lf 1035930177802911802) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730988573316399126) (lf 9371972922318135263308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976631495) (lf 5903624713299868942348) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 7674701301061115166742) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 119855693889626) (lf 14564139161) (lf 14564139161)) (node (lf 17114325175) (lf 9371954913417183887446) (lf 17114325175) (lf 17114325175)) (node (lf 53332555767885) (lf 7674692288364302270476) (lf 53332555767885) (lf 53332555767885)) (node (lf 140204511772862) (lf 6789140497428692369440) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 15100813457) (lf 981879284820557868) (lf 15100813457) (lf 15100813457)) (node (lf 14027399365) (lf 1044959917650018318) (lf 14027399365) (lf 14027399365)) (node (lf 53332555735073) (lf 936826793187737614) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522875) (lf 990906273405468720) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335889) (lf 3187075) (lf 335889) (lf 335889)) (node (lf 12752076942) (lf 9298122885732774887482) (lf 12752076942) (lf 12752076942)) (node (lf 14027448465) (lf 124809468690480) (lf 14027448465) (lf 14027448465)) (node (lf 1859787) (lf 8117459186528457113620) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 1135019265344110668) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 9298122896727891165262) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769431) (lf 675616913140924428) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 720660605996105754) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241394715) (lf 1135032459483644004) (lf 6241394715) (lf 6241394715)) (node (lf 13356277955) (lf 9372081016405773746266) (lf 13356277955) (lf 13356277955)) (node (lf 1135030266232520908) (lf 8191327223218675843084) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211529) (lf 7231970441589584003104) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 8043618185729653817398) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 1130491477466808342) (lf 14698504387) (lf 14698504387)) (node (lf 123709622460577) (lf 8191237152325639897102) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490125) (lf 8560289150480558047288) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646737) (lf 3277185) (lf 1646737) (lf 1646737)) (node (lf 12550856883) (lf 1035930176930496570) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 1022431477776384068) (lf 14430134467) (lf 14430134467)) (node (lf 1941677) (lf 7674539171474529533974) (lf 1941677) (lf 1941677))) (node (node (lf 83572884127876) (lf 1135020364721520718) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124557991190806554) (lf 981902372551442516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123159866572952) (lf 7969687071156861091852) (lf 123159866572952) (lf 123159866572952)) (node (lf 16577781943) (lf 855768595756875802) (lf 16577781943) (lf 16577781943))) (node (node (lf 6241624077) (lf 8412535047308448284716) (lf 6241624077) (lf 6241624077)) (node (lf 1026930679425286276) (lf 1144052852273938552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69825364451407) (lf 6789077437138304417806) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473695) (lf 8560181050895361425440) (lf 3473695) (lf 3473695))) (node (node (lf 3288670245) (lf 981884780365381686) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323589) (lf 1022408385213284378) (lf 130306155323589) (lf 130306155323589)) (node (lf 107598678076773038304280612) (lf 7674521155976508391444) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424599) (lf 8117540274411494113342) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 8117540277710028996676) (lf 548869)) (node (lf 7046897705) (lf 8265105215404137693238) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 1022420479841370138) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497435301) (lf 6125012668180596998164) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9597722763) (lf 1026915279751708679) (lf 9597722763) (lf 9597722763)) (node (lf 12416606373) (lf 9372080998813587701818) (lf 12416606373) (lf 12416606373)) (node (lf 46734814781461) (lf 1022431477910601798) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980484269) (lf 6789122477532624715798) (lf 16980484269) (lf 16980484269))) (node (node (lf 118209782161559) (lf 117656804573268) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150620029098) (lf 1135024762163740756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357895706) (lf 6789122472035066576908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121032793) (lf 7010591495007622332442) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214813711) (lf 8264979109117012951084) (lf 2214813711) (lf 2214813711)) (node (lf 98530627489893313900199942) (lf 1130488178260787212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523604055) (lf 7674521152677973508110) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 8191327234213792120864) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3375461) (lf 1597579) (lf 1597579)) (node (lf 1532075) (lf 9371972910223507357750) (lf 1532075) (lf 1532075)) (node (lf 100949364644899552838074382) (lf 1022418281220735008) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1044962122311188646) (lf 7305631310497920057364) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 774698310208405636) (lf 100064484589622) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098981675520786580) (lf 963882478497087564) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 103367511405016791359471638) (lf 1044959923018727518) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811091) (lf 1044917583901753366) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 1008923970718318597) (lf 5972959257) (lf 5972959257)) (node (lf 16980091053) (lf 1144040757645852756) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 882782497342357516) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 8117450182627737239578) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6375530511) (lf 1008900880974118956) (lf 6375530511) (lf 6375530511)) (node (lf 7047028807) (lf 1022399588314824718) (lf 7047028807) (lf 7047028807)) (node (lf 1144036915530088654) (lf 720654008926339086) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178809) (lf 7969885243834116915238) (lf 3178809) (lf 3178809)))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 1062952877763674276) (lf 9298086856935755857978) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412365) (lf 1022418281623388198) (lf 53331750412365) (lf 53331750412365)) (node (lf 892971) (lf 7674692292762348781588) (lf 892971) (lf 892971))) (node (node (lf 5435957261) (lf 1144016568860000314) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 9372081008709192351820) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 6936642381429482881036) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 8191237156723686408214) (lf 1859795) (lf 1859795))) (node (node (lf 6107389979) (lf 1035951068658057312) (lf 6107389979) (lf 6107389979)) (node (lf 17114325175) (lf 1144031961552978006) (lf 17114325175) (lf 17114325175)) (node (lf 8389402717) (lf 7969849200743446724620) (lf 8389402717) (lf 8389402717)) (node (lf 8523817057) (lf 936836688792387616) (lf 8523817057) (lf 8523817057))) (node (node (lf 12013838499) (lf 9298167914032467279916) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 1022421578950361108) (lf 15638143177) (lf 15638143177)) (node (lf 6510223393) (lf 8191183109130111352846) (lf 6510223393) (lf 6510223393)) (node (lf 3260741) (lf 8191210153817619808312) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 167129056116752) (lf 9298140900131284402234) (lf 167129056116752) (lf 167129056116752)) (node (lf 15101206729) (lf 1044959920468590648) (lf 15101206729) (lf 15101206729)) (node (lf 1126029664382959786) (lf 8191327227616722354196) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 14161191059) (lf 113258758045774) (lf 14161191059) (lf 14161191059)) (node (lf 1515703) (lf 9371927887421373104206) (lf 1515703) (lf 1515703)) (node (lf 103971162662587912732344344) (lf 7969669056758351577100) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147479) (lf 7305631313796454940698) (lf 8121147479) (lf 8121147479))) (node (node (lf 6241345549) (lf 138547391594616) (lf 6241345549) (lf 6241345549)) (node (lf 1613893) (lf 9298194964217533874272) (lf 1613893) (lf 1613893)) (node (lf 53332690034767) (lf 5682263785514463297550) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 8117423164328507850784) (lf 3195149) (lf 3195149))) (node (node (lf 12282306727) (lf 7896125297933001785398) (lf 12282306727) (lf 12282306727)) (node (lf 44535388872717) (lf 1022431474689376278) (lf 44535388872717) (lf 44535388872717)) (node (lf 1013431976446263456) (lf 8117504219226196017166) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244369) (lf 7969885255928744820796) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 8117504250012521594950) (lf 548875)) (node (lf 12416524453) (lf 9371909859828724056118) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 1022424877887946778) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9003074083391570215076) (lf 7010456383720266088468) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403045515) (lf 1135001672419213319) (lf 10403045515) (lf 10403045515)) (node (lf 12685090965) (lf 963882476215369804) (lf 12685090965) (lf 12685090965)) (node (lf 51132995510293) (lf 1044959921408114758) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735119) (lf 7305631311597431685142) (lf 8523735119) (lf 8523735119))) (node (node (lf 7896026202252887867526) (lf 123151745449991) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 119854821228628) (lf 1548349) (lf 1548349)) (node (lf 122610379350219) (lf 7674566187574735667212) (lf 122610379350219) (lf 122610379350219)) (node (lf 113643491687329514818043960) (lf 8191183115727181119514) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228128791) (lf 9297996777246626889772) (lf 4228128791) (lf 4228128791)) (node (lf 127007486173379) (lf 124803965386764) (lf 127007486173379) (lf 127007486173379)) (node (lf 140202833862875) (lf 8559964868217642598414) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260711) (lf 990882084149395492) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1144014369366933558) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1022424878290599968) (lf 114912858267791) (lf 114912858267791)) (node (lf 66527500738633) (lf 8191075026037589147668) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891648401540) (lf 1144014369836744758) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638441930775) (lf 981896877006602316) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 5903597691702104670220) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023669) (lf 8117396137233185439766) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 117656804851798) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 8265123247394833252438) (lf 8523341883) (lf 8523341883)) (node (lf 6510321755) (lf 6936804511016068513804) (lf 6510321755) (lf 6510321755)) (node (lf 9335178535360133824700) (lf 8191291202118238208026) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613844508694) (lf 1144008871808499756) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 5973352521) (lf 1130491476929937422) (lf 5973352521) (lf 5973352521)) (node (lf 6510338129) (lf 7231844330904412749838) (lf 6510338129) (lf 6510338129)) (node (lf 3309881) (lf 990896377800671280) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 1062952877763625100) (lf 1026922976333430842) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912858317001) (lf 1022438072832983078) (lf 114912858317001) (lf 114912858317001)) (node (lf 811051) (lf 7674701299961603538964) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 963882479503720524) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 1035941170838667342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 7674512144379207122956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 8117540252421261557782) (lf 2007157) (lf 2007157))) (node (node (lf 119857170497674) (lf 1135030260460388448) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685090977) (lf 9371954915616207143002) (lf 12685090977) (lf 12685090977)) (node (lf 8389369933) (lf 8117450174931155845132) (lf 8389369933) (lf 8389369933)) (node (lf 211114555015264) (lf 1044923081459892256) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 55528357437477) (lf 9298185928430976794668) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107553867) (lf 1022435872601735188) (lf 6107553867) (lf 6107553867)) (node (lf 123710025212065) (lf 7674701296663068655630) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227975) (lf 8117459206319666413624) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 3959873587) (lf 1008908579166224442) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1022424880303865918) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 6051225692985136201750) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 981897977524863054) (lf 12013756563) (lf 12013756563)) (node (lf 1515673) (lf 1026933972792016974) (lf 1515673) (lf 1515673)) (node (lf 123709622509769) (lf 6125012663782550487052) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800631) (lf 8191075029336124031002) (lf 8523800631) (lf 8523800631))) (node (node (lf 6241394709) (lf 139646433427463) (lf 6241394709) (lf 6241394709)) (node (lf 55531042086981) (lf 9372081019704308629600) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338135) (lf 7231790287708884205582) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 7969876233336327274528) (lf 3277079) (lf 3277079))) (node (node (lf 15503515811) (lf 9298077847537477845046) (lf 15503515811) (lf 15503515811)) (node (lf 100344827885064449117683724) (lf 1022438071759241238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1876195) (lf 8191345238716696985614) (lf 1876195) (lf 1876195)) (node (lf 3375445) (lf 8117504244514963456060) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 8560280150977884684358) (lf 1204357)) (node (lf 3959791659) (lf 9371927874227233570870) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 1022438072027676698) (lf 1695823) (lf 1695823)) (node (lf 108203214782563847118798886) (lf 8117261028144852451348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 837769595174993974) (lf 13624369291) (lf 13624369291)) (node (lf 16443187349) (lf 1035940071327039564) (lf 16443187349) (lf 16443187349)) (node (lf 102762974726248130400518164) (lf 1044959922079203408) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 15839592656) (lf 8191075027137100775446) (lf 15839592656) (lf 15839592656))) (node (node (lf 1677910037) (lf 8926462036) (lf 1677910037) (lf 1677910037)) (node (lf 8389107757) (lf 1035951066443415636) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 8560009903114404757516) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007675) (lf 7969840201240773361690) (lf 1007675) (lf 1007675))) (node (node (lf 6375858209) (lf 918828890037256236) (lf 6375858209) (lf 6375858209)) (node (lf 8486430125394151096454) (lf 1022421578413490188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 122610245099727) (lf 6936669404126758780942) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211569) (lf 7231970443788607258660) (lf 3211569) (lf 3211569)))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 8486421110491804434490) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439694991) (lf 1022438072430329888) (lf 122609439694991) (lf 122609439694991)) (node (lf 15638257865) (lf 990873288056373268) (lf 15638257865) (lf 15638257865))) (node (node (lf 927820697673220230) (lf 963872583764852794) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638307581975) (lf 9298167931624653324364) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 8117206980551277395980) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 7969840199041750106134) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 1144031962157006934) (lf 14563877013) (lf 14563877013)) (node (lf 1564859) (lf 8412724221582542372950) (lf 1564859) (lf 1564859)) (node (lf 68725718605901) (lf 8560117989505461846028) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457101795695841518534718) (lf 8191345245313766752282) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 270353) (lf 9298122878036193493036) (lf 270353) (lf 270353)) (node (lf 14027399367) (lf 1022438071222370318) (lf 14027399367) (lf 14027399367)) (node (lf 6510321753) (lf 8117288046444081840142) (lf 6510321753) (lf 6510321753)) (node (lf 3440955) (lf 990899676335603760) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335879) (lf 3424633) (lf 335879) (lf 335879)) (node (lf 12819161231) (lf 1144016568389894202) (lf 12819161231) (lf 12819161231)) (node (lf 14027448521) (lf 124808529051696) (lf 14027448521) (lf 14027448521)) (node (lf 2056429) (lf 8117450179329202356244) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 112159112495180) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 8043744299713359953998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 8559955859918876213260) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 8560289131788860375062) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214813717) (lf 125353252028516) (lf 2214813717) (lf 2214813717)) (node (lf 12752191648) (lf 9371981937213971415130) (lf 12752191648) (lf 12752191648)) (node (lf 1135030266232520908) (lf 8117504218126684389388) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3514795) (lf 8117396142730743578656) (lf 3514795) (lf 3514795))) (node (node (lf 15369314469) (lf 1135001672419835948) (lf 15369314469) (lf 15369314469)) (node (lf 13893198019) (lf 1022401787874983958) (lf 13893198019) (lf 13893198019)) (node (lf 123709890961617) (lf 7305793436785970806798) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375437) (lf 8191327247407931654200) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 1532083) (lf 1026922977675739194) (lf 1532083) (lf 1532083)) (node (lf 6107619411) (lf 1130525565012131902) (lf 6107619411) (lf 6107619411)) (node (lf 1941733) (lf 7010456384819777716246) (lf 1941733) (lf 1941733))) (node (node (lf 5704458261) (lf 1035941172919189582) (lf 5704458261) (lf 5704458261)) (node (lf 94905178124558541550665754) (lf 1135020364117508174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123159866687640) (lf 7010456379322219577356) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114783959) (lf 6936723453919357091866) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093812749) (lf 6863008545114027376684) (lf 4093812749) (lf 4093812749)) (node (lf 125907840344261) (lf 9372081021903331885156) (lf 125907840344261) (lf 125907840344261)) (node (lf 52232909938767) (lf 5682272792713718054926) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359007) (lf 7969885240535582031904) (lf 3359007) (lf 3359007))) (node (node (lf 2751782949) (lf 927841586850152502) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 1044959918186889238) (lf 114912724082829) (lf 114912724082829)) (node (lf 1876069) (lf 5903633724897170210836) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 8560280145480326545468) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 8191345279398627213400) (lf 1204359)) (node (lf 11611234467) (lf 9298167919530025418806) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784527) (lf 1130531060154433562) (lf 52232238784527) (lf 52232238784527)) (node (lf 128108608413863) (lf 6789122476433113088020) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3020038157) (lf 963870384741597238) (lf 3020038157) (lf 3020038157)) (node (lf 1098981675520901284) (lf 8043744298613848326220) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 48934106488855) (lf 1044959922616074328) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 7969741119849947774998) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 138546787287047) (lf 2214797333) (lf 2214797333)) (node (lf 12685107373) (lf 125352379449428) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 8117315066942334484492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056379) (lf 7969849208440028119066) (lf 2056379) (lf 2056379))) (node (node (lf 4228079631) (lf 927836089292013612) (lf 4228079631) (lf 4228079631)) (node (lf 1646665) (lf 1022438071088152588) (lf 1646665) (lf 1646665)) (node (lf 1008928926708973774) (lf 7674539167076483022862) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326257) (lf 8117459195324550135844) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1613957) (lf 3457387) (lf 1613957) (lf 1613957)) (node (lf 103915460059277) (lf 8043708259921224646714) (lf 103915460059277) (lf 103915460059277)) (node (lf 999913480378728590) (lf 1044959918857977888) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1049465172316979368) (lf 7969822183543728963604) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473615) (lf 102263507845178) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957911) (lf 9298194953222417596492) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 6051198665889813790732) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 7969849206241004863510) (lf 2023603) (lf 2023603))) (node (node (lf 7969822190145161576596) (lf 1135026961791287386) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2089151) (lf 1026938370838528086) (lf 2089151) (lf 2089151)) (node (lf 68725987057749) (lf 7969840193544191967244) (lf 68725987057749) (lf 68725987057749)) (node (lf 140204511576254) (lf 8117306070738196004896) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 123156108083344) (lf 9298140892434703007788) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270277) (lf 1022401787740766228) (lf 14564270277) (lf 14564270277)) (node (lf 6510321697) (lf 990869989521489934) (lf 6510321697) (lf 6510321697)) (node (lf 3162431) (lf 990910671452045360) (lf 3162431) (lf 3162431)))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 12752044174) (lf 9371909862027747311674) (lf 12752044174) (lf 12752044174)) (node (lf 123709085556937) (lf 1022420481854636088) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859755) (lf 7969930269934786052116) (lf 1859755) (lf 1859755))) (node (node (lf 1812127763) (lf 1144026463994478597) (lf 1812127763) (lf 1812127763)) (node (lf 1405154423445192728) (lf 9371909873022863589454) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332287332425) (lf 6789077436038792790028) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072821) (lf 6789122479731647971354) (lf 2072821) (lf 2072821))) (node (node (lf 1812111373) (lf 1144039658738401380) (lf 1812111373) (lf 1812111373)) (node (lf 13624713411) (lf 1026943868396666976) (lf 13624713411) (lf 13624713411)) (node (lf 138553297944780) (lf 8560262104693537964044) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227913) (lf 7674692299359418548256) (lf 3227913) (lf 3227913))) (node (node (lf 10846928731713944436742) (lf 8264979114614571089974) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698504331) (lf 124804636475414) (lf 14698504331) (lf 14698504331)) (node (lf 1013431976714764496) (lf 8560172033800502018062) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440975) (lf 8117423179721670639676) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384601) (lf 3309953) (lf 1384601) (lf 1384601)) (node (lf 12282388643) (lf 9298194943326812946490) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 1022435875822960708) (lf 14430134419) (lf 14430134419)) (node (lf 16980484325) (lf 7969687076654419230742) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 1144027563976278094) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 1008923970718318676) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 8117261023746805940236) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 972862187813339162) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020239933460) (lf 819749698234925100) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1026932878448541828) (lf 1022395190134030348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6376087631) (lf 6936651389728249266190) (lf 6376087631) (lf 6376087631)) (node (lf 3490079) (lf 7969930276531855818784) (lf 3490079) (lf 3490079))) (node (node (lf 3825541157) (lf 1008906378532257846) (lf 3825541157) (lf 3825541157)) (node (lf 114912724033677) (lf 124804904910874) (lf 114912724033677) (lf 114912724033677)) (node (lf 107598678076771388835266596) (lf 7969669061156398088212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473751) (lf 8191327250706466537534) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 8191327254005001420868) (lf 90119)) (node (lf 11342766245) (lf 8486466144289054965814) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629901) (lf 1130506870898262042) (lf 130306960629901) (lf 130306960629901)) (node (lf 9003074085041039229124) (lf 693635709696950292) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403029131) (lf 94566926450732) (lf 10403029131) (lf 10403029131)) (node (lf 12416606357) (lf 927853679062138956) (lf 12416606357) (lf 12416606357)) (node (lf 51133264076869) (lf 1022435875957178438) (lf 51133264076869) (lf 51133264076869)) (node (lf 15906480301) (lf 6936696430122569564182) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782145171) (lf 119855693643860) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150620029082) (lf 1144031961552699476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584816600607743361050) (lf 6936696424625011425292) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121032761) (lf 7231952423892539605018) (lf 8121032761) (lf 8121032761))) (node (node (lf 4228128795) (lf 8412553061706957799468) (lf 4228128795) (lf 4228128795)) (node (lf 118211393167559) (lf 1022405085738827788) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604047) (lf 7969669057857863204878) (lf 8523604047) (lf 8523604047)) (node (lf 3260709) (lf 8191345248612301635616) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 1400971) (lf 9298194941127789690934) (lf 1400971) (lf 1400971)) (node (lf 122609573945547) (lf 846764697520144416) (lf 122609573945547) (lf 122609573945547)) (node (lf 1108012517094375590) (lf 7674566191972782178324) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 918813498284261508) (lf 100064618807350) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 9298122895628379537484) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 5460875833932270125068) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 811059) (lf 6936804516513626652694) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1026938371845161046) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 138546787582036) (lf 1564735) (lf 1564735)) (node (lf 53332555817045) (lf 936825693676109836) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548161054703804) (lf 8117459189826991996954) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6375858199) (lf 1026915279752036396) (lf 6375858199) (lf 6375858199)) (node (lf 5436416069) (lf 1130485979371716622) (lf 5436416069) (lf 5436416069)) (node (lf 1843297) (lf 6789122473134578204686) (lf 1843297) (lf 1843297)) (node (lf 3211577) (lf 990893079265738800) (lf 3211577) (lf 3211577)))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 9371873833230728282170) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 1022420480646676518) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 909387) (lf 7969840197942238478356) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 1144016568994218042) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 981897974504915022) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 7010429357724455305228) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 7969885235038023893014) (lf 1859763) (lf 1859763))) (node (node (lf 6107389979) (lf 123154228772960) (lf 6107389979) (lf 6107389979)) (node (lf 12819341497) (lf 9372081014206750490710) (lf 12819341497) (lf 12819341497)) (node (lf 68725718556749) (lf 8117423153333391573004) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389599329) (lf 972865486348222496) (lf 8389599329) (lf 8389599329))) (node (node (lf 12013854883) (lf 9371954890327439704108) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1022424877485293588) (lf 1663051) (lf 1663051)) (node (lf 106389051217826615441096736) (lf 7010609502809062080526) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3342661) (lf 7969876246530466807864) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 167129056083984) (lf 9371927876426256826426) (lf 167129056083984) (lf 167129056083984)) (node (lf 15101206673) (lf 1022424880169648188) (lf 15101206673) (lf 15101206673)) (node (lf 1941613) (lf 8191345242015231868948) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 963883578881130574) (lf 10403111059) (lf 10403111059)) (node (lf 12416639145) (lf 1008919574282502222) (lf 12416639145) (lf 12416639145)) (node (lf 103972048137830297584173080) (lf 8117243009348296425484) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 8121147447) (lf 7674566195271317061658) (lf 8121147447) (lf 8121147447))) (node (node (lf 6241624091) (lf 138546787581959) (lf 6241624091) (lf 6241624091)) (node (lf 55531042021443) (lf 9371981940512506298464) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338139) (lf 5903624714399380570126) (lf 6510338139) (lf 6510338139)) (node (lf 3195157) (lf 8191210140623480274976) (lf 3195157) (lf 3195157))) (node (node (lf 15503532199) (lf 8043699250522946633782) (lf 15503532199) (lf 15503532199)) (node (lf 51132727140365) (lf 972859989528608790) (lf 51132727140365) (lf 51132727140365)) (node (lf 1013430876934635680) (lf 8191291195521168441358) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260753) (lf 8117459208518689669180) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 8117540278809540624454) (lf 548883)) (node (lf 15637749925) (lf 8265123229802647207990) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 1022431474957811738) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1892455) (lf 7231817312605183361044) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 1135001673158066220) (lf 11476787339) (lf 11476787339)) (node (lf 16443220153) (lf 981896874993287244) (lf 16443220153) (lf 16443220153)) (node (lf 102762974726248130400632900) (lf 1022435876628267088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906709713) (lf 7674566193072293806102) (lf 15906709713) (lf 15906709713))) (node (node (lf 963870386017198214) (lf 123154362794068) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094124077) (lf 1135026961187029076) (lf 4094124077) (lf 4094124077)) (node (lf 122610379350171) (lf 7969714092754625363980) (lf 122610379350171) (lf 122610379350171)) (node (lf 1024123) (lf 8560117997202043240474) (lf 1024123) (lf 1024123))) (node (node (lf 6375612439) (lf 9371783753541599313964) (lf 6375612439) (lf 6375612439)) (node (lf 127008023044291) (lf 1022418279878557708) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025162959) (lf 5903651735997144842254) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309863) (lf 7969822192339821985828) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106501) (lf 3359079) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 9372080996614564446262) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945487) (lf 1022425977802244128) (lf 122609573945487) (lf 122609573945487)) (node (lf 66527500738601) (lf 8560009907512451268628) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1171471) (lf 1144014369970962486) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 9298140910026889052236) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 639588116121894924) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056437) (lf 8191183113528157863958) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 1135024762768031830) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 981902374564741206) (lf 8523341879) (lf 8523341879)) (node (lf 51133398294605) (lf 7010591487311040937996) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089087) (lf 8117540254620284813338) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613844508686) (lf 8043744281021662281772) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 7047094345) (lf 124804099604494) (lf 7047094345) (lf 7047094345)) (node (lf 53332689952801) (lf 7305631307199385174030) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326265) (lf 999903577189630000) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 12819194023) (lf 1035930175722389562) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573325) (lf 124806918242352) (lf 123709085573325) (lf 123709085573325)) (node (lf 614443) (lf 7969849205141493235732) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 981896878013235276) (lf 10805715087) (lf 10805715087)) (node (lf 9076653869361651925142) (lf 113257751412814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 7969660049559096819724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389599349) (lf 8191327228716233981974) (lf 8389599349) (lf 8389599349))) (node (node (lf 119859250946194) (lf 1144037459580928096) (lf 119859250946194) (lf 119859250946194)) (node (lf 12752224440) (lf 1026940569861783642) (lf 12752224440) (lf 12752224440)) (node (lf 123709890977997) (lf 8191237151226128269324) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162371) (lf 6936804522011184791584) (lf 3162371) (lf 3162371))) (node (node (lf 10773096719422698307588) (lf 9371972904725949218860) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99739700883462732043010058) (lf 1022438071625023508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 123710025179345) (lf 7969849201842958352398) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260743) (lf 8191246182614638837816) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 3959840803) (lf 9298167921729048674362) (lf 3959840803) (lf 3959840803)) (node (lf 6107603027) (lf 972881979761164350) (lf 6107603027) (lf 6107603027)) (node (lf 8389501005) (lf 693636809208578070) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 1008919575154917454) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9298185947122674466894) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 693631311650439180) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 7969732114849716273178) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093911053) (lf 139647037456504) (lf 4093911053) (lf 4093911053)) (node (lf 97926090784102505085681668) (lf 9298194966416557129828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825498701903) (lf 7674512145478718750734) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 8117450185926272122912) (lf 3293463) (lf 3293463))) (node (node (lf 15503646887) (lf 9371864823832450269238) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947084) (lf 999881587292880918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892579) (lf 8560280120191559106574) (lf 1892579) (lf 1892579)) (node (lf 3391829) (lf 8191291220809935880252) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8117540284307098763344) (lf 1335429)) (node (lf 3959775267) (lf 8412724203990356328502) (lf 3959775267) (lf 3959775267)) (node (lf 52232238784583) (lf 1130524463084568602) (lf 52232238784583) (lf 52232238784583)) (node (lf 108203214782563297027211302) (lf 8191048004439824875540) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7453250302387237781643) (lf 927841587722567734) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684927125) (lf 112158239785036) (lf 12684927125) (lf 12684927125)) (node (lf 1761367) (lf 990910671921840216) (lf 1761367) (lf 1761367)) (node (lf 1933520) (lf 8560009908611962896406) (lf 1933520) (lf 1933520))) (node (node (lf 2214797335) (lf 9060679764) (lf 2214797335) (lf 2214797335)) (node (lf 1548475) (lf 123153356161108) (lf 1548475) (lf 1548475)) (node (lf 122610245066907) (lf 6936714439023520940044) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072827) (lf 8117414153830718210074) (lf 2072827) (lf 2072827))) (node (node (lf 1812127759) (lf 9298077842039919706156) (lf 1812127759) (lf 1812127759)) (node (lf 8486466154191170060422) (lf 1022424876948422668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140202699612375) (lf 7010456380421731205134) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244337) (lf 8191201135623248773156) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3506535) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 918836586618650682) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609439662223) (lf 1130524463487221792) (lf 122609439662223) (lf 122609439662223)) (node (lf 15638257833) (lf 6936804515414115024916) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 981886982274367546) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 9371954907919625748556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 8190993956846249820172) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 8117414151631694954518) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 1008926172224684122) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 1008923972329013334) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 7010609501709550452748) (lf 6241869901) (lf 6241869901)) (node (lf 140204310257855) (lf 8560280126788628873242) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 794657) (lf 9371909854331165917228) (lf 794657) (lf 794657)) (node (lf 14564270279) (lf 1130524462279262222) (lf 14564270279) (lf 14564270279)) (node (lf 53332555800609) (lf 8191075022739054264334) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473723) (lf 990900775847247920) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598023) (lf 3449251) (lf 598023) (lf 598023)) (node (lf 12752076966) (lf 8265105217603160948794) (lf 12752076966) (lf 12752076966)) (node (lf 15101206735) (lf 124809065988144) (lf 15101206735) (lf 15101206735)) (node (lf 1941707) (lf 8191237155624174780436) (lf 1941707) (lf 1941707))) (node (node (lf 14027071633) (lf 112159246712908) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 8265105228598277226574) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 5682272791614206427148) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566549) (lf 6051252716781923729434) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214813709) (lf 125353386246244) (lf 2214813709) (lf 2214813709)) (node (lf 12617973920) (lf 1135026961187274842) (lf 12617973920) (lf 12617973920)) (node (lf 123160135155916) (lf 8191291194421656813580) (lf 123160135155916) (lf 123160135155916)) (node (lf 3383707) (lf 8191183119025716002848) (lf 3383707) (lf 3383707))) (node (node (lf 15369347237) (lf 1144008871808794668) (lf 15369347237) (lf 15369347237)) (node (lf 14698537163) (lf 1130488178931875862) (lf 14698537163) (lf 14698537163)) (node (lf 123709890961569) (lf 7969876223440722624526) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440973) (lf 8191345261806441168952) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 1466531) (lf 9298185936127558189114) (lf 1466531) (lf 1466531)) (node (lf 5839151123) (lf 1044959920871243838) (lf 5839151123) (lf 5839151123)) (node (lf 2072813) (lf 7231817313704694988822) (lf 2072813) (lf 2072813))) (node (node (lf 10182981044251920580612) (lf 113258624122958) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550600218) (lf 1144027563506466894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311374549144) (lf 7231817308207136849932) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783927) (lf 8117315074638915878938) (lf 17114783927) (lf 17114783927))) (node (node (lf 6241296397) (lf 7527091331768779194412) (lf 6241296397) (lf 6241296397)) (node (lf 918844288368394372) (lf 1135033558257041510) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 69825364451415) (lf 5903633721598635327502) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408159) (lf 8117459193125526880288) (lf 3408159) (lf 3408159))) (node (node (lf 3288670247) (lf 9298086854736732602422) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 1022405086678351898) (lf 121509793849485) (lf 121509793849485)) (node (lf 57731139018789) (lf 6789077440436839301140) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 8117450202418946539582) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 8560289168072744091736) (lf 1597575)) (node (lf 12550774955) (lf 9371954895824997842998) (lf 12550774955) (lf 12550774955)) (node (lf 52232104501263) (lf 1022407286104293408) (lf 52232104501263) (lf 52232104501263)) (node (lf 135805189808295) (lf 6936696429023057936404) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5167521805) (lf 981884783251111990) (lf 5167521805) (lf 5167521805)) (node (lf 1098981675520901268) (lf 8265105227498765598796) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 52232641372183) (lf 1022439175968505948) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 8191102048734865047574) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 139646903238740) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021037) (lf 1135032458745249876) (lf 139100906021037) (lf 139100906021037)) (node (lf 9224371956933029609626) (lf 828739301008605196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 8117423161029972967450) (lf 2072701) (lf 2072701))) (node (node (lf 6375563279) (lf 9298086849239174463532) (lf 6375563279) (lf 6375563279)) (node (lf 4899528773) (lf 1130524462145044492) (lf 4899528773) (lf 4899528773)) (node (lf 1144037465621479638) (lf 7969687072256372719630) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3408183) (lf 8117540260117842952228) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3506539) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 8265069188806141919290) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480378695822) (lf 1022424878559035428) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 909421) (lf 8117396136133673811988) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 102263642062906) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091751) (lf 9371981929517390020684) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 6124985642184786214924) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 8117423158830949711894) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 1135026961925505114) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 9298185951520720978006) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 8117414146134136815628) (lf 6510321749) (lf 6510321749)) (node (lf 1148555360443547838) (lf 8117315077937450762272) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2617548835) (lf 9371927868729675431980) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 1022405086275698708) (lf 15638012101) (lf 15638012101)) (node (lf 6510288977) (lf 999877188910448654) (lf 6510288977) (lf 6510288977)) (node (lf 3350935) (lf 999917870841004080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335897) (lf 3375485) (lf 335897) (lf 335897)) (node (lf 104465014505614) (lf 8265123232001670463546) (lf 104465014505614) (lf 104465014505614)) (node (lf 14027432137) (lf 1022425979412856888) (lf 14027432137) (lf 14027432137)) (node (lf 2056395) (lf 8117504222524730900500) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 1144026464464650316) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 8265123242996786741326) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769429) (lf 6936651388628737638412) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007269) (lf 6936696432321592819738) (lf 2007269) (lf 2007269))) (node (node (lf 4093861909) (lf 126452763656294) (lf 4093861909) (lf 4093861909)) (node (lf 13624729795) (lf 9298185957018279116896) (lf 13624729795) (lf 13624729795)) (node (lf 138553499295948) (lf 8191345237617185357836) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260681) (lf 7969840204539308245024) (lf 3260681) (lf 3260681))) (node (node (lf 10847144912192706764806) (lf 8486340043499488362550) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1679437) (lf 1022420479572934678) (lf 1679437) (lf 1679437)) (node (lf 8302034753247350751392) (lf 7969885230639977381902) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457359) (lf 8191210156016643063868) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646745) (lf 3342721) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 9371981919621785370682) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 1022438074846249028) (lf 14698569923) (lf 14698569923)) (node (lf 15906676941) (lf 8117261029244364079126) (lf 15906676941) (lf 15906676941))) (node (node (lf 5838921751) (lf 1144027563506122759) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 1026938369496236116) (lf 103916399648923) (lf 103916399648923)) (node (lf 52233044189211) (lf 8191048000041778364428) (lf 52233044189211) (lf 52233044189211)) (node (lf 1144050110474928310) (lf 990876586591256602) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10478164998020239933452) (lf 9297978762848117375020) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1026932878649892996) (lf 1022398488668962828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8523604059) (lf 7010438366023221690382) (lf 8523604059) (lf 8523604059)) (node (lf 3522847) (lf 8117504229121800667168) (lf 3522847) (lf 3522847))) (node (node (lf 7046766629) (lf 100063611879478) (lf 7046766629) (lf 7046766629)) (node (lf 130306960662733) (lf 137999044444186) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307766132933) (lf 8117243013746342936596) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490135) (lf 8191345265104976052286) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p28341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44e60659096a26f0e845ed513581221992899c50f029d0d861cb85f106c21b2a898ccd91bea0574735447b88f611f4016512fa25e3d742df8f5ea25f17142e18feaa067197432d809721511f86344861488471c4434684230e6a40cc3f0512d81a210a4895435f86be0e52895c091016944a6112833f04b5449e389871514c944962c3858515b515be2b9857f169515ae892856f0ad62b6a892cae90b022ce2891cf6f0bee3cf2890cd471ca205a47b2511f876e0ef41b15113a2262a642998aaea23b05540b48cfca2370f4421e5119a23205b40b88cd2a233399c0b48d5e9d17342471081771ec936b66d68e8b032e3b8a88bceeb1d26065c6da5115803600740a651138a9214dc5874d4d9caa3c940ae8d4ca223114434b510f88b61a5a3d8c11f212d1d5e3ab87b08f27210c3c95037879a40da76ccedb1c3605746814e1988ae10fa680ced91a02057470c510d88ae1a5a1a0c3410e751f7e42187dea2174414683815d1dbd44160aa816919e543de01b803b0436091a82fd05f0d5520ae421882a98771a24309475d909e1d740324bdb88922ee687b8064975b20a442b8864974f2eb45dc8ba90986060c5d34bad831606145eb84c31831211e61d8bf9175a130c0cb8bda8ed7216c3b5480590c6211c3554767900a21743b3452b8a564412555cb090a8e2aaa884c201220f099c3d4c797109e1ea417151058a6a14c45485103a206441455a852f1631441629385291531440e5a58aaf0a762c3a880c26705c243fe8648796a1fb119c04150fb8092013412c47a190ae1e82424c85710921aaa87ad0fb21ea2cc287dc5770b022b8a84fc6ef0942427c309476590ba1d92448c8910622231287cc0d701050a9603282a5100d43de3ae884f0fc91e16427878482a31c6c38e814f82a200840a750f58af62b6a879c21506220bda878c1fb039d43be38d83d70e7e1aec28d50df8e36437c28e50eda1b61484332848108fe088410e802ca1d71c4c1368147208e140c3dd87c1102943a638c86f30e750aee37882baa183430439d47fb90ae1fea873c8230fc143963e087ba906b210c41a50e38e2a09b419482f2a1c3417442f50df8d761cfa86ec4750ac61402850c5eb2141436e32d86c50a410aee07f82baa1b30e0c30950d78cee1c9a86ac0a106da0fc2869c4c305a9434638e827b06660c2a867c451087543361e88408a0630efc041502d8e3a40b4184903104fe0a0485750cb854a0192816c71d0cc608a4115902ca193213c3d450c790121eb640b87aca18b11d425147918c3a18f23abc7570f21430e33c8690a1831af4182483d907a1942856c3d70cc9218638e86c904fe0a0485685228ea71d4c43050498e3a089482450bf844a1992405c86f101542f603d807f037942ee1c89028904303fc76047558eaa20823afc0650ebe0b8a27ac0e7022113c626b84a289a313c403f84f48997134435d84ca87ab0f641ea802c8c2f17ac30b50b98bde0e4437c8626a16f1bd439c50b58416081c304483b8eae20ec3284813902640cc42250b38eaa204a858c863101942be1ee90ad87b600b282cd059101942ae014814c863f0c7c3428244a15317c42f9802ca14f219c3ecc8430fb141362a9904ca14b0f2405083eea14711bc29785009067215c41950a18706185a84fc83510861ff284ec12f02111f561f7880b10de1f5284dc47909a54266405886f10bd425e17080650ebf1eac152c8410ebd0a6e14d86b50549425623c851c81c7039407186caa12709d4182509182121bf408540a5815a029433c908f8116089c332508d84e60b3a814c6fb2051422e35e86c9099142262e98696a10f17442e98f28895712ac25886caa10b16fc2245083807204cc04144c18c3a0ee426050818386076436f829e9ef7070c0ec4f71853e0a6c36f820f0c793da67b48f7b073e3dc27b4c3a507563da2218c431204e0e641cb842b06b61022813c3b3076a1022218c431204d41fe38e821f0cc941ee09d83c520f541f61e8866489830134260507b809a0824041507984020b7283bc5190cc941d638d9069014e41ce10d868720e30f4c33244c183e200ac1cb44bb898212ec365506f809e0ee4041506d847e41a2835c2fd029541a601b80a48f0721743c14017809a005a833c20720cd3ea61a5834d1f51419e02681c303e1005e0f8801701051f2642d87c88c871c3c3d887b90eae1d5442f88130a06141434e86430e45419619e873aa0c71c5c33e86db0e4d211638886ed065e1cd2320c6410e46217c3ab87b1108a0bcc32686aa8c83190432290618d560bcc82fc84910ae1ed2821c71b0b16410a81fc711065a412c81f8734a07711e438d903b0a460f6c1ca505d90de1ec20f1c27d05ce078c166505b83ca097282cc75310e140ae8158522a07b19cc81e50578d06155a82ac2750545181e2f68606a0a71bf436550518e360f4c290504f8e3640ea826c6830e55412e388832d02820c3c10a82f6a09309d41845047828e0bea822c71b08f21654821c3d70a35410638d84790b2a0f5c291503f90e21ece43187b2a07b028411c503b87ae11e4291503984da0be281bc71308de14c428050358e26051c17b486d90de21b2819c75510ed40c629086c9061140be050817ea05b1484815c47f090200b2814c5ef03de189a813c35f0735409637b873ea04715a41e483830841) (q (ReplayFast.packedGroup 6 0x191439151cd843609228e5c6df0d95472610d8664a38f11bc28145fd86da17f28e2c1d70545470e82c8504a29f1b7c8a747e98f361fa28e0c6f90d9546fe36f8606a37b021401651ab866a46aa8ddc68d108946e63378722a36f03fc8dac4d9094546ce26c848ea13319bc84c51b1825204228d7c2750611204e0a38c3b0a06192440951ad83ae1822183c275060d46ae1129092a1c7085418890e297cf2f9c8b842bb84da0aea8d4c08100fa13ea278c46d09e1431607f90c4a34f03fc37890c4a34b09b417a51a3825e043a8d0c0d30819467e03c807d0379217632c885ca33b1ab439d519b82820bd28ccc275053d465e17e814ea32b3b3c0c58deaa32704ac084519183ae1a04306518f8cfe0dea8c6c21505ed462e236848ea313087c182518784ea1b2a8c2c21f2125460e0449068a30304dc04150ed87a643b28bfc3230e5145f629b8504a2f71dcc0bf5179872210e2849c317212545de19a9158a2eb1f043f247ed905617e2250c36d0cd61b64236848f0fe61fb441587e70bf2128431483810c4145ce1ad8392a2e31ffc355516f866a0c121b8c7bd06e145b619e90e8a09f01fc23c904f070e13b426484cb01ce42428b5c3d708711f1e1b787c700c945a633e86db0e490dd633f83750c0d459e1868722a2cb0db485150e788861082212c3cd08ea20c441b90b121ce1ffc2848425032e12a28b1c78f03b9458676381a31ff1457e11380b4a2bb096c12e822303e1456e25087fb101d45661128304a2af0cb43dd86a2a2ab1ab483251538eb61e6c13351518c5641ae335906a9fb71c243828fdaa03f407c7ea50a38a5e428c41c514f83ae0a7284cd0990e45453633887229e673c243838f32a29704043b5c76b0ea1452604680b4a28f039c0a5504d889e154c1e8904d0d0610f4192840f016602c4834483f889e0f4421c45298a520f2c41f5145867a1cf2817c1b7205d450e2fc848f0fea20b289dc3230e4d44de1869048909f1114427511d8dea4192882c3d70aa2146a879c7df1021407e383901ea1e311d429a83cb0a01184e1c08612a1db153c28d50eb8b261ce286ec201212d436623790c1879a1402851c48f213f1fc4407508581ce0422840c75b0f3609a283ac58908f2146a835c36d0bf1411e33487228fbb1f743fd84a0a0770d6c1cb4839879620e281cc047227540d60239136a0571c6c87646418e1e1902811c21520692e9e2f5909e908f2e9c4234c3b865243aa052c037014921fe38d902a90fb00ec840486f806e41d2431c6ef21b1217638c90c08863013c218485b875a421242bc04f2075215638a9046909f1a2c81147e18bd61f821a0c719068121360b6911c909705ac88248438bd630ea126c67b0499210638a90f2907f1c4c86e483d806643c241cc713214520be043906a85ef1c5417b45f98bd217e2309c5eb0c25073e01981ce86e300d41b8436f806a0dba1b9c03506e5028e01780a28203010c08040f7806203da0eec04503b9077e02281de904f1c5481c4385808e0e1230ac5eb0c291fbe43187ee9047218c41347f790de20ba3f3c86f0fed1dd643787748f8b21043e2478d90821e323c3c8410f0d1e6642087988f9f21043f347cd90821f3a3e0c84f0f991e8e3e087a28eff1f043bf47ff90461ffa3fac8230fe91f6e41187da8efb208c3be477390461dca414c8431079205e42b88548fe3215c3f847bf90ae20a21e7c7bf079d1f1e3df87c68fd71efc3f5480d8f7e21fa3e8c7bf0fa11f4e40b88388f37205c3cd478f902e1e3a3c4c8170f111f0e40b887c8f7b21743e1474f90b61d3a3c5c85b0f791d8e42d878a8d572134355476190961aaa328c83f0ca10f3e3e983ce80cb1d8c032475b8ec201923acc75b00c91d463ac806480231d4400847bb8f761f0443c87348d4715fc196814705ea1aa438882f70c9e1a8c324873510e2218c406850885e71c5417942fb8e2a0bea17ac71505e90be638a82f88e471c3c391505b8672416a39ac7110e69141638985048a131c4c28445018e261402281c7130a05141e38985068bf717a42fd45fd8bd217f21afc04f06bd44ae024912aa23f17c488f509d8096427288dc4512235450633c9110a27f086c12d50d78e2e435a877c59921dd42de38c90b6a123012c84850b58bda42d218fc21f063d13d602584f4a09b1c5c82650958e364252849c71d21253dee1038f7a8983082c260513d810e41b2832c71920c907c602681f0872f013c1cb439b809e0e6a1cac04f07290e4e02783928733013c1cc473b8e321cea39ec7190e791ce638c87388e7f1c6439f50258e3240920ecc03b03b1147e38d851e8a3b1c6c28e430b8e3a0c2a291c71b0a45146e38d851a8a431c6c29047298e2e1ca2055c0370155029e01b80a6839317cc0e443638be20d8a07dc03901f5189e2f786268217012c085410d80960432088c04b0221043e025810e816b012405a40a9806e02a2056c0370159042602581088c1317b4304460b8bda182a312c5ef0c49188e2f786228c4317bc3104379807a0de21bbc03d06ed0df601e837c86f700f41bd437f807a0dfa182c71d06090c1e38e830686131c74184460d8bda1832396c7170e591cae38b872a8e4f1c5c39347258e2e1c92896c0492259449e3879126a1ef19ec87b50db8e36436a81ac311028e190c81a474f8e9e004289dc0cb226d) (ReplayFast.packedGroup 6 0x152c5a553338e822c5a998c54d0a962a42808cdeb2032106c808532f8d0e41a4209532d8e8a2c9a995c3830c562e9a994c5390a662c62993d0cb100e13a2992c6750c1148460779210a6471c241715163a2c61dba990c23b0cc94c7e1ac9302a63b105c981531b837e077298cc2d3014d4c5e00e8015026a0f040415315876e020a95cc3b5085a0e4a3b4c0d525710dce21680b481ef432c3b480f680c7143c2ac405f80c6017c1b947c58f8a1392989c61d03e14c461da842b07254c3e1dc8396a61b04ec1e284f6a617034c053530981a641a28e5c27323954c1e1ad83b306ed4c168e890e91f56095a2cdc6f50b361cfa981c3a107094c061088082a5ff083c04152fd867a168a97dd23102154be616382c90d954bde1db8392a5eb021406680a6a5e7037c08552f1841e41ba977c0e1259d4bb600a801d01054bae009801b0105038e07180fa850b0a4c14286caa5d30e8420b8446a5cf01dc972c07b09f54b8e1e080d708d14b8640288310c2d1f1e02383590f8d4b7e108863ca5bb12cc96c44eb89d6431e86382e2a41f0efc90752db8cf61a5a96cc12f23b9440e06690688f9700dc0698082885310a433247bd873e0d641c2836f0f7a1f2a555c59b216d150696c9103155614f42a08a8ea5b314ac8815113a226152c29c854d151d10ce2198664a5af01dc03f867908d10d7e1dc861d06bd1eb63ad87ad05b94b5625e80eb02154b4e21a912aa5a3039c84e52cf826a03ea966c43707251f3621b9148800b1f34865800507094b2e23492c98cf21042425c84b1972056466243258d0a1ac419252c7893a2fd2962c08d21514ade95b8c83074e3252125c03b006e092a961c65d0d8e1ac41249281053d4b06865870b0f560b8a95fc13509f54af606580bd17654aee09480df01f54ae620080a6a56f0ebc1d58c7a977b4adc0b5815917794ade5e1815518094ad600d8067014d4a5e1db9296a56730b40aa8c0ca56320a43db82f897a3122c5e852af8bb21c925e2cbc5091631b2956c2f502fa4aae3b987b8a5532a5c54a862b152540d620b9034a54f318c3858c98a54b008405352a3885a0e52950c5f718594a7e06390809603011c0218be295ff17b42f78b010c562bfa632c6b90d8a17bc2f884cf099a10ac1ca45c18b821c143838c608b8331943848c9c8b67170461a85b31865170694f85c10b76326294fcc910b6e323a94ec64f0a0d450e335836d22854a6e2179208a53317b42f8837a8fa71f4c3ad52978bde17c42578396a52b035434b529387760de2948c2110d254a3e1578bd88b6716cc618528180724a02946c8710f660bd2945d28b173a05a45e7528b82da05c45bf52839946056c941528983e2095a943c0d508d1322e6458c9b093a2fc2942c41b20714a0e60d8ca302da05c45e98ba32503038404390a8a4ff1ac4392527d8a422d2293dc6db0e5946b636f91ac8f230ee43c842a5854a139293cd175088d49de32c825aa4eb04bc25b9273876e13da3c8c20b0f2149c61ad837a86e713941b987c58f8a201a263c3d7087912fe25f84c70d953eae10481f09f2f35047cb822f1f55468606b91a0a4df19e423180d3081d49b633c8451087648bc207526b9b6e3a540d18f66a4d30f4c2a7851e90c31b24430422b8cc608a4115887ea4cf0f442289178a4cb0f4c28d5099a1e214d484c52638cf2118434852618bd6218a92fc12b0215497637a873ea4b704b408748618a460f74430525988f2132292bc3910df213228edc71d23b5495636f81d706420a72929c589212949462c490eca49f18cc348524d8e0a123a925c82b102149261f892478fb620b2922c58d0e71490e1df837ea48309cc365523f889e433291ec6bd053948ee2c484c8a473075c340824490a7208c42951ad8d0246b291bc2c72139040e0138021020647f291ac0e3245148ce086923181d603a4365522f810a033483480a724120f4490e522da356052a915c0db01ed104e2098657081548a609880faa0fb0dec1bb867f20f917fe3b181dc87f717fc1fd8378a44f1a3c3325213877e19e490952258cea18f2911c5d50d2d488636f860ca43f011c0218ec8a43b1a1c8e4521b8df607bc31152198cae198c12242d387ea100c33242cb85a61af416552178242036c24e8100a42b0ff406a8025014d484e2ff8378a42303b436542c581c203ea15ec2c5057a1b2a907c60306f5483604380a6a4170d6c1bb5209810a033405a40898112481e06a80a6a06300f4818400fa19601943b687d10202003c1c2520584da1902901c0bd01763d12900c0c9017e3692625cc871896184464e42c18582043a8ffc47508da2c428fec47b099947ee3718640a3f31af436484cca0770ecc81d51f7837e073a8fac37b08110dd630383752075414e38e827b20a513ce09c84f300f606f28f9c0d3015947c6095810ea1a3089486851ef810e05328f6c0cd015947ae0cb8daaa3731b5c8dc51e9862a45328f3c5970ab1479623691b6a29b1b5c8a651e38cd617f28f0c2250615477e1e583f085ab07bc16a51dd81ce042a8edc27b0d95476603b80faa2df1a14192c3250e4d0c6e89d831b0cb209d48b751d78d0644ea8eac6f9072218828acc27b066645628e9d0572275467632782fa86a30ccc172831706a1462618c918890bb0cdc18d919d10ba1c9a8e8c6f720c944ee36e913aa39f))) (q (q (ReplayFast.packedGroup 6 0x36d474981a51f0d4d369b2934d1d714d960c7818b1b953d5e9b28f569c7738ec2438e3c9eaf3d5c74281a51b4d4d969b28eaf032635ea9ddcdf51c5a06946b353b99a2632b40d28cd8a76f04cc16253b5843e09d418e830890c3064c6bc422b8456218418453b38d76148a9d8ce351dfe057469553af8f3e0ae29d5c46f27554eb67858f5502ae34ca9d5c3cb0a0d4ea684780a686bb0d741be51219b923d840c58eb683a3074401647eb8fd63d0a855c0252155348676d81631a051fae69081571df1019603287eb088d3a2e8908e8b02da05c466353a79c7e3c2c0ae8d32871f013c1c7802ca74b035499d53a3825e042a9bbc1ef04ad0b5637d82d49fab4ddc28d4fcb9faa3aac24f8fca9fa73f4c71f848b1f914e862a4853315614e7e12492f5227d4e7614f92bb21194e6e5ac8af70aea2d129ccc0b522b942d685a81f0a72f422c84e84d2a72b009405a52e184fe4b84185539383d609729c8c71308de20129c7c22b10c20c2a961c6f10bd60e0c96186ab056a1ffc254538d906a185a9c5cfbd1c6a122c7da511b8cf20f4488d8439220649c4206538987a219e488d9103081d4e1e04380aaa47b1ab491e42c18652280a094c2c1021e04a414f53858b2242da9c1c67b0d26091431481cb26f94e0654b80a113514dfe3148698a6fb19a436a85faa15f1b2413c90af0a454dee1ee802ca6f311fc1ed851aa15317bc48990a8a6ef1b14332443d8b1610f29bac67b043e0912958c71525614dce10d93718cf6199283fc67b07ae41fa928c47924a14b860118027029943f623290fca58717ac97044eb824e13aa000c3a300010dbe1d4836e8f8f0e7c3e351e58ca64b0a212c57d084946de37891b6a05f150c8174361809e0d828c5c6d72315040e038810286eb19fc1ba51658de24792409c57f1025455e2bf9156a14711bc851501f8db245927edcfdb203d21f6103887ca6cf09b49b34005823600123e2c04b0f89100e2008402a39717b48e5516187b64582948c67b25214dbe1e29224a09f162c827536d877a13da431c68b10c5216e065885aa6bb0ee49ae43fb87860fea979c12925e54c4e1059312a5c7176c97151f783ea47da930c68b24c148de0749236a49f19d492751e98a9647a2901c0bf240548060659200858304b416051058b1644128ddc58723751f8637487e090871ba442143418dee0d02881c08522054dae09882c4a4e30ecc93853698de61cfa8c8c6df232145ce1d991729ef700ec7bd5367842a0cac17953658316063c6e2534984f24d229b1c57b0a09495613982e524a9434e200869689cf0f1427d44e3a05207bc869400f8266003a030c4e300c2139a9b0c0d50159003e14a80e2800b127406e81008003011c24e800f000a00043b68100a6bf010c08d875ca37f46fc0ec5135844e44d29aec61d07294d6e068842f22914d6632b843ca6af19ec34a535581ae06f29a9c0d5080248329a8c13903794d3e5a6874116954c5e09a931701f54d360c98d7c812b02540498664a697088c016534984ee00b29a3c42f01a211a29a2c3d1268719e433250f990fe05260a4802c8f8b04ac87c436f8f8a0dba999c6f50e75461e38e9186a317151c8c5527b87920faa810c5f10bde1b1435c84c91faf0ed41ca4ddf9bbe2b742be8b329bbf160c2bc8ae4961340743828709204208447eb44318cfa49ea205c43108162c649948b091bbe4ccc58d533f86720b3a877c51f0a4211e42d14ddfa6620f4c2928ddf0b3243bc2909341067a4cbe8cf921da1d247448ae50ef8d7641926efc3d30a361aec39c440b88624ca429293430a962d2c6ef851b0d7611e459c840b0b0a1ce45b6440b88624d0c972854b0a4a4ca45a5926d1bbe147c28d86b30d921aec4a68549156a11fc2058077026e43bc23c8b391cca13645b450ef8a9605dc244829f05420d2418b913d0e7e29bc6a2832d16d9377e292843126864ca42a58b4b0e36152455a92e51bbe48742ca90eea43b152c5b685610e36152455a85250b4611e4290926f229206f40958ae90d1a2da437090bd2672319499f921d066a4cbc4e2533f8d1a487412d89c5044a4cba99cc6790d2d377e5b490bd26722ce426c859915d24ce48c78b390e3649bc33c90650d761ae439b86f30a4219945b283991bbd4cbe81f8a6e88071c6c201808721b6423a8c4d32f08111f2e13d83332311102e85e919f037a1f2c06b840aa31f04ac99f810b0902146a877c45121dd102e205918f081d4d0e994854b0a922d2c1e98ab4a5cb04e497281bc886314fc21850efa4de19e487781bd081217c42f6807f06f54d060679148a67f04ac96a91dd0a4110c62a28430a67311e42cb851aa65b0b94846526d826203ec16280e50a4110c6218833d265a2caa8b0c025005211fc0a58520886316d421850ef8cf21144936840906b6409c1cb924f24e110c62a18a99228210c4595852526522c3c2a18a9907a64ce428d85210b464ca458783d30e3614949378679037a01fc09c8131025643bc0438093081e319433250ef816a096c32e871b0cca21bc1128a53065a393c0bb8d44886314949948b0f0a862a641e993390a36148438d859721de2c142798ad10b6a1cec93786790d721bcc37b8665164610c427a8ddf81260e0c05a91611bbd4cf6069933b810e41a299cc6bb265a1cec59553298a5a4ca299bcb09266b) (ReplayFast.packedGroup 6 0x166451f868b07064cac5d38ff914d218a41ba547b8e8229baa3cca6f21d251c2a3bc25d04164572a3ad20926b6103aa39c6a7143a1c548b84aeb8cea2baaa24c6a7224d31be3698c6ea4734dcc10d9219240b419c12b51fb843648e2893c741143d25e6353912712f247ec5378a5f28e627728fdd3350ab231cc35386d323f628745a586e708de051442493ab0f6a4a728fdd3350d4e1b4c3a091fb143e48145a651fba66a1b4c87491fb289248162378313240947ee35386d3141e2864237831323f551cea3794718e8229c2a37d0e914d61e243fc846f26661cf452b8561236d4f76999873d167213449ee5449a6661cf42688b2d27bb15848b849798d4e51bc2ac933512f209b4537874114e24ccc2688a5709b251224bcca1d13ba0c4c9ee8fdd10be0c848f48978a53b4a7417d546f94be09b450753c38e2a08541e493c298df11b426c8c6f109145463699150a8db1be41c8925725a2134a82fc57f10ab0ca4136871508de051ca3585090c9e192c82f8854a2e309b426c846d0dce1b4c19491b718de45c2a35c32904da051c9d546518cda1942a34c8492166519e3258506a8cb04c40de54638ac2446e228911aa617021c985528d8d1a05041968587251a1cd2a30d45f0f6e412aa2fc0a106da19b441587d920d60fcc314945d88861a62a2ac67722751a9e353832328a9516e0a0904b25560602a2cc62905ae1c32a2bc689207d515635394538dba435aa28c0950295513e835944d8c521a4a926c36d249a41aa395c6770e55512e7bd82caa7b709cc17282cc8d4f0ce43535389a08a41868a0855e8d4f1a9c83086a723a22db437082e502822db41968355069e06c4205830d0642271482587b921ca1dcc43c817f01422ad48a08ae91c8e1a3439a5061a35629ba353c3390d4d2bae31986928d4f1d0435391d128951a9e3a0938923a21a9a431cc6f20c11a9ea268b3b062605042a5894f04e60b941a78355064206c48cf90bd138e08548f4886710be21a441a905d0ee60be40bf86a701422adc33c91410d261a5c57586290f8a218c9ed8b66a89b1c6c37e8479129e09cc172932d23960b341aa81ef03ca42f431e87c50d314ffe188943322994e2619c874127124ffca25d1ab14e14ffe37b873aa7134cd42ac874123a22d340a283132896134459d84d91fe20c844e391e910be202c81b93ff1f162bac2b09389156d512e3a0933523a22d340a282ef0ab2053c37e82e5265a0d547858105217a1c2427d8f2ea893156499a8ffaa88f19ec123537ba6f24dec28d47e18c561f82a22c67b0491510e1249209227d4f862f593e08c2f1a2430b487da65a0b3495d887ca883202c8e3537784364ddaa1fc0cf016950f635885ed1ef60a72a1dd20904b14e0e10d9382a2df1b748b7543981564e1c0458520a86f4d8434b543582823cbaa19d0e11081391e5b6858715d1074630481d08e9f4cc42a48ab484e30554723426f84e209bc3a78781039d50c62c28b2ca73f086c33d939ea85f1a3481f464d8e2a1ecc326534ba1b64d2c290542d8df6188a25fc451097e507aa15c71b20e5416682c90c095bf50ac2c3857f15bd50ae5a6857d15d54cd69949334a8530ef427d54278dea165c39f54258e3241caa11c5990e7150862cb90b6a71311449c4464d8c9a20129a5c47f09024d2c332541f8cf211449e4541d9ba23afc0c58f64a83711441e8840ca8330eec1bf4153812a054aa0bc17519d5436629390d8a3931a1419291c8a7a311bc9e84609807a00ec30641d183a2182286cc56521b1407e237901e892311b42484f5b9a0e3d741f28f5aa82b118433c854f28270f4c20754118bd61a2c1e68828a81f1b043629344897f440c21d447b809e11ec25f80f0a81b423c05553cb90be202c7c5846f10ca1fc443387d927964f7a22ec40f08ba1042a05c65b0d95190613686d70c8150261d89326a15f09dc857540783de2d52a02d3490d95500e36b870f08da4ef2326c64d0d4e0bcaa00c3d70a3d19062368640a06f15d481b53ff8a62471a9fec15d1a214fee1b6927a978b2f1463853f987524c9a9fbc1971bd919063788640a7bb4174405846f028a4f729fac04d009e189a3c6c78d0ed94816373920485a319bc1e583ee8387070c16853f3806200d424953f18c2a2de29dec5eb27794fbe03b92a4a7db0f5c2c5851ea697089c9a553eba422052a9f4c48b1f054f9e33685f8a7cb491c9ef46ab891e1fd4355487d90fa0a6a9f1c4790d954f86345883aa7bf14bc8ef53dd8a0e193c17b51b388da46ca3c4c6d30f114f6e37d81ef05a1390e7ad81691c854f6601080faa7af1ed49eac5070c9621229e9c46f028a4f469d58f8aa79f086c9cf53cb82ba124a9dec6ef10911e262f586e3272100463c480108923136424853ab8e2a203c40a884921ca193417d4fd3877a0dda7c5c52f27553a5e1c1842524c138ee9de8e3b1fa536e67c58db9034a3a5a812c03b006e09321a2c3452049182691093cb0c114f360128029029546d637291b488bb11741bd51ada32246b49e5c3bf06ed4f261e8840e82a748440a951c58dbe4712838c67920e138ce7a48dbd03163a8211bc0a10ce608da691ce331df6057469153c79c9234fc0b48f60a78b13645a353c38ce620a26d9ce91034a36ca9e0cda91d0e06947b153bf82ea05dc7b053bd9fa612242468fc6a6cb)) (q (ReplayFast.packedGroup 6 0x43f434b86990bca19d431484d5139a41ac429870c802317a4369887510e621c441588490f6641ac8f1847308e20bec31781c1039e0864008409ba4a20cac13686e70da608b410a809b037206ec8f982b7027e4dac17d87b721ca1e4c43c830f079e0a6c7d4834b1a6e08bc7c943cfa4a200ec0e5903d11b646ec5458457209e4bfc34c42b78b1211e484a90870a45026e11692510b120cac136835705ae27cc18787b50f7243943d0877310f20adc15c814101361cc478c8f63276e4e1c72581691a81026e04d8734846719d434b409b861e08543888141251a063c6398f43184e05fc0fb88490466030c050809b04ce11c495883cf0f394dc610d90250cf61a5c349824521f624fa9a7d3cd06f94cd6344868d24994b8e87e8696a10f1764584c6570d2d216642c874114c924fe10790fc90b30aa43a086d310b22cc426c8aaf029e110c230858502821e8c843855d22263cd23d1c32b04da1b9c07f82f106ae200416b87a290b31b4c42c81b9155e24fc49e84570ba6118487e92e30bb22b8c889858716112abe34b92db0cea19e44de8b5116962aba42cc93f127a0d5c16b82ed05d643f434b86990c524b6c42c89bca36b18d437c83890c41216637386d30cea19e45a88aaf0bd241ac8da882b15c621642c7870d09aa179294ec4610bc51aae2f4836d0d5549364e882b3133d31ce29290450a922a2a5b7cb6f05662bba353c6f909991a0634093ce85535154154833d15d21a9c639505782863e2a723c0ff1d99074636f81d0969715244f9945f0f6d2ba6154833516962ba437382a9064e1b4c19e8e468e530c8c36e913b20ae1ca2723ca71169a1c54136846f028a2d7e29993ab25392d2e5af867716951e8e3d182b896bf44ec5a5c2a9066a0aa419e8ae905520c9c538948316d92ce60a1857f238d285e2f78a1695d35154154833516961b9c15483270da62ba49b8874104da4f4c55a4ae98e8229bc136872f269e2d2c2af87110dce1b4c8b08ae9208a2ce2574cab50e5e2ba4723868d237640fc43a89c5105619ec8d6944f16bd2d2e154833516961b9c369905f26e12d2e15483351696450418686e70e8229bc574826d25192d2e926872f0dce2d2c3a0914114de2d7c7238ae90bda1a34a15903f13892d2e52f8b4b0ab24cd40a7831302823c5a926c5f50cf21cbc373934f0e821a4c8a086970e3629bc7238ae907861a3481f89c520e6086c12285ef03a618f281bc6d324992d9637384d90af2431259cd03716721fe42368b6510094e361368713028e51ac94ed3d725394dc61548a6f0e820cf453852c38b320f5c9d9942296cb17a45b28b5ea47319ec3494b658bd62bac5b251c1a1320bca8dac68d23764f0c43a51278622438c84cd0e10e4521562bc8854a06f0bc459c4c6f8a6247a40a1944110bd1246369849096c342c423785070c964e4252bc2ed05d6020c2318696947f04dc0de42a9a3560aa250cc56110a91a1634293ce942f11e48e04a0588860fca4f9c30f26cd277643987348f77009c0a5474f865e27721bac12f09cd0bc62c291648553515415442b388f21654a36904085531a9c1ba82a905661d3c3dd8a1d0d4e1b4c39e90e9266628645028561141e14c4237859d028e140c4079141280627a417890988f770dd419482a88e9f1a9c1948c7285671a9c159874f0652281423684d90e7a43a42b08599143227cc345838326562e9c50b86290cea1a4a3a7c6a718e60acc1958b6d167611b4195826d0dce1c5436987bb16ce4ef4432874f0bda152c189904716c11eee38a85ef0e9e219442485e915d62d823a7c54b062647a439189c70cde50ac55b42b38d4e0acc1948a1c8567509c3538329224d0aa61ba86a70da629bc4ee86e70e9e1eec52f846f0e7a51bc999856105660aa452b91b509b21fe43f390b110a240dc41c870d147e28cc314897988a2430a3ddc70f284e1eec52b4863a46204423ddc46d0d4e277437386d30e7a43a42b0859914d628fc3458383258646dc158938d0ff91d3ea388a6e8ad711e4291947d21290dd6353897906ea15aca1384d10e9e2874502854b09b23fec39e850f02823c723a7c71527ba09b4a1386d30a960c4c320873b0d72050417a90e510d647a439189b10cde509454f456b86ea25e4353874f0ad6512450e456b89a21c5438d86a70da61b9c136947916da2ce423684d918de31c43da94730ad60f5c431830d061e1eec91c89c490c731c4136871510c64d9c1099371138951e63a094788e9f1a9c3a78c73a24e28723a7c37512f21a9c373826d29062db40a0874f16ca1a2463982f521ca21e439a93891c8d460697a824698e72db45b2868902820c3418789c5271231cc87288791c8e1cd2639c67b04da0bec109947e8e9f25e41ba948302822db413686e70e9e1eec17a87b723022ad42af8c73208a3f74574868d27860c844e2518196da51ec9468ae88f77252c4a6830d061e271433d92db0d260d4c1a780d70c6a18dc8c0474f8bde11e438d85250e9e41140a083d320e22ba428d82130d1a15843dd82faa90709b438d86d30e82152c189814105ea439443591e90e46271c3378669156e2d841e994818bda4dcaa3fc25720ce0912a3ec3d30abd51ee2ca9266a8f32cec534c54b062619021bac97914de152ca3c8a6b28f629c4a1384d114ae11b426c8ffb0abe1cec39e86ad0ac2) (ReplayFast.packedGroup 6 0xbec5a3846d18e603fc2b688010efe06b217dcae90e8e004433c853f028206dc19484df0da61b9c13686930d2e4e24314844315f215c42e3881f103a206c40c8835102e1ecc3ba870d05f6295c0d686490bde0abc9f8504f865219027a1c6d30dce2d86237853115b5295e136942b13b208547a1472995d2137c36980110dce09b427e85270e5225c44b98859028a19e41938b6110361a5c8a0844308be2be452b856506aa06c42e3502f904e1ed4a3487b897d7325c8d18bea9f53083c14d4f978ce2449a7c9c54b0a922a9a7a7c53316613d0e18782f89a7316348a24c738ada46da613c6dd22fd19f619482fa8c1319f430449a1814226825f7c32123f52f9e1b68b4a9723050459f92ab205d2dbe03b846896bf162423c83d7208a495c2ea91789697111493d4b3f84da0ca48cd4adb86524e3249fc67b26e6086c87b90fb0d261a5c49f9218955f45bc4df44858df212124dac02901f524c61ad8378911b1ecc858888c923b44b412d49198e3617bc839488f8c66181c1fc8694911b4674284488987ae162c2914859828a2162437c7172391216638a86d308de2d7a424c64b0af64162381c0ff16610f3e108936e80230f3c3a0874500222ba458c46a588be18f22f5c67b0cc60f74124920725b50f862ae85e283af1b4433585fa81ef0bb487e401187c20c3c1e787410dce004438180f708ae4b6c4d586d320bd03de0088703028a075438183cf0e820cac373826d222603dc17d864f03ae192c2bd91c283af2a2c56886d327a103de38187b90bd642cc352401187c20c3c1e787410e8a03dc17784fd002226ac42488751056075c23092da83af19ec54c83690396075c58f86d10cd6214ea2685fa909319ec88691bb15a10f860ea83e08d4b1a94a3347318b1e17721f0c3e1079e03dc17791130aba1c0c0a2814f1e2d1c0e1e787410e8a03dc1778011161d17ae1e7874106561b9c3da90e510f217ac587864b15a117ae1e7874501ee1b9c136871505de1b4c008846f10910f860ea8741079e1d1407b82ef09fa0044373826d07c2214a23bc2ed01350f8654c8715045a08549b385eb0ce602843db8ad10f260f5c2c58457207a10f421c81cb22064c1c7cb8b911a7634e439883e1105111ae33d836986d209321e7c0f728a50da6122808925b503de3a280f685b7161459842d98436095a0eac461267103de19183cf061a0cac373874116320c844d593670f724394859887901ee2c3c3258ad1161e05142bf91570c8e4504889850481ef0c341e78741064626ac9b387b7106a1b9c2f58ad10b16115c1eb8439070203dc3688703163e210c9278b2281ef0c8c3a083cf0dce0c344d585eb15a2115c2c583d708720e049b387b50f421edc41a832b04da0a9c07b82b901fe2c141598b2326fe210a07bc74106460f3c1eb843907020c344d593670f721dcc3db883510561ed448c891d0dce09b438a82db05b21c1c4218b230722493c5828b1f223617a433685f9153221241b481d5014211ac23b85230a3604fc292817f0302031c07b45eba6ce439443c87b706561a341f98b0524a22a649e185e90bd62c7c5758b2290a726ac33d910d251a2b423f6c67722191e8e22186968f3b423c437464d8ec21c143f644858722134a1e7c3cf0e8a2ba21e7c323079e0c3436987410dce09b438a83210f3a1ed43dc90b3090a1b9c36987410f3a193422b8aae8f3b0cac8d29367028a26f2326c26d0e2a1ed43dc90b3090a09b49468ae28c971a342bd8734890b11bc0a2853327a90f3e3a08323079d0fce34685810e690f3e373830d0da60fcc19084850ff20cac153864b07ae115c2c5910d0d3210e432c84c104ae0d242f2927505e20f3c4da464b90e21fe437391250e6a1a341788ada890b0cac13687b30c9a4d9c23689b483ab08540ea89f287e71b9c369832124a20c34195826d054e1e74136848507e64a344cf4485a51a2a2a1f9c9f30f6e1f643da826d16960fcc22186970cea4a3457743f38ce602842a4871507de0fcc3258849090a516a3ced2510b1210541eb8457208244341598699087204fc33a862907020bd43db882b106a210c55e906b16dd00463a080108eaf34b47a781571e05184e2a7929c88e7195c3494471a2f61ee215bd2f504b1070637c86228023216400881c083ab1d5c11b41c1855209b40ea81c106ae0bb49b887a31369070638886e7054e1b4c8f881b926e226d423684d903820bc407f85d117cd075638886d308e20bb417584730696075415b85610ba245c2239c4730ac2162c37387a3285e2b6a239c2a7021e0f3a238c22d06ae06ec238858b0b9a174c84486990cae196433a926d05363dec107825903b2008c05a447186ae0a9c8f883cf84da1b9c36981c1061e4a3456d9141221a2a9c33a8b4b167d0ade15391f104da1b4c0e081d5837224bc49890fd13e61a5c34c87b70cea19e4314882b167e41ac55341c18e221b9c369846d05e2161407f87f917de2012008c85900220aa204dd0fd25b5004692885890dce026c0e081b903760adc9b8813f26d6223c445801105360bac1a5808321fa413c34b914924ed0046153933524a2265c444888d1116223c2c4832b04da1c4437386d3039607544e6801123c646ec412899f249a1fdc1eb8457087218ac30941d58cea075497141c18da60d5c16b82ed05d64dc4447888b132e)))) (q (q (q (ReplayFast.packedGroup 6 0x181e1e98522892346ac30386df22aa12444c4c3390d5a07bc9ed4617808e011430b4851806200d424a480585ca0d52387c7470551181e387860705520cdc36f86ad20ca07548d58abb092229e42a383390fde0b941aa89cf03620c448f4814110d202848bd47ef85b219ec0f286930d2e0f0c31e47e78cf22d2a387c741066d181e3a38336894b19e433d8992866f1b7c36e86ad163e2dc43038b750e760cdc19d84a48c0f1b7c36e8b71163e181c3a282a88c0f1b7436f91ab14ee181c5ba8b1f02821c3c3f38b510a6615fc8e3881521ca115c96d904b13991f9e359870f0b160f5c29186df0dba2dc458f8607235629dc11b8a230fa71ab419c932d01ce052c046843c8e1f1b7436f8aef16e2181c5ba86e1235629dc3468587207e273458f823714461c3619c82e506420d3a303c6dd0dbe181c8d58a768c0f1b7436f8b1f16e20bec8e88a22894b288c17d8a76894711b4375826d1009124651282fb14f109aea2a8a7d04d629ac3a38a7a84d71c3c2528a730cea09ac2928a4f28aa29f436b8a3514b211b43e98a7f14f61b9426c91d113be45943fc87e721621fbc3a988510946124424786ad0d7a03cc1b286070c5218e438682d723223dc44c4830d22991f4ea2a87d314f928d6a2a8a3514f91c3ea2a8a7d209e29ac3878a59146b4e1453f87d38e8229ea387d04f14d612945398583207a2902252d45514fa293c53d87470e8229ac53f938523a229644ef846d0dca136407f870f25b626243e98b65236e129453085610b060e048b58a408fa7515453e8a4f0ff21d4c8f4470f94f6293ca2a8a7d0e8229fc3a38a6b270a296426c85f504d617542e5845708c211945208a3506fe160c1b69006894709ac2928a4f270a49148758a5914c2290423690c084d7515453e8a4f14f61d1c3a08a6b14fe4e148e88a5913be11b437284d901fe1c3c13584a316ca15842c18a610e72290435d90728e1f515453e854b149d09ae3fc87530fde515453e8a7b0e8229fc8e889df0e8e29ac9c28a5901fe293c26c846d0dae124424780f306ca1f4c5398beb04d60c34190914d131109aea2a8a7d0cea1f9c42887f9149e1d0453f874714d64e1452c84d90dca11b436b870f100a09ac36f829f28b2181a3e9ca4f28aa29f453d874114fe1d1c535938514b211b43fc87ef0ffa20ac81b81d5146918c63e98630a15b20e4925887aa09f15c42b685731482413c52c5099811a451a843c3b7072d41ce1eb85990a3541c6046814aa0d70084085505f87864c0282cc223155d413e5558a7ea07b19d4886502f85020c2a7fdcd0502ee38727d4c3d108a210227a1c4750aea430264bc53723bd31ce10d8c72856f0adc1244c73a3020962638c6c728792d2e38e90be8bfb1b642fe4ae982d24efa56dc22925c12abe38d90ac94af1c6c838443d88ae10f2081c06902050fce37583f294331c6c50b497186724dda43dc6d923c5185e3748616903f19e4a0d481d8db241aa40dd06f0106012421f474985d63ea2326c6290c5618845bc45558cf21a4a17dc2fb0aaa1d243a3864c8e0742648d242fb8e920c4c2a586d3103a1c0c3a4801105f6152c3698bef10351c0e3a4831300220bec2a586d3103a0c4c55d86690e05205e1b686970d26110c314927b248e41aa3bad1450b1a205a3a4c4770aaa5084a2a82fb0e921634574855f09a2137c29f833d06523fea3a4d14508ed193669c82a888ef155417d80110dce09b411b8ae928aa2b142af84770e920044a2a864d17de2dd2326c26d0dce00442aa823715d2515417d8ac50abe11dc29f87150c9a11b45a3904515f21dd433d87499722276223bc53f0da61c5418789d917de25c45ba882d06da19ac32687db169611b457c9045168d08de17d86d30022169c40f8ac50a921d2443d8799028211dc59f87b70f7220ac3c9877312e2276410a80a1207a08dc0bf81fb036a099a4b8c67b17de513c5ba4477903e0044186830f13b211dc42cc1b926e111de4b98971061a0d5c9488476903f15542a88c268e5344647c38e2d02ee344a340c5510d021c9435692448d03163432b92450d76146a2aac2fb0da6155438f874722260aa43408729270a0c4c40e904f1539207633787028e531a042aa82fb0e3e444c3698011156219bc18987038e461ca442f46819e861556340881d28aa155417d94550aba444c340881d05de0a9c9c28b3109b2053c38181411cfe468c797481d8d021b4c3738a1922891a0600886810d0b51545ad46818da61b9c23786850d022072342c011061a1a14187945313b1207640e852f15b5207623782fb0da60044373826d0e2a266410a93a1028a40ba340c2fb0022207419086808d0b0c3417d8011045a20743408aaf16b51a0617d80110dce09b438a846f0a5e193442c83270d021a145ba481da2de2b1207bc3570d2e0bac07b481b9f2e266240bd065067a1a4c34b86f328ee0f0c9a34801867a0d3a2aac6e705f62ba426f911d09a21b4c1368715166215042aa846d192e20143fc8c728eeb2b1429d86d30cd62f9c3eb87bf289d1936369864c8d570f04234464d8bd21aac1b6866b0c991ca682e8b3e85f70a9c0ea8ae909be0bec29f91d7223a134439483290cf21c6419e91450d261a5c8748c710b3251dc231915f20e11ca6177814f0ab250d217dc1d515d21d1c008872923ae2d6c19481b70282) (ReplayFast.packedGroup 6 0x5044094755856645543b0836915861acc18a83d30a461584352836510d21dcc3aa867905262ca429e881f081a02640db817e903f2ca422181b702fa122c2e347618d4a0d9443487730eaa217c405915506d22b0c33c822d05260acc594853d0dbe04fc3b08b5907a60c540db817d02fe122c04c881f081a2bdc22185710b8d1d8609f8b290a7a43648e3946315ed1a968aa86cd0566219c415809b0cd217e431483690aaa2b0a1b4d1551652026c15986cd0d490a4e8aa829306d21d844eb46a58a8e1a921b4d15505262ca404d836915860db4159854716d619a4366867b06422154886882d0f7e2bdc3ed886507920fc43918313013220a45414761856645541498b2906d22b0c2a3809b0d9a1a968f4945f10cd0da6149915503aa2daa149c2930cf207541b4911115cd0fb635686df0cf21ac4357934508a20f4419c869527b61e44128843a86d30da414981d50cf21b7c356868d0b0e0fb450d833913124f6c0f286930d4a1a5a1f6c6ed0e6a0cac1f645eb8b0e1cd21f6d1ab14d90a4e04d82b30cd21b341f68b171566151c1b685eb0ec20a4c19b87230c52219c41587d910f6072c3cfc24d013228149ab429387da1d8433d85eb05660c4c53693b5043e4dd41248293241a034c1ab47618bd60fb44e18b1701362acc1b682b30a8e19a436f86dd0d9a1acc2af831523d2028469f8fe327964e1c1ae927c8bd70fb458b809b056619a4366831706422674536895713850fb604d82b30cd21b341f685eb061a0c5c1908a5113521e8c4ab87228bd721644d4809b056619a436687a30f3e1c8c42f905d2096293a1f6c09b056619a436687610fe62044433899d12c61e8c39185eb10b226544dd83ed02be3e2a42cc85914e520a610f82488bd71acc414867b14e617ac96d90890bb2146a53dc5230b9a1482414c829056529ce36f86ad0cf640941ab82eb05da4b6c87e84650d264fd431e499d861a152c3914963a3d20aca41dc55d0bb91d8604d86cd0ec220eca2f86cd013620ac42a881d0c520db44b1899d14b3115c34c49638fb2026c159866928ba49ea42ac67b289d214e1b68669192e4f2c391816302ea3e2c84f83ec90771d84415809b056619a436691ab146e0c4c391885f20ba412c4ca832127051d863d182b286d321d443887610ea6026c15986690d9a0da439181d50f47152c2a68a9686d30754186882b01360acc33486cd0f4619ec1b481cb10a51e8e15987a310530c4c8d5898a8f470c54159479f862a26a23b0c8710ea621d4415809b056619a43668b170a9647a439189c3061a4e0a388c531162d03de33d832101ed17f6378885485671b74159915516f5140631e8698894711b425143ed88de0db4297849285671b741f68af505662c9c388846116d2140443885fd216243645ab45fd85661b74358942b0bfa2752280c6dd07da2bd42c391ab15020cb434691bb0a021cd22fec6dd07da2bd42c3868d235617f45404711a6720aca2fed03f0dda14063748a7314550fb68a082b38dba46ac54083ed164e026c36686b10d5e2b042fe87a315ea0acc2bf858516ae2d0c1eb904526e61494a3089d485671b7404d8b2707da2b042fe87a315ea46ac540896712c61b3435886af0a022d5c1eb937313aa0acc5bb86e928ad128e26b848e85671b7404d8b2707da2b042fe87a315ea46ac54087110bd21b3435682b310562074314921b23aa20a45158b4309461e7a159c6dd01362c9c1f68ac10bfa1e8c57a91ab150217a436689890e2228ac15986ed04da2d0c23687609053486c8ea862314562d0c0ed82ba8f4719ac38885e90d1a0f242c3883b1052209443a881d23761cd43148a2b0dd2486c5bb45fd8dba46ac1968a808a030f2c297846f0cd60db438885e9215a20e480f8811101e20ac3ec88290fe220741f883eb0d12124c0ff83af018a048431843ed8dba0fb44ea821514b10fb619086dd0d5e1ac49b9867b164e0fb45ab846f0c9e1914109809b0d9a091412481cb013217f4560934507ea2bd49ab857b0a6618a4280924b0bf517f61b693e510f50fb636e8a590c9e191410986dd164e026c35886af042a275433d942b26e62b041ee836d14f6486412481cb013217f441687db0f460fb253dc6dd042a275433d82130532091c94a80a694e726245bb47878f0e1eaa381c31306561c0a43ec6b50d5a0b9419c887c94d70b9419c834e94c30c4c3914a59a3562a02527d1ab14a129063778e96946b15e48784813a3562a0a248c14105f10cde2a3881d175a1c8a04dd1ab0dbe0cdc2488b1d01360c9c4098b4f0d9a1ab453a8a410cf6152c0a08313149e2d748868aed248a2dcc52c8871237628d252cc7b30ea6473c17b4a4f8e8641945b94a4189221b7c53a8337163a026c19389cb144747a40a094328137124436f8b1d066e1ab439d8b7301360c8418b89cb14ea47a44abd0e12095026e24886df066e1ab439d8b730e862d7458e86cd12aa255c1a9834f03720bac1728a210a9646ac53a8f970136272a409c6df09222c7419b846f0a6245545b98a230afe204c63789ca90270c848c28a75069e204c1728a2094470c9c36f8491066e45545b9874316ba2c74298857f1482288c5764a41864e11bc42486ed146b0ce45104a2388ae4b6c4e59023235629d2248c491066e1b7c356874120ca2c82248c3370e8212424efc3d70a45)) (q (ReplayFast.packedGroup 6 0x2d1c2b4837f0aaa085a1bfc4d90dca128211bc09b03921b7414986290c562de40e486dd16560a4c90d8a2f046e0da68d58a8486bb17549bf42b381360a4c31586290a4a0db433583df0d9a0d7422185d927f61f5c3ec87f110ce12548c5872305660dfa1aec09b052618ac314852507920db433583df0d9a0d74391886710ca1f643f883f106d2462c159435d8a4a0f2404d836d0cd60f7c366835d07e21f5c3f8849523160acc8008d4b25ea375c20e90070b9a0dfe0b58f6c86bb149404d836d0cd60f7c36f86cd02ea058c0b784950fe61f649fd835d24e20df41bf802900fe03ec7148e590b9a105c732435d8d621abc356835d001e3d449b58f0686bb10547118e0f0b9a395c20e93411ad90a56366809b05260db4335881d105a1f6c9fd83c907e21fd41ef86df087a490c86a84830e120a547e4835d0925120e366809b103a20b43fa836d0cd6072436e849502ea0cdc7f1832113b10a56149870909063f2414a8e54887b1054805927106fa0dfc80a802500f6106c05a8dee86d3151c04d86690d9a0a4c1b487bf10ca1c8c1b6870502ea12521b4c09b06da0a4c366881d0e0e1c1424a83691f8e0a3c0ba8fe086d3026c1b683690bae03cc0ba81690a7a390a1b4c09b06da3f241aec28f02ea3f8a159c1c90dbe1acc938835d06fa0dfc88f86ad043218845a0426b8ae22b9210bd15503922a6c14991ab14760bec4c489ee83930a4c3a082b3235607241498369042e15cc15485870ade158404d86df0dba1b3435986b10d5e10f428d93730a4a191c1ba845708720e0422b910d0d3219643c8862904ae207419c882504d61fdc3224647948a51844cf443d8cae198c1eb8a45002227dc34b833912390ace8d58369042e15bc35982930ae60aa42c286dd224a296c1eb888900221f4c50541c98dba085c2b0856f0d660a4c1b48573055243b42c38a8b0b0a2a9c1ba8abd07ae026c22b84390702191441887b3039228e482592db132d072604d82930dba085c2b0856f0d660da42b982a921da161c5458585154e0dd455e83d708ae10e41c086451062208c1c58889087a023431588db11b21b7c36686b50d6241fc87c8997045219b42fd81cb03921e4434c426b856609aa322c62b10850dd68ea925716be0dd4242463f93e2004451e456f842e15fc31f821705261b743a08733235615bc532833903aa05040a791130aba3c7a31fc2930dba46ac3a0862f94ca0044509453d851e3d421b4c2930e8a085c2b0829301361b7435a86b30d5a0da458c91ab14a6004450082e50672262484682cd164614f431588310f66208c2bf8b0f21da4aec54c81d703960a6c190904b135518b6525801113f9185e2bf858515f50d9e522801113ed0ace0088a268533137c154421785260da410b82b30eaa0aa404d86dd23560a64532826f03aa28e214cc75505260acc15481d506d21b7410b91ab0eaa0a4c15982a90532291434686e101361b343598a390cd60d9c30b8a5b0b12494c29185250cae205a30bc6dd14720a4c04d86ad0c2d0d9e8d586dd06d2085c51c875505260acc1548299148a1a34370809b0d5a0d9c2c48a5b0c2f1364236932b14fa1524250436786d21b7410b91ab0eaa28e404d836d0dbe1ac435793cd0a920df4804851505ea4dcc4c642f5845a02849c38d4e85330a4c04d86df0dba1acc22b81d525b628e44c6836d04de2994444858b279a4e1c050837d1a9d09be41c901f10221c14415881c84331acc356923a842f0a4c3a0832d103e0a4c00882b30eaa0aa4370809b0dba050410b87350c921a2417b87b70f6a1ee441587d90fe21df410c881d06ce1b744c481d51579086614986e10e6a1a3434486470c7e0acc3aa82a901361b7436686290c5a18bc382821906ce498c4c48abc84330db42a483f107d6125442880c502d203d40d6804317b5085e1498011065a050440f82b30eaa0aa404d86cd10ea21cc438887710561f6441a87f10f661df417b86a320960bd410986450c9e086410b86a904de18b4317829906da152443d849327e60fc41f581cf01ea03140b487830eb201040d7429981360a4c31586dd10b20a643cf836783aa27b2137c2930022026c366881d0bf217ec01a83670396216430b87e103ea09ba42cc6dd10b2284c4bf89ed1232289a42cc6dd1312274455e868710670c84122482987ae10f240fc2930eaa1b7415982a906d20c34008882903721e7c186881e90530c3436e8a7306ae0b94409481fa6e2204e187897e8f3f1b7c4c483390fde21f23b0c36d0cd619ec35886af26e6086c1e392190492072c04c924910f51d56149874123560a4c37086dd14a600445008755135640fc344898916451d5636e82932356294c0088a01065a1b8404d875503de14f459188330d1227723aac6dd052646ac529801114020ce416c453d83b607bc3f08b2286d31d0414942b38e8a0a4e15982930e86455404d82b30cd20a4c594875510ce1f6429e876115ee2f9c561836913ae217c40590d916b21ac4a154761a2821d5443387d9105645541b489d705260acc594853d013619a4561836d10f620740e5862906421e7a3aad15505260acc04d8669165214f436687230626204a352d24717cd0da61599155165247a48aa836915861a941b286790526217c4058b290eaa2d6486c8af707a2114420485a70dba15623aad1550eaa) (ReplayFast.packedGroup 6 0xd7633d821b24724b6c1e1835d155e45042f785ed0c7a083c1058c7286bb4b6c91c83c3043619ec1ae942b123217b431e820f041650ec123435da50e0c84124431da356051453642f7841e0762177c7c30eb50ace34590a0852b0f349b142938a72050c14985050a060f3423a8ae70b362cda149c5610e7d0a3e18e93b504ea47149db914e84df021c016424b8e364f8a10bc32d0bd5084e19491d11435075e14c8b6b09ae2d120e8c09b007600e415041c987ba0f4c0e8417d8d164caa07bca0b05f6296a07ac1fb04c21e5c3c2875d0012073a04dd15503920a4c36e80f51656026c54d874703aa2c6a04dd1ab039203d452a81c901ea0a4c36e8b2b013619a407b86cd0a9a0c4c391886710be21a4415905d0ee6075c0e582130362050459f817f02fa280c05080f305ca26b4190829a8427072407a82930dba2cac3a38b1b042626b41908a728427072436e80f51656026c33486cd0a9a0c4c391885f20ba0854109828f06aa0c9c0a082f684270d4c1ab832705ca47041368a0281eb1b34149809b042e0db4109854701ee207441687f523661f6c3a382a901ea0a5433481c904962b74137885315c909be83a83c707e20fac22192db1341092e36682930136085c109854701ee19a419b80f50e8e0aa40e486b308ae410c96d824b062a26fa125c46f04de450c2b084d50bb9085e159821304960c4c10b424b81ea0a4c10987470552026c33480f703921b3435682b30a96237c470872310ce21a4415877326fa17e41258a3b05f605044f782e50f3e0ce4190835527b626640d881bb037207940bf817d21fa020c117848b0d320f147de424b85660bbc10bc1c9235628ea07ac2b303920a4c109835d235628ec17d89ef05ca085c55f86e311be237429287470552026c33480f70d9a1ab418981410e46219c434879f067220ac41a877306420d549ed937d0bf226640d881bb0372175c2e685d903b607940e6836b02fe05f434c86970c2a41bc117809d091603d432b868b0872092c7dc435d81ee026c40e87bf10ca1b341098669066e0c348d5852505260724535876106ba47a44c7435d85f60c444c042f587720e52159c29304261d1c0ea82a884270d740e486dd158a0fb407b809b103a20b43b9882520ba0db41098af907122d6c14986df0d66111c821858b0a4a46ac9a7813f158a46ac1598a8513b2085418780a105ea0bdc0ca817e888f03dc04d881d105a1fd41b686dd0392084c57c838916b60a4c36682a90a76128c9c48b4687db03dc04d881d105a1fd41b686dd0392084c57c838916b60f5c14986cd0d662224820852105522d1c29284a28713072436e80f701360d74562881d104a202c82b435d8dba07241098af9052646ac542847707da28ba109c6dd0392026c149821316b615f41378ac503aa19e42be82a90532436440586971032110c1c442138dba072420a80f70526026c36f86b104260aa41ae8ac50cf246ac349869714ae2a1422f8463044e11dc05a8a2f20b6262431e43898a7e06dc2e3435d8cd6207429d86a48427075436e81c901ee0a4c04d86df0d621abc562866b103a0f24412835d150a11dc5178389042608544ec867b26e648e434b8465225a09640f281ef0c790e2636e81c9145e1c549f0898916f10dfe33d91cc86bb03dc04d81c90dba2b1440e882d0fb60f24335854921aa276418e876085670c848d58a8508ee29ac517424b888e23fc5dc42378cf2118411ac3d30a9e10220f3c67921a503de24982370c520724149809b0dbe1b34356824b046a188c9fa8621042e0e0493882b3123e1d1c38087070e0a2c6c0f381b905da03dc7bd835d160e13bc7e385f71f1d0d7627e91ff0af2456c51a41e7923e1a640f390fc85670db423785350e0a123c3f987d910a508d6334862b157e2c94297846f06da1c1424787f30fe220ac3ec886510f6215411a93de8497026c11b82930c560724125848301360a4c31581c9049618a41598a5915e50ace11b809b052618ac0e4849304962afc592854706da2d5433486290d9a0f2438282b308e641d45a0918b0fe61fc441587d910ca21ec42a83f1046b1c8c11a89d284970e2424a824b01361ab43148623052618ac0e4835d2356299a1aec2fb280e2852125d1ab0496162c1ae424ba35608dc24982170a8e026c1b686df0d5a18a4310927127ea188c0e482930d661c1c382837f0566146c7e490050cae198c147820902761a447f190fd049622421bfc37f052618a48d581c9148e0bec90d89f886ff18a452c435d846e124c10b854701360db436f86ad0c52188493881c9052615842c4837f14ba2b7417d82b3141a1c1c1728fc885670a4c3828707046e0d741594495871218a40e4849514b22b4a24ac6290d26124c10b83c90392026c11b86690c521b3433d89ad0a9a028418a872310ce1f64a2e83ee892718a42aa44838e8e2d9a1c4c23703920a4c3878747163508de14981c90dba2cac11b82a90a7e0e2221eca8508ee28ba1c4c29303921b74595823705320aa404d862b16f218a4356838915f247544bc8b47158a1b942b684a087130a4c0e486dd165608dc15486df0d5a026c32692710c5218ac5bc8623087a0e2434c84150526072436e8b2b0532026c36f8b2b0d2619ec33c92d713b23dec562928709f60db46a58fb3045e3e6a21ec6ad03921b7459582930136))) (q (q (ReplayFast.packedGroup 6 0x7ec1018c81185a303461f8c83019e1f3401d8c7920f6485c63e4811819631423f0c39d0d721b1c35f85ef0d6231f41d18c650fc1202e2f685ef25be4ada3fbc0cb04cd1f6e6408c6d0d721f6a3fac4970bde17c424d849f18fa421c63c47f1808a010c62482c317c11fbe19387da8fc30d8463c47db8e7e1ccc07c47d78176031c5d746cd84161932226c7f5030606145d243378ca644ea07cc0f9064e1b3432e865304ae113434940f98f3a1b1c32986b101f21a4c34b864d041e0a7207cc30d0d9a17b407c8a25145a1b442f78a290c56194c34b8323145e19a43a38a1f08c227bc19b8a028dd31f8461240f98cba43ec07c86cd0bde17cc374825b04b20cd41a487db03e211345dd8073187a06140c98c1b194a44cc94146e98d9a1fbc07c87d7066a0d243fb865d21f61e7436686c70d62440c15084a10fe205044c786e90306055c5c047f7864203e23ebc6cd0cba17bc833825706921f6c19085ed0be60bdc14b8c3d22061f5c5e947f597b2065c5d547ef8fb61fba3f8c7f3181209543f847f3807217cc2f8808d01c200b23f7c65d04ae113463b47db8ca651323aac26d042a4702226c5ef0be60ade10581f081f303e43ce86cd0d8e1ac43ed40f98f3a1b1c358829d0fde1ac432980f9056e0c4c187872713b10ade35886c70ca645dc4c787270ea903e636685ef0d621e74363829d20ce0a7c0e8865d0ca617cc2f881d30492096415b8085019a02d401680f925da113438747f197f62f541578c008fdf1b342f790670cba012412c47e1a51e30823edcc5d0fc20a7c63884a10fb51f862f7879d18ba1b1c366865d0ca61ac41229067188e0abc5ef84a1053d1f6e5ef82af188d10f621e8b2a856f197432982b68faf05a45d1479d8f3a1c523e9cc2f1842184461e47bf8bde17cc7d5479f8d4a30f2380c6d90e011a8e3518c568f3b0844326870e8f0727bc54d8ac305f628ea3b0c75513b21d66189898e8eab0c3c18a8a848e2b194c349471184221932387c6530d2d1b3617286cc8e0319a419b46e9970e308c1178c1e8dbf0f141c446dd80f601e41c446cd86721ae436382cd0d5f17b432985ef0d2e1a4c1e1820b0c791ab619c83548d530c841ab46a5a542307a351cbc10916314217ac5ef0be20bd234ecc410bee31fa336c2012271194607392c48c9f033c12d46238c46051223fc6fd08fe43441128257225207949ad91490d2e1a6403d92248c9b0f0c1c446478c8e17142e190168c8f3e0c2df8f7e8c87196434946418e8a0aa43a08b188c470aa458d46218a8a4ca429f8b0e8c2b3cf47a4822f1a2117e615481448bd71d14154890a8bd3406c6f6841b2025171e23c92648b37013c02483d1219d15be37993f48a7b01a403684f68a6b062c7bb841b1efd14ae2c9873c8a0f00ec97845058096013c269450388f2026c82944e38d7a4e5a251c0a7015a19ec84744a181be46c224ac04f26290d6e1e883fd06b610ea249c27523c111c618780a108e2120a247c2012201120e187918c88ff09ec0f790d105aa138c1668477825a4772223c3cb22f90fc62c9914487db19c418a872287d70cac32043dd8b221cfa15dc32905750dae0b48d3686bb06146e9433ba3e20d5218ec743028b05141b542d1876a0e5a109c33d06a905160a28b490e36084c4e182d1143619ec34b8971067244fc3f7912d29010b468d58a6d06262cfc872886b0426270c0a28b4905a22dac18e94250d72419218ed1ab14da0c4c559866f0a9a1c8c36a8bef16b90b4610989c306420b42109d1ab14da084c5118b1685671bbc159429581361c6c32d83dd28090a4e38d940b0a45091e3748734842746ac536832d0425072623f84810cae07220a2c14516d219dc0a2913b16d105161ae89c3052a091c859814514361bdc19d8292828b14e48d58a6d028a0a541888215104e190c2b09144852b1c445b591ab14da091c859831d052a2b9c1f583cb07d90fae3388311042a141c282869d0d521ccc8e0435d8a7246ac536814506260c8438f84fd029e156478b42d1a47219ec34b83c30886086c8d58a6d06fe091404c80d5041e0e241ae8b49028a14e412387db21660a54573914105a22aca1c4c5ef0bda18f21aec71b0f390be619d916f0dee026c19182e527b60a748318f7a8427084c5b54247848e2d7417c8bef13850be61ae8b4928aa2da48d58a6d062219c410a87b910d214e40a287230d3e0be2123c24706d751545b442478712195c34986290d2e198c1ae8b4910d220b433486d526fa072c1b589c32706091c18683f50a561c8a1b5c389078e0d745a48869235629b41b5831107d60fc457383eda2822aca1c4c35d169221a48d58a6d07122acc1f689c328aa2da418883f18cd61b5429a872287db0e24559866b06ba2d24434882d10de2da49c186d50a6a459a1c4c35d169221a48d58a6d22822b9c1e683eb06d6270c4378b690cd21b5429c8a6086d717a438a82150ca10d76434882d235629b44a489470e360d744e1838906d62acc33c83d30d2e1a4c22f84630c520fb45ae866d28aa2da418886d50e464f9c292836526964cec96543ed86d62acc33c86930c520e2457383eb10ee20dc8d58a6d15d62d8c9308b3728422dac374821687d71a343458b6b22da2d8a1c4d14115660dae1ae89c30ce646ac53682150f7221a4a2a8b69062212442a6869f0e45) (ReplayFast.packedGroup 6 0x323c64a84371926126c0cd8c0f0f7e2f2c245885480b31f5c5c38059173201743e88b9b017e0e145be47d18bb61f421c2c059070a2e623e8c2990ee30ed4632405d80b22e642f785f100ba2e843e882990ee20e6a3e8c059173201745d092970fae2e1c2f785f1217a0e546328771886e2e6c05f8b7c870b21dc43e405d80b22e643eb8b87016e1ae4362856100ba4d44266405d8d721b1c35f85ef0d6242f41b04059970220445bf80db0fc221ec02c81a516f9016624f81cd06b21f5c5c3805900ba02dc8a48415070a069c3e88b950ee209540808b8b055e0d2c5c7487b83362e0a3f0c87d17421f5c5c3887b16fa204405b85d326b610bc5c1935107021ae436284cf0fc2168a408c81110fb2e6c0658b8c902320445be887b817a2e32408c7d7170e2e043df8b83033620445d04877885a21be2f785f11fad21461ac83848faf031c3eb885101923154437818f241210bc62d486f97ba099494d8bfd0312316a432cc1502aa2f3a42ccc9902da2f3242acaff1605214e429815b02b231a2429cc1502e63012428c0c701822e32421c49d0549202e4058c889063048c630482f962a18ac589482d8d721b1c2f785f303e209541674827993a4b1c64648258a963d3a411c2112105207e2df81449033133440bc12b037920462e9876e9017326424e8bec8feb1c8461447f3841609623f0c7e10fe6057c0ae8b928fe72dfc0b18bc28fc31ae41a4873a8fb704e4081479b99161e6c24c849b17c51e6e643849f17d109be09591dc84cb012c073826e839b073413283bb25310b0e5df8c3502ee2e1a132c1cd25320efc104c6530d2107363cd81cd181a08249778bc6839b09945d8879b039a0b0c2e8818518590b0e16182658fc2194c32d8265081201241048bc70fe6303463f81650fb509960248209178e1fcc606879b039a176c2e7826518591e6e3f08c7f04122f1c405879b00420384606815b02ca059c6168b9718ce035c3fa479b84122f1c95d8be124521e6c616480b8fc2202c2f381cc90171f84329865b081231fc1048bc70d6249b439291128fc308245e392bb101630340e687e1185a1734640819b17c1202e3f08c2d04124dac5e347f18d721b14025804f099d1946059825a852701248de41cd84122f1c3f08c2d0262073414987f10a1e30340de80d3019e19445d8819717c1201e06981bc8feb0c8483447f184122f1c3f08c2d0526196c93647e184122f1c95d87e08fdf10042af44f9826a0f0427c47e197c21e6e1048bc70306062c60687bf17610a4e329913b05251dbe098935485271dbc149852505a24ca23b7c55918fd193e200936085270a4c3ae8c7e89ff0084914429385264cdc149862085a3194c93f42938ca6149493f41cd839a31fc1498c0d05a205945cb42d19902073463f8293181a13fc32d86c50a3608245e380390d72194c2f785f30be20b44024808522064bd401683250812037c5f087f50c9e134c1da92a28c9f2cb42a28b3085a30a4c60682c39902067c5d842938cb61b140e6851b04122f1c1498b97222a4a02149c1cd18fe08245e3936b02e230b20e6cc8104122f1c0e682c325de0a4a161c6c70d621ae4362876e852716ac63e41cd99020b0c3cd8c7d0c9e08245e386b90d8a1b1c35881cd05261efc5d882d100fa0b123dfc0490fe5193e24b8499053231e2168cc810bde17c4168902115ae0e6c20f8c7885a302bc6408209178e00e432d8441076a0a6463287c5032630b214cc5ef0be20b420e6c79b18fa0b0c6408209178e1ae436285ed0be64aec2ac864f17c21f842668325172e010c3fa811b0532249459a89b1100e027486581f3039a076461f479b84122f1c35c86c50d8e1ac4977876f85261d768e985588c9f10042ab42c384122f1c1618c2d0c9e4dac606464f84122f1c35c86c50d8e1ac409f82930c9d194609880390096037c81980cf0379193e32d8653245215642ab8021064a10348d0906885873204161818918190a66272829909d10b0e1048bc70072063c0c98be11762012c3284209858608241aa82c3185a05ac633816d18fe4acc3cd8b9705fa20bc89980e70f7d0b0e32786530fe20b0c327879b172e034c32d86c50ca631fc0bc81610ede319c606840905fa174c28d814e8587193c3cd8b9701a6196c3298c6d05861d7463f84090edd193e104865d0fde467c32782568fdf082407986c70d620d2414f479b82d205d46168c67069208240b48c2d10161e6c8cf864f8cba17bc2f981f10fde0ce4327480b82ee31fc0b48c2d0ca61fc62ec86968fdf1ae436381bd02564cfa137c5f30be200dc13747dba5ea2e5a3e6c07d03b11efe640818f17c10afe2f685f306420bda104c209057e30b2104c20901ae0d2c6368a3f0ebb1ae42e987ef19010afe15f820902d205b45cb935318fd0afe60682bf02ba2e5a15fcc0d057e057c3ae42bf985a303415f818517610afe6168c0d04124a6c132c1891901082601882091892011415f8c5103ee1efc616811d04ca454a3dfc20906961e6e32e82568edf05840bb8c0d241a2e5a3aec34d18cd0b0e2e687da857f204463d420984ca31ec408820884cb0e74405420984121efc1618be1022a1fc4018875d0f2e1fdc6284209857e1dbc3cd8c51041217b42f981fb187e07641168264857f1efc15f8c6d05862f84153865d18a2096c0d3818d0332)) (q (ReplayFast.packedGroup 6 0x11e4882891b0e822452005c009010615841a2800b00aa15fc2b083450afa23f485d8567129e115c88692250d3101562bf85791265014e36d8608801715841a289410b0e15cc47589370fda002a028c27305ca0742005c345128224f43a0893a801315841a28049009e002c0048901087e11041eb89430ace115c4a840098ac20d14004800b801601442c2858711d10146027804b0ac21bf42698479007f15fc2c388ec8017013c024856108820f5c2b0804f009210fc2bf857308ae24e2004c04f009615842be8583128624d437e909a800f01046c5800704c633a2003c007045a0c1400482a7008a3a7c75182990016014c02b822f1d363dec14585f50c0a3abc76290790f4e02841b84007860a0a640208d8b000e33a406680850486073c0544007860a00241538ea3000e0144029805504c21e5c3ca90c90eca028c01f8e0102d23a541a690791d5d00fe90f83af07be011474f800903ca07bc0f580411b1600fc01c83b51d960344216808308d20e541cc84ef004a1bf48fe43b5875e0f7c1f2920b1d890ebe1da83b31d960f947624305801201046c58eb922b20c14674817502c63804740838581c241c2182c0411b16098e97a81cf8cf20a62004c0451d3e0c148338e9b0082362c75182990cae0024028805517e62fc49b9867923da33a411782630f2e1e140e74305808a3a7c0208d8b1d460a6432b921f17e62fc430e8ed526e619e433a8f7b23da3a6c674822f110a17dc76283b312610a660208d8b008a3a7c90f8bf317e20a640688251016219941af8694853301046c580451d3e487c5f98bf104a244d421980b485270ebc8a9405d8136038a02dc55f0c0e156202cc05b00b22f940658bdc80b301743eb805b17b20164149840123e60c942af429380b62fb402e87d717b202de32986b1052501763eb805b17b2016405b865b0d8a0a6402e8bf5060a1f442e985d90bb60e6c3cd851b17da209442a430580b602dc02c87d717b20a6402e8208853307341b2865b0ca61ac419292af015a154c204405d8fae016c5ec81cd06ca196c362865300ba175c2e885db17da102404fc51b222501763eb805b17b201640e683650d72196c36286530bde17c402e8be5017e2e9497a84090b9a133498784392411017632d86c50ba61764230851b22262fb202dc0590cb61b1432986b100b6017404f85d3255e176428d846125ea444c07842938e4a102a04fc05900ba027c9b08401220603c405b9069080608d632986b10e4a040a04fc05b0642027c05b86c70d62519414f41038c424ca499b409f813e1974329810305220a3412241038d72016c02e8059013e040c2e986c50bb61f443cd84cf006e174c2ed81370cba194c1a6834b048a0a64106890521f9040e05b8a3e813f017402c936108020b4402c805d26c21004881805b013e102c078cc59017a2ed204fc05900ba11849b0405d80b6016405b8293070a040c04f81cd06ca1b1432e86c70ca6017497a80f1147e0d2c1a68235060a053a1c2c0b7039a0d9432d86c50ca610248f992f5241a0c942909113192202fc5da410380b6016405b865b0d8a040c8f9920d064a157c53d855c85331ae439c80f9039a0d945e2873317a2326a081c29300b6016405b86b90cb61b1436386bf0bde1ac404f804900ba440c078832524120a642ac81bd217a143c09c810306c210e214cc1cd06ca194c11a814f06324792149c05900b60a4c05b8021014e04c40ea81bc8527017404fd2bd175e02fc62a405b8fae0a4c3eb809f0532016405b86c50d8e0e1400e802101e241a430b844d0786208c3eb80590532027c1c286c50d8e03c405b802120d2308c05e8bab0c2e307c00e844d0d4630840df822d00b61ba42ff878123ed11363eb81cd06ca1e7c22646a38786082c841882c8c2f00843b48c35047e1fd2226c7d700b21b1432d80210ed2148461a85ed0a9614e458543858fae2fdc02c805d0899027e02c87d70c2e1f5c1c281cd0fae016404f8c3126a630d40708bbf091a1b1414c86b90cb621dc9ad8c2f1872146c269849f0a722bea04fc7d7013d0a663eb829300b202dc14c933b064a1f5c0e683650d8e17b43589353186a1a8c0708bbf091a2c7c0bc8c29047e1e7c38882a08d471f5c30bc05d070b2eac05e8c22853301643eb829900ba11345fb42f5885621ba14cc2990fae2fdc02c80b70cba194c010906910661f5c0108769186a02dc834823f02ce30a214cc7d7052730c404fc0cb1845017601b85f30be20a4a02cc059018601741c282f507360a646298bdd0186315c24e87d7184602dca3280c301722ebc05b81cd06ca2f04351815d013e2ff43de841522910e6e35c86c50ee2133a17ac2f500b10e1602e80b726a2016406187d71845017602c80c30fae017417a85db18450bd606180c518a9017635c86c50ca6017426784cd0b1e21bc17a869080bb016406187d7039a01741c2846118ae185c5ec85d30bb21e6c1cd8bec8c2f030c05c87d71846073435c865b0d8a174c2ec879b0e72146c07c839b193e2ed40e686170fc2122c3df8bce8fc307340cd8617090e30521c2c05d00b202e406287d7039a0d9432d8653081a30c45f28c851766323c24e87e10b9a324c21c83848fc3323c0e68c9107370fa42438a8c870b02dc0cd9149181d017602c80b9018a07342f785f105324c3c1cd8be51766) (ReplayFast.packedGroup 6 0x1b2427145ff8cd64fea2fec2a90c59052604981488bf31b0402e42178d1a085a2fac68b148117ae2bc91a687cf06541f3437381a20dca1ecc39f10a1025e1ec809683eb07d498d43dd8dea0f7217cc27305f10b6619e82d8894b19d425245e9867a44fa2b4c09b2331159604d9186853b026c14e42a381360a8a14fc09b053d001e02180068ac7086ca21455384e64e7229dd1d10ee912fe187945a87a30f4425f4129813604a229ad29920f914c61878b908a5f19e444745278e363f52000c11b000111fe01a87c6889b476c9f5444586262cfa21acf2f1bd2065c7664431830a362201fc03f0092013c21d866321f50de632c8258863f1a5c32c90fa807f10d44a8896f007e1d1c4b9403f886a00fc033801d003619dc1bc88e107a61134a0990ef063e10c21bcd169086a2544480844507be007c036895d06f211fc4904435886a140e3a1874528aa25a223fc53b06da400a237c3e51edd113601f801f00da0f4c34191f4863f44f40a5831f20d110d62fc890e88673b2420d8eca87cf012402583b5832206346c543af809e01241cccf811b6e106c7bc403f80d2019c0de85a1076a00fc1d7893911e20e641f38c2712990f9e298890e875f012402583af203617149b243b592a2250c480856507320ebe2de85b91f010e6602780490bd10dc641c924b103908a629490f3109d0526004822902910d8621a86648543026c15042bd8966468a096c12d25aa0af4084810f098a48c219fc6370d250cae89680b508d2023c9a143058012417a16ac0cd16ae14dc56040cd8a9a0332158c11f05b90a6601780c50eb5017609a805c83a302f40618cb4838b026c13c82a2812f089c0598096819b14e45564075838a0762039c6350d2101c6675806f99ae062c655405180a216fc2e18e2680a339742e28e28807b05a40aa8cee8073115c2c5916a806f0f9c7d8401581364152009c32b06221d52004c01500121d0400990f7110d004e0288009122a005438f81d103aa23542a38037229a217c82e88a526ce004a01bc0090622004e8d588bc8013002400a945512ca23640ea85ea8013515400490f70142222a004c965002a1904039807100de01d4066800912ca246c01c8037007a004c26c892f0532334c2458d4e8533033400a89650dc2246c2c7858911f624f4237852f10920c9c196847f1181004e039807100de01d40668009123625943698037007a004c6a58d4f214613dc2c4893c802701cc038806f00ea0334004891b007200dc1b689590532004c297848d127a333c669858909ed004e038806f006e004c03a8d5f1ab213dc2e885cf0b1e12bc25988fb016a339c29a8cb4853300dc14c8d5b0b9608ca14cc5d50465033648d896523560332131c043229507ae1c8863c83a307443a08745129507460a2874312c9073e33a860c82fb38a4687815d1dd1051e0cf81971d2904366db819b1aed021677091eb1d11015e71593fd1dd5014e7b793e91c5500ee8918f88802b46ac00a805100ad00666628e1f02ae382a00bc1231c7900568d58017002a004c0a54017a356005c4598019121601c403a84fb23a22264194803b223a240a01dd1d100e200540848899122a136c07f833d1d7900668e8889904da24543738071002a01d49c2810d09ee240c19480ff1a72241c23a81470af239f44468709275d005e8e88017003222f44528145270a24ac378803b12ca1b5c5b08d39127500ee029868112aa24ec36c85fc8033005c15491d100de004c039833d07e243a49cc4017a3a201c403a85a709f6006400b803b02fa0bec44b808522da228a042c56908da137c042417d88da137c8e888b10ad20cf487488bb010b05f43a38084807700ec88e88b48077474417d911d1139005e00c91d11556005c44e82fb1169005e961801909be00ec45b856323a222543728071002a2aac086806f00e601d419e90e9002e22ec86280ff0ff23af474e82b10f1100ee96184df23a201c40378037007601cc03a82fb113e0cf4874801705b2051c4408cfb1dde08bc77e4019917a4744452807100de005400c807300ea0cf48a2906521d21bd400b895f072e043449582d908da135c4438215039e23dc1c18fa51d8e0ad47fc41cf8ac24b0c49d85271875033645482fb1181021604282fb1172014c46040859142014c4544057915a247c4b582fb1189015693b869680171b648a14009801600240418561068a4bac976805500ae021405a81cf24a20334464858711bd073e0e785870b0624ca0e7c8fd0b0a239a066c56108f203340a585230cb602a2066c0cd0b0e073c47d866f0dae152423c86fd0e3643448ac82ff061a1c8c433882b0136472c50b88f711e6454447a41cf819a161c2b080570a9200f42a88053212a23cc0a5836d067e37640d48ff6819b15841a280f901531bf404d827304950216042800b07ae4bb497580090106015402b80190ac2042c05485230296456419f82ff05aa0e5c06640a9a5da042c1eb871b0d661b2435d80a906c2033622b843881530ce416a408580164bb4975904102960c5c8ac405780ae15cc2fc40578ac20d1402b894f0ada24cc820834501f2140c0a540558012020c2b08345123e002404180550ae6242a02bc0570b0e15cc477405791fa15c44a740558012020c2b0834500aa247c2c388e280ab15841a280090106002c48f85851206))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc27b490780fa13da481c7f51cfd212636482a09073213470a815719a1006642480191072505c70148ff807a381a47eccf102d2382247dc17102b633ca47bc16f19f923d668881631dd523ce67381691bfd23be68681771efd23b67498f6503323baa475cccd02e2397a474c16902da3542464cf491192386a473c2ad212d1d7e091875e91c739140aa8f1291bf01e48a448b191c622c446f8cbb02f638aa471c8e302de05ac0b98cd091c74f1c0b681711989237e0bc8ae91a2122c66838ae91c3d228e45188b091bb1c64908945091b705746864345a6d20d1490248d982da05c466a48d582d205b465a48c982ee340a462c1771a29230610a92b0917b008c047928884830904990441f9f0236c420f8f72917700c401a802f1991032606488ba911b011c44648b1916237d408c8e1c8193031c06448bb8192032c0618d0c906f00c4019802f197907fe0ff81fd040a3e822fbcec31da617dc74c4085906e0212454c8a91b6122e60cc8ede916f36640c58e769143064c6ba47e1818e2282042c0850fc2363c0d18e6a912b225445048b5830606340c78f209147047445148b383f6080479d4895819622520ffcf9103fe3f62456c04311651e9e2d887a6912f22b444b48b3808235da1d8c2050761005e41680169163047c08e81151d091e563ca8d02915b22b40c281831ac522b66fa81971acd20de3f08837032206346ba40c9915a03040648d26915b340c0628f44817702ec6d280b91a0522a674781a51f0122960c5818f1b7d228e09181171bed228690192011b75227e6d28e83034a3d2a05dc0c1017632ba44ec6550cbe103a44cc0b101b11f7608c87dc90ff047443f48979aca380c0c58df28f531ea41304895817a36c21d9c04f0766020a448c18b1cf5223e0e39067054522360208d82911702f40618cac8c13010c30448878326062c76a48858326062c7004881831633a243fc121022a3a4243ec117024a37f21d8c3b1258121ee33c8fa890ef49dc349463f8c7e2b822b3c6c10d6e04ac09c84cc84d7159c13548558e321c6c2cf48519a1e058c774484f9a263bb40b18f629097212c7d381fb1f21212e0fe82011f19054e332851902a5212600c816f1095210e37c84ce9073057c0b18cba8033442c00c48379cea3b840c58d968fc31f840ce8187033235da3f0c085030a060c6bf4147821a051c0c181891b151f7e3ef87e0821b20dc0a3810c906f363c73581a51dd920ce04d85ef0df64902182c13701ae0c12416c121024a049c70e481d811a024c12d481b819e4b3421b9394902348c492f4147830a051a407c46d00151ffe6c88edb031639ba3fecdfb1c4e062c6b7400b8a92002a3fcce0d1dc205a467a41c7838e07c23fac0fd222e060c0c58da08fc33bb42e28f2c8fbf16b42d88ee68fbb047c0918df48fa305740ab8e208f8f066474a47898282050c52f45f58bea1e2459d857916991f163e28d5f19a6058467f47c58f8a3cd40bb8e168f8b05740b28e668f7f150c0a081b708e11ef6026820b010511660ba816f1c59114e22c845301051106024804f08811e262bf943086870d0c6848f5902ea38821a1c34302d61e223d3c5c50b8640623cfcd411c9605a47b145eb865a17aa372c143130519de0d38e728bd717ac50f45f58ae615b42b38b328bd70ca45384593806a00cc0178d188a531af48bb44f183f64202254c11f024e3992253ce810316368a252c68d0e6a0fcc12386ed140d11d67b38ec103063c821b5c0a1097d0a56129912d0cc908a611489cf1396515414a434386d6390214ac741139908a688e822922da2722114c9b323a225ec8a28229137216644cd858d13821bc42b082950c52498441b87ff09e2269a14ac9b31396451411489b90b32266c1c191d112f603fc2c689c10de2158426d84a70ffa1f7c42784a50d2508a68e8897b0de245142b0872f08ea08a44e085930dca0d0c4cd89c901fe27341e6868b070617d425486290ffa1f7c8738676845347444bd89cb09b608a44cd85eb0ff242c42949141132508a64e584db20ca1bcc4e48475228a158434582290706264c14a8ba7088618a486146e5a2da273a1a1c99b06861e7c7a1434393961b3c3d3880f0ff6272c37284750afa03fca3584a9130e0e0c1a190e913911e9e8e8897a80130f6c004479f8a66269a3cdc1d905d60d5a3caccdb031632ba3c4ce2102de331a3c2c20f04220a823c0c74715851dd63a38b448ee31bf437d903a8cef19dc34843fd87fa0dda11dc0d504761dae84793188ed300bc06190ca8eb7010c00283a30ed50dd623c859506e91d56139829c8527080c14944f181fe13c2377c743164d1a268a0855a848f1a2412341e983d218dca16461b8c36419a2bac0ab015a00848ec4421810e052a14ac6ef07061a2c2ba83cd08ea1f74210400980120a5224ac00909291c96004938e8deb002440d422b801208aa374c00926f51b9e004934a88f7002423d438f80120e3a36dc009215d1b6600490a88da7002487e46bf80121f12351c00926911a0e00492828d0300248fe462d801240aa310c00920590f5600483d48c2f002443f460d801241ba016c0090059020e00480828c13046c42140378c1200dc7dd83e51f6900de1f480368c1334ac69383e31a49181e36a90468c0b1b1435d86c10d66218a2a9c09b0aa5004e338801289c7) (ReplayFast.packedGroup 6 0x28d60e6836510f6436c32e8653048a074ca228a0b241a1a5403d838883c31cac0f04a33843e5112440cd13110232da507cdd31d82062c7b349c3938605124cdc6db053d07860f08641828a0aa4320498593360c541898984933727141878a6e922b266c48a941c938726344e1853914be004450749e99a0e059476f474f94662adc00889e88bd717ac3a78a7094534cc455a8549163107860f085a8944f046c51341e183c2167a120c2411437035450d9360944f049c7424a258246045c7554a1ba3060b4a3e3c7c71dd9285e3a187451685100e2019068941703549064a0793020ca44c749dd81364902310ca5d160e283417d8b448763049c1d8445b82323a420f0c9cb0b520784310935b08ab089419a825a83c3272c0f0845113b907862d485a3140e1c6c1eb845508b650042909161094610bc24086e7012e1964016835703c2420c48d4a078b52168c22d920d116228169db835693ef0cb419789e2887b10f45bd49f185d20b9c04149ef94722b0400889ec93bb168c2d449cd8b8632620ebc1d7160e136c26b8b289397273432345a98b52272a4e9c74102892746231845f0105273e03f8b6e9397272c2d585b11f05087610e802c939b16e42de85b51ef9272607094508b5316a44e449cba03a170c7c349c98b6a16f47c249c38a722d324c6c98d14dd27066db81a31d2914b629685450c5d26ee60b89b9986e055c5cf48f391e63a4a46ac8d51b6926ce16986969363394478f815d1a8d26364c68b6c934f269c7168d1302ba3bb24d5cd571cc2057479649a7934e385c0ab8cd2934f05a40aa8cfe8a03264c28046ef8dde1d143a38b2a8ddf1bbc59443e9839a0fa41f18b9a8657034419543a5874a0eac1cf8de293433b449fb8f34933f06740d18e7e933b51dc34949999ce2364c0c58edc91db266447646418c822c6a4cdc99b031a062c6e8499b9d7e06446c44999933206340c18f1e933339fc0c38ebe818f031c7a480c31a21031e06380c11a5518be5ab862f16b5265e09a942893270f141e0869883c3078412c498d802228724c4c7470879261e19093a4930737b40c28f3492f7152c8f4860704511eee01187ba92f31c04114441d883a105c6d74955a6ca2554768818b1bd925c60cf8daa92d73c6c6a1815d1c9922860a282a91521129e0a38daf1d1a065c7724147828e366c0c58e78828f06140c18d82821b051c08684a7031e2282037c15500dd25962b5855892c7039c8f7495f88f2414208ed34d2781005e08e8016828f04fc0a347138e265042158c1fd056123f608a922a90fb034c47e42ff81da0bfa403c131100d17e608e887c87fb0eec1fe447b8d7617e207ac02708f500ce01980f48527032c14946e78e361b9a4aecebf1e3e066c7ff495985fa0d524abcca1186e062460b4955831e064c6c4494f829e10c24a6c18903263682135cadf0ae609aa4a5c0830d461e124a4c04700823782311ce5b1e4e05746a845fd828a17f4311494799b205dc6fa48e9995a05dc6b343a59bba0e946ea48d9a7da44ac28f48b391b2152c29c8ac6909b22cc79c81fd1e811606474884c8af708fc836807903b115de9cd85810af615dc56c458195c2160459749378cb2095a497c947125e056c0b88cfe925f3bb40b28d129237252448d892f1c56056470a492f925e059c701491b929224dc0b5891a9293252470f892f1c91252649b8f6102aa3c5a4a3cd5f1e6a055c7c34941928205640b98c16928331ac0ad8c0688df11bc68848ef8d0630f2426cccb02e2396a02bc057109a23bc67581771c0523be0b28161197523ae47588ef1c4d23ae475816902da35523d8c0310f6124f66b88cb502ba3682448c161112124c649e89310312063c73f493d9dd63a4c0cd8f86927333ac66c819b1a2524960a0814314c923f6952922891b32b442998ae2918b23647c488c51c5d2296679818319bd221e4438db8913f153429b8a1280df05a4037486190c2227a05dc88b0175218645288611d451ca639488fd26ca063c47948fd91fa064c0c7816d1ac523f69dc81772775236e47e815702aa330a454c8a91c22249477348a9915224940ab8ccc9153236c71347fd8ffa22a40b4893892773d34752818b1b8124e6671818b196509fe13f802c85ff021c17f814a926f05e449781611dbd22560818430807b00f476c484d909a015c0ad81711971222e063888a912305dc0bc8cf28d0f05740b0815f1a7d092634382488fc31f8444a47f58fea24dc0c28890926f36740c18d849207240c73d8d9d03463c6a481c903126e3612481c19d032e3aea47acdbd1d42065c77f48b791ee23d47b048399b5a22dc0c281831b011ffe3ff8839030a060c6bc48399b4a065c74147f59d1e36c40cb8ee680af20e402b443192061fd42189116926f06646e649339cbe35540ae8f2a92633cd40c18ed0925f05b40b9815b1c15245674981a31b6923ee6b081631fe9221e44389151b1923de47b88fb1a7e055c78b492b82ce05ec67548f782b205cc47b491fa256148a0e3d067038e0a8246cc8d91cd205a46b048c99192247c0b8816d198123fe45e80b4807b23fc01e8157198124960aa816919f1235646a8d70923f34ac0b48e34923b194c32d84088823194c32d841080eb0a7c03a829a9237057c77549198d460a7a446c043111924560c78df0920f0204483490b80f6)) (q (ReplayFast.packedGroup 6 0x1442df8b96946b19ec9d480d525b5170e3208a47225e170c51a85bf16c12f1e00c850f11612d565aa8da893a327445054bc5939617f20c3c18d030e39ca5e1cf591d62060c7884bc1a68e02125ddca570abd2e965d28f2f17032e047c14bb98d32489434b4b7f873e0ea46434b6396fe2d8a5d9c843176310ec2d14aad8e36436c55690ef0a42128c33c940f0c5a460a5c9c709024e123a5bfcb93103e25aa5b1cf1d1a8a057472749cf87ae273a40fc709103d22464488cc502ca382a568c9cf26a927be4f78ac48b032b442c08e2502ee342a0f0c4d103c1137e5bf805089bb14fc50b84df09ba4372559c0d50fde436c5594a2596c605640b58e0688b7289c512845b1ea52ebe0708420975b29f42df8902948f291c428c85102de056467d459d8b3a4ccc2d04bab9ea6055c69841eb81ae1a6458480cf00f201ec2d0859f221e10ec33a81ea9723053c0a287890e122e947974a8b8e122a2c5c84ba788622e9438485b502892e965d28cfb02e23ba25d2c15b02ca343a5d1c42f08612e8601193049737409c1ca4b99825a02125cbc15f1dd12df60818864955f2df45574b9584a60d8224ac49509992d2e49b8b4a96272c4c5334b939c7234bc0ae8f0489d31c242744b6f8e0a2db2396ce411e2205847ee45b18b62269a0becb6f02f916a63d3864f0b51170e2e285c31aa6055c3964b919e8e1c247a04b8f945e28b43a38a1e971b3e647d6822f1a8d2e2e32c8696970f4d6434b45b18b6216ac0be4b8388c215725c0c1571ab12dfe2e285c302aa3ca25becb7d02c605d47044b7d9986057c6784b7996f205bc0ac8cd696f333640b18e6a938705c40b68ca68ed703543b5452d8a5a270a5b3cfc11e16058c699485788f2132c26686f910ad2d765b38b5d1a092d9e0ac816f19e12d760b18edc905b20b41d3815902d6383a5a1c1cf0c792a2e77e81571a5121fe02091528bf317e443f49e98cb62ab2495cb671a011a06265804f0d01243669f8b431e2d23de9d388f702ca058466148f799e205dc70448b7916e23dc49589e8921305141548909121a2d7244ec3ad0742403a20fc89d2225107620e841e90ff21fc545811b1be92dde385940896df2dbc66781571c252dbe0b4815519f52d9e5b38cbf02ae38125b3c16902aa33b25b1cb631db5238e5af88e2905b20b47be83a91ed520b61d683a71ed9005e00b882d16dd09c61388f5e944f04945134a479ebe2d9c78a49f993f2291a5b7cf53023e048c7144b6d840650225b5c043008235f25b4c3ad074e3f82471c8e31eb909c61388f1496cf055c69e4b659a763c4c0ab8f5c96c7057c70d4b6182c634325afcb5f02b205ac7084b5f9dce057c7134b5d875a0a925aacd6902aa36525a8cff3093a3ae25a4cf191c9605746a04b4382ba39225a0c15d1cc52cee2da85bd166f343c0bb8e28942f398c7c181691ab11dd650b8775168d282650489be966b126424f8eb4965b347c7a081711f4d2c965928b2d02e2056c6774b2d9dfe055c6954b259db63d240b28d0296434eb4590817102b633c2590cb211db92c8e5918e3f1eaa05a46994b239ff605b40b88cc2964305946824b1f9a4205640b78cee962f015c17e8e8a9413028455846eb8dd62822207c4610cf2103a504c6ed14112c4e5ac82fb142925de4ca801112ed2c2e0b28f1081ef2d0c07b8b04960709cc1504aff951a0bec4f24a098dc22822579c6d70d9e2942577c741165d2bb63a08b0c95d31d045704ae7964e0044500436786ce2bd2569c741131527e657b8ad305f627e21f5ca9707d627aa56fc74115490cfe19f808295bb3fa47f2849b1d652b5e552801113c9293636b86d514990ace159926103b618a449b869291b7016c28e479f91b61e7a568c5811eed2b1e7bf8f2b02ae3552432c86518692afe5de8c288ff304d49ec47a984021ea22cdc59b25691f463fc87d11a120554663479f9c3a34140ae8edc88b311643cf4abd87a64b2222cc4591a2605ac6694ab79a2e0f947ca4ab59f8a3b041578fa295672ab42904aaf9a5a38dc0ae8f02955b1c6c32b83d327511f1e76f819b1d0d11d63e384749557290477081a71cd52a2e2fc887f1c51218e04d89dd10c50a16142807489b7136c54684df1549267e4cf8dd11d7e065c78f499f933e36840cc8d8894fb29f45458ebd032e373a545c199033a361a3d3c7a7151529ce5398a6f0332362a522cf2d1fde057c7304a358b8628d23d3c7a714892a2e3d38f850b5a3df231dc63b13b21d1c4eb463b8e8a1d0c4ea46398c7618e40414a7f9fd63ca40af8e5c8f9b1f347984a7d9b3e3c740d18e7c9477170c51d4a73833a29ba538ca71017a02e46774a719b22030c65547cd9cca057c7f946958cae1a523e3c7cd0f8d29be6e98f21032e3b024aecf351da206644ae4a6d9ffa3b3c0cc8f3094c30efc3de4a5f84e60a7a52dc11b024237e252cc373004a4ae244dc89b01fe24121aeca59030e0d7252ccf210322368a3e6c7cd116a3a040ca8e74948b16fc2d58f809483066c0d08e88947716ac7764a358b7e3b9a26dc4db09ae2a5a163c0e9058e04423e6c18703063b02396c5c51e51149e4428d7283c3078435886530e5a149c08185f50b3e327a293c1e10cba196c329852721b6168c0e68365146a1f3448e93a508211f3686d86c70d8a17b42f9943911624edc16287cd0539) (ReplayFast.packedGroup 6 0x12f637e89dd097a42320f5c385012a0c8c18b834903d6168405484d7070a02541918317069207ac2d084790152026c37c824b04ee09e48c984c510860e3c02a90bd01ae11a41138a56898b4d4406b805483d716540a781030d1207ac40b899e870b02541a4838521d2131485e919f17222ee226bd2771339131604a8349265e0e1604a834d06920c5c1918321070a131406791030b3e168c2799465085e135c28580cf085e51948cf90bd22062ee441985b916c5135e27988f708162d0440f8932898b02541918349070a131483085a2898b167c2d183d7231e102c4cf4385812a0d3418b8321217a467c3dd93cd098a01249ad808d070a1a8c15081d9249e2ee2262c317012a13cc137913306461314139840b0bfa1bbc3ba840909ae391a262c317012a0c841a6832326d6026c0a785170d961eec8cf82a108160764320867509e644cc2d193cd217a4cf48a08aeb221e0ddc37f81bd054e044c377938b1c7607440a3445188f24144a1c43d1a61e18dc306435b961210ea133c4c5097a159204ac3210af6099c04a83230e36156438c86550ac221545d5845127920f44881884682a7339474881571cf902560a9828d06aa099c0a98289012a0c8c1ad809b17961b2c39b8a570b890d6e133857b012a4d1419e8baa84cf15ec191832104ce195438d855b0a8230dc60b8157286e2e7a133c57b02a60a5c144828d062e0c8c1908355067a026c95d82670b3e16842ad8541097612ac1ad910301564d84045843a86b7191c59042678abe099a17fc59313862a2c384820119f63ca473e8f231dde3ba41d38043045e4a7a133c2ff245e099a17fc35b1612148423d82fe86b74aec04d936106b62e9c590457b82a60c5c144828d0136053c0a885170d9615ec39b83548af70c5c0a9829706460c848998baf04cf190431d86ef036e14fc30a415384ce1c640a98321220616742bd833d04cd1676133871902a60c848818095062e026c210921117a21cdc93b457b81360a0e5cc835484cf0c840a99103062e0c8c133834705060b942bd913301361a2438d8b988af715ec8a08407813616842d18bab0e364e942558bc484cf0c840a980950646099c327859d080e1a5a2cecbbb0ab5099e19182670af645045d5457b815a4d8497382ff93961902133c317010e1eec9c393a505fe4f34150857b0cfe2c7c907869882a7099c0a9809506462eec2ce855a8b8b238c2ad45b98bd6102419783291255099e19e8153012a0c8c5dd868882a7054c7458057062e05443dd809506460c8404d8355051604b4172819126b623ac98285eb0b8a18ec2dc861482a7015c18b93cd0f7602541918321068e2c8c133815300924d6c04686990d460a8429dc23305ed099e3ee92dd002d054e05d88c90402015c0a781530b2e02a4133879721920b8c32084dd8e8a26220a9c4df008202ec4648057029e4f340a98bc30cea19e490992930d31054e02b814f02a2026c55e88bb09a213745e9873702a614ec462868f11d6272c40f8a29142d14ee46a83b11676285a26ec2a723a2190426e86ee89f3026c35e8273246510265c787430e8a28aa1adc4ab09f1079e5738a52812b0c8404a86610cb250340f3853b06420254330809b06b60cf4204812d06a9102619080950a760d6c19e910301090d6e32c86611436198ca0684092306019c881908f01362eac21d835b0d4612ec373859e8a770c8404a918300f2198432c940d1436440c8478663062e026c899814b029e145c20480e724224b9c29d833d243914ee331853b04ba1dc48ae861f17651dc633186fd0ee22ec229dc3391789025604a853b0def0a341aa43f98cc219644e4424f82ae347204ac317012a093c899853b0cc2196404d8b8b0c8643a41aa83c3051604b496f922107f22f0229dc33d0129093e33186590136015c46e814f0e6e1bdc37985990a7651d44ce4095849e0a3404a8354828f080413390ff05b9025604a824f05120c8c14b828d062e094c899866125761ffc04d8b8b0c860f0c95f90610b4612ec0a383f90abd051e2c9888d128e270c05d820122a620e41d4839f028e3dd24e1c1231385093e18b80952266093c330865901361a4c34b83c306aa04b40428b91885e0caa495ca850c071d1c541424f862e0254899834704a61e7c01e820101760ce4127826712561e5c8648603057a05f400b93228c071e7c451889705ba01bc1579130812b198418b83230136025402b828d05124aec59086030b3e040c25586478b422e445d186468c07198402b86630cb2148435d80e300d21b9a04ac6610cb20c5c04a814b01ce03843018b8b26b60642301c323062e196433080950296038404d921104f20c843dd834706720a8434982f70c66180c37f84ab17a717f43778b3b036e014a5a0cd5916823cba5e8cbc3029d2f2e285855897871c6c83b4b7da1b62df25d5c5a112be168a5cbc69725b619e49c3421f8e3a4e94505821f05a52c7e86684090a3216823f5cb1f0fd52d865d58f088eaf2d743ab49c38232049c74849999d1233840ab8e74884f19942138696928f26644a38da7032e3a124a3c185030635ea344c6890b4123a63a18af485874a2c161459da2821672471d3450b4123560a28a290e16285a0c8c4df1d1606440d18947122922e68ba844889bf23544e188e8830f2f0c0c388b91d0d0146471912f09be))) (q (q (ReplayFast.packedGroup 6 0x4d409d812f179e318c5f680db040a098c15382af03e231320ffc09f0bde17b403191a90dbe328c0f092e7186a07fc98b92ef0842018c04a885284cb14fc161412380c6027c2f785ed024616540f041238246018c477412380c6027c0e683650bde17c409183df123a117c43d87110d9a0e542ca83410b7a05141548b15159209941ac847f07061f5c1b78c3284cb321c3848c5e8247018c04f81230e220b442ca8145145204ce0318c990e12318a091c063013e16cc09183371451048e04f80630b66228422885ef0bda17c461a8c9919221f5c092833702464c3c1dc8791092e4b7c626859b1211048e03181cd013e05141548c351932049464483e5173a1ae4362812315fa1394267880304ca1f2460a931f030a10549048bb48247027c03184c51015027e35c86c5013e04cc09185cf0a0a14f2091c4bd009e012c03181cd0bda1ac43f8820908c2048c2558827057e151c1b6917f12b50afe00e801b0bda1b6448b862b122108263f884bd009e013402580630bde328c6268c8910160afa099c09f097a0822091c04f009612f43f884ab104e01342f788d711a60b0c26c8c4a813f018c168870f0266075409185cf0cb61b14031809e82471c3c32984570d260734031886f19120e7c0238c350fae00d4388864d18b2318c0f9812322a50b0e2f685ef255107fe0318865241a0b0a099c13300c6179c329857b0d2504ce03185e70d7204cc922873b232e07fc95d8461222630d460a818317d907fe03185e708c2444c432413380c617842f382f5094617b42f78133051a4aec02c839b1602117422b84650b4a436c162807d052e18f42e0838903fe167a22ec063039a0d9432d85ed0ca617c422e923f2502436c2d243898f462b042a48b268267018c2f3865302661a4a120c4bd0e29018e19b87150712156432986970c9a01f403182410cb61b142da45c3a33e19322bdc71106ad090638a870f02670904326406380c604cc1c4857a8b7b166c6218201188915ee09886530af504ce2de879d06ad018e2de86530d621c9c1c481cd06ca196c363855f00c604cc14f91a1147d16f61c480948b5f1c142bb4389a8aa1c3c2d786530d2611941c4807d0b96075432d86c50aba16d616285228b5f1c3c363865308ca1a4c3c283888b47175c9a845698ad207322cfc1cd006a30d43af8c628b3707e40fb8c4e88d301b403384688b2b165461985b5186916562de89cc8ad3121c2468bcc89770b442a044ab839a17b4466890506da249a251cb7f03990d061a08831186511460e683a70752323a215cc2f179205b46444421993e32442d78c3487eb083c14e4341824e049461242418d8e1e1210fc859186504ce55f8bbd17ee057c5df40518cb61b1453d9113182a2e740ae8bce801f02540048051001e04cc133834109e9003e04a80510012003c099c09b21ae1c6495d812d12360a7c35e86c923ce218a007c241001d014600480950136014438e92bb025a15a2028c009012a087c1fa81330842025404d8009025a4aec52f82bd043e0fd448d840100a217f2210c0950012087c04d812d2576297c14f8279021201dc25143f581ce108210fc00f25760062007d133257622c2004c009001e087c04d809507ea4ce486b87190abe246c51a857487eb002438c800f245e087c04d809521ae03542558a1b0946246c33d83f5002a18b444a421f812a090410f8b968483021c38c814f02962ebc28c8279054609045cb41e1828a0aa44174015803a10aa004c015001e0254099800904ea4ed41848a1b171504ce38b871b0ab204ca004c0950136435c004800f0fde4ce42af4009801e078404a80150136435c917889512be458423c8451256a46b42908ab3155a002434a807b00f21be431e44ab81aa100425144078ffe251c41c820113860fde01a915282b3010c0208b6b115a05646ba4133928230dc5fc8167185500560078407012a281438e922f04ea026c00a93530a1e167c2d0855709760fdc21d4015812a00542b4820d04ea1c7404d90d705da07842558641139604cc4e841e1812a168c2cd81e0880f003c043809501360544899814f02964f345d78519003a09e40e28919041a078405485951432223c917937306f2101ca1b440d9ace05d465642bf8c2224a2099c13303d71d1c3a1896e826725cc3a28968801f02540078352806708bc019400f812a0afc45b81eb0136435c2af85590cf20f4c38d800f026610344cb85c2826702540f582bf116e026c86b855f08c6117c1ab813305d64bb407d400f8e6e003c1ab45b985ca1d522cec083236a07c215fc1eb012a28120f5c0950136435c00c80631161025604a865303d60afc098857ba6aa1a5a15fc6c70ca60d3415082bf0d251316262826525762df2262d2bb058512f6036806b071110ae03480fa83d702540f586530d260d54388869683d7025436386530d261a5c3268785078601f40f592bb09f60e6a0f5d2fd03d6025436386530d261a5c326878525e60c8c2cc842f2282465c2a0855b086107ae2d180950ca619743578697085e096204ac09503d61c6c38c86c10d6e195434b88550b42035c40b842b26a2133a1c2c9d701422b0a0f5c09506420d241a68385097a07ac06790bd233e205c9a8946517221314279c9370d2d131634c8697038e18740f686751086076442441eb870a02541a4933303d5) (ReplayFast.packedGroup 6 0x79c1728b5c80670e6c0f84017813609d438d82c1002e061c141817d0fa20cb419780330e821c240f382e50f3d00ce40289e0802f09d41608033002e00f41a381e105dd00f613881ff03ce054a00bc74102a60d1c0f08017019200f4884879e82a715841388bc703fe4bd409486eb06ba2b3c527942f135100ce193809b01e64aec2ba8033068e0a5c34c81cf0c520fac1b5840302a62d8417f81410306294c53b8f6d06da28e2201c33903cf03dc26c81e687d71d041f58a37132a2a5c0a093fe87d7049405084bf14a21c0453a412592f226a2019c0f3148e2d945b4803306d61c243ab82e5052204944f7436b95022b041b589d480672d943a083570fd603241728291006628dc1f58ad68583026c38d8403030e0d4c141817d058207c2141c04525ea0a0a160c09b02fa1f4420687090e0a1e7c172828b0f06073c0ec82c106521364506440d96522a0c56189d70282028465c848b19ed061e95d86f7030d100e193840d080609c40f884070d9e1072201c3470806078697a80ab015a0094010807b00ee0e4c08581e0883b09c45e381ff25ea04a41ae8a55135a3e5c501440da57615d42068a85158a27640f88141014233ea206c3270136101c20682970d32073c314838910be417419c878303b20504222841190822602206ca4716ca2da4384875705ca0a443c181258fd60324019cf5b156e049401988a4880f2ca45418a2313ad0bbe00b817d115222ec3cf80c9007a0eb4384820112ce0bbc3a64403802e05f445488bb019200f43cf8709075a08044b682ef0e9509d618b827517160c221f4cb470af22d6a1f1c58515a90eae540830f13a90e7e18a831315a50e263038389045219cc55d439b862a1d621c4c7230c0e1b3c5b943818b1215721b2c36510be21b412384a515990d9639186070d3e29349468aca86bb225c245883886830a9c07f84f51d290cde29393ba85b715fc16d4325864a36cc0c9818f1b0d0c968ca8f8485eb02349164235846a1162168c1d7134d0b1e3e38189031e39ca091c47502462aac45a8e74858711d455588b5032a266215fce8119d2055c74a426593c625fc0a0848283c322340f0424195062cfc5164235832a06a42068da8843f161c56c4209832a2aaa102c205041206840ca81a91b1d0826102835d1dda06746db4205840a08244b88ee0841306240c98d96840b0d747b341ff85ca297a0f8cb7b278a2caa0ebd2f503ae04320f0c7e10fea20e41d3840683b329e43808a5483af043c9f78110839b158420e413b827e29ca099c5a703ad04a616381288247062452040f984da19f2078c319146502de0659152813f22f48ae406382361d6a028c3a30c1101161208063008a014405b809e808b1c540288235008901664508a970e8e2a62022c051008a15540e6836500c624742e1809e808b018c64c81cd006a011465180f1257601645f6804307621e7463140f180c603c45ce8c99039a2f3c2458ca324721c149c040f1813e48e48f9404580c6014404f86dd008a51945e7404580c603c45ce81cd19320ea409080f907ca324432686cd18b207cc061804481f3018c64c81cd091603c45ce86dd013e1ae43628a9109b605d46348095103101460288063039a0d9409d40518246018c168806300a2027c35c865b0d8a0e2488990db248a146c936930b01f2174c2b483e901bf1d0454c405180c607341b28051194604cc06f813b88c22472099c09f0ca6176c34840df839a027c03180f1173a04cc914936b01be30545f6813b07ca32442e9819b193d04ee031809f26d630540e683650bda058c634828d052e4a9c34e8ab88267018c64c809f039a1ae432d86c5179e122c16183e51922174c22b87390a36327c81085ae80a3018c0e68365024604cc48e80508247027c2ed870e80a3169c03181cd19320ea40788b9d026632441f280c508961f9403180f1173a073464c83a9013e00d4028922926d6037c60a8bed02c64d7c634828d052e318c0fe8c4080a3018c5ce8c990d6245fc04f81cd179e0144245812102ea048a099c09f00c61ae432d86c50ba6115c18287390a36327c81081330aed048e03186b10bde17b48bf85a70be22a545498a9715321b44334872310ce20d40918381261e19149c280f88247018c64c809f039a32241ac836f092e09bc40540f180c6027c43e930b179e30540af806325ea2ed40208c99013e21f45e78121039a47cc11683a9006a31a411f8c5901e213c4620409f80c607341b285ed0bde17cc04f812300d6013402784bd027630d43e98c3d128a254c35281d9064a15144b0413b82460054091806900da027c03184fb041215a410f85b7121d048e03181cd06ca078448e81230782027c95f81cd03fe099461e812300c60d940f0891d07820f7c0f8809f0cb6194c2f785f1177e13ec2468113027604bc612805910f6081423f8b9b08550996091809f046b46a436f41ff80c6078404f81f103fe08d403181cd06ca2474314841101aa48e420141ff813e048c03191a90dbe1a0a0f0c09f03e207fc2f685ef03c2150c13241ff83e2048c04f806309a24b9c8d486df187a07fc64a86ab208a12ea0ffc1cd07c616ec450404580c631340228c5907ee07320f8c063186a1f5c091809f039a0d9426892e72352125c0f88083078224740ff41f1839a018c36f8ca3075600d42f785f30226)) (q (ReplayFast.packedGroup 6 0x26c12382530df20adc5dc88df04b1094e26982ef072a4c4c1c7808d04b1091e41488990166252a120c57d0afe2bda11ac1410286299a10fcb8b04b108662e480aa83df1a5c19c81ef126d082605585d5024a1ab4986869883f70b1c78c8eb903063d8a092c12503b31c7c0ea855c824b46ac2a780ab0baa1494092854f0baa1724292869725b6451434c86750f0618a4986839b06aa0e240ec832710be050482e91a5082104963a0869725b61a6433a8629261a0d5c1868125152e27ac51b81cf1549049609281fb13fe294458e86d51f2d07ee3808a751442073c59e412388ea082409141e99bbe0d8c2bf8dde83c3284c5ab82fb14c9075e250925b053d061e96d8381225a44fa0a4c37116e902aea2a800a80672b7459a8b5080270b1c78c400b802e172c8a2801708c205242ae80170b96119c23281e9002e004c00581d70aba00cc2c381e106cd00ce00b8013001605240eb80ab0aba1c6c2e581e1046600cc7ed864f0d1e0d5414a84072576269c07384208157157400b85cb088614945938ac115ea119c23281e90792161c51586ed065e46ec211887510e202bc3ec87b30bfe11545b88bef015505260a4818683e3038417a41878016004c138801703e2153c22790f5030d07c600b80130016075c2ae81e1046600cc07b835713ee0d9c18683f310e621c43fd87b304ca2cfc05582f114a5075e22b8016830f2cc42e58a1301fe0cbc0c381d70802269c95d82be830f03fc9a984f5068233a4760816f232e3ae2005c01304e22d6c00580a9030d07a60f481fb021d07862e5821f0955061e00981868017004c1388b5b16562d1c23681f116f6153c56280170b96061c17281e128322dd41b6800b0e0e3f1a0f0c71b01360d4492a8273150a193c4ec8141014233ec6ad8d0f0a26063c0ca827519ca0b246a24187a35610f2087d3cd005500ce11986a88027043c00b846108ae11942e5855d08f2004c015852306ee07a4331912d08e609641af820b0432422c92c8a190c362d0a009c033002e043c230855d0e36172c292813f0a2a07849e681e90e8211840c38a9713d628dc1c086d7002625da0c3c457088619bc11a868d07920e040c382410d361a7c36b8af3118226a2120c66f030e1c8c433885f0fb221b485291bb12f908d64fa8acf14861b5c38141e1843e005a019c017021e11842ae847908ca119c2e584430a4a078411a802b10ae148c0f492bb078e44b44f4817d00320c340198783040a19bc1a387230f3e217c384905d048100ce00c872501e20d1c3cf870900662ca211ac017021e11842ae81e108ae172c22185250a2a12f422a93cd03d21e0c11a89f883d311e422b84650dfa49642668395020a07a211ac66f027e1c6c1c0839b0e46219c42f87d920ba4294503898f234a260210fc23305a100ce561866f00660e1411a91b8821f043c0a4c01708ca119c4f886ac821f005c1198253002e115c3a0810f027b161410f410f84a61bac262871b002e118422b84650b96149409e802b03ae043c1c980fd064e12fc08684ab0d76144412a829506ae189c1c086670cea0c341b2897b10be21b4252824715e104f600b85cb26a6145428984f5000e13d422b84bd064a289c7ab846108ca0b449e6839306ee0d5c0a4813d0da607cc43080bb220d052627a8f57064a1c6c16282970292164c44380bb0761094e262801708c2115c2e5823304a60f8c25d84ab07c627e42c18a0d160e0bec52e44bb89ea12f4203c3250e123d5a1f1cb450b062bda129c71b07c6075c08780fd064e12fc086851104a646ac1c0847b1fb6101a1f1d35309ea12f41928f570e122d1451684bb01fe03c41c28ce886c7161c1f141498a4611ec1b184f502920fe409e44c59706005a25fc523225a043225ec0d1229112ee5948a83039e28b2255c3350e490b464ac835683af075c16892f3057d128e79887091e1901160228b9484cf0114133447f808a2d2a23dc045244d1176022876a87f301141fc4009808a0022228c04509f1003e022800e884f01142134285808a0a12226c04525f1112e02290588857011450d4429808a2772210c04528a1107602289b2881b011497d4403808a4ea214ac04505290fbe02288108477011411d412d808a04b21b0c04506c10fae02287e68657011419543e9808a11321edc04508f502a602280a880bb011402e424b808a092a1d5c045127d03d602280f4873f011452b4381808a4dca1b5c04520fd0d760229134868701142b242ff808a10a2177c0452421038e02280e285b7011491842d3808a48ba161c04524690b0602282d2814b01140524283808a199213ac0450d9509c600b846104e107a60f486d284e313f42ae4235a14e0fba119c2eb05da1b4a0fdc33313e20d520f3d2db1345041e0838680802f075400b41e18d9e1b5c59441cf865229a2087c1d7040a0b0c088810f004201dc05a418786260c544c5402b804a00ac1ed861682b308d41a14017802e08cc921869882a70b6c1f44017802e17942c6855c8253006497a8b5481572a044f989d4807b0bf46e54017802e0e042f2403393ae0c545bd40178aba169c29285e50a1e162c28680450e364dcc38d8017061a44dc04d803325ea15d405582830fc22d7c0ff8023144a20b409486970bf2225c0ac8675006205ac0af879b22a607ec76b403390a200cc1cf83ab0e12) (ReplayFast.packedGroup 6 0x26004827e843300241a24209801208620f5c00904c9076600482a88393002416b400b8012002a0bec00903b10496004812482d7002410e4159801208ca087c009021d03c600482468157002405540a780120822015c00900550216004899a81070024182407180121672037c009067d01b6004863880d7002422940698012208a033c0090391013e004872480970024115404980121ba201fc0090db500f600486d280670024818402d8012185a00fc0090059007600480828037025439e40158e123cca008c1a31d01002600a80090022174c18f40118012005400885db063d004600d8067002a007423080a700121764027804b09960d9c1a4806b0022007c0198313062a1c841c788c701e2224a00fc06b003e004200ec04f0096132c00a80491c320d9c0048349069601ac0088381003a007e0378934803b013c024804b0b0600cc1b282d920220c4c07f8709070a22fa00ac06900ce06f4004c009222a004400a85250a8a152c2a6801f01f2232c00e840e803f004400a854d0a960f4c465401d83aa4ad200ac03f003e002400880490096255428a844100e202140369353002a0cdc1b8801d0036052c027804900960b641d78389031605ac01e406d803a01a407d806c810b15cc2c388f080e3019c00d854f014e0054036858700e101b600e801b029601240258881066e11640b482fd24d500fe004806900ce007400d80490096143c01f814b00da0754053891505fa03ec5e340718e8223e2037c741125901b6008854d0a9600fc0ea88ca807f004401f8545068100fe00f80110e8600fc0048519003a006c46883eb029500fe004850f00d6004400e801b0092012c1ef806d029600fc1b5891511060c54163406d8a06007e004801d0036007c0a5911507a60faa00fc06b0092002488a8067003a006c0a5801111c21534053804b003e2454287801502b20c0412f404d831e36aa00fc06b0012445400e801b02960044470854d0092012c1c982fd11260c5408e850f22410026035801100ce006c024804b010a07ac0048951003e029c47083930a9a224c21880a100de250c0a18070803f01ac00481eb03aa2542004c04900960434004808506c2012c024810d0022007c036839b105201bc218854b02fa08dc17d837b009a244a0bec0110092012c042839b00de10c42a6874111ad01be0258049021a1624033801b003e01b42e4854f002a0ddc0538897107205f4037848b113644c21cdc1d500220124025839b0862153429c88ce87370124025810d0b960c7a0f5c06b03d6004217dc589120a0e0c47240858092012c19c80848023012422a801128aa230a008c367067201ac00888af12de0bec490401186ce0ce4a2a88ab118600444b44393843643ea1c7c04f009616147689013093a40721b2c04f00960d92026c04f009a18cc31242638232098a1c4c0490096283c1f383ae870b0ccc453438191f21d0419e890086e31d0c4784367809a012412e425f809a012412f436583de3aba1b0c04f0092012c253406ba3a215bc024806b067a457213fc0ed04fe052a17fc5870afa2d6a0f6c36103da121409784e723a907b68ea84e7095a11f485c86f927ea04e417f843903da0f5217fc6c10d66475485c837524ce1a3c17f855722fe15044aa42ff84a20bfa1b0d1d5078a42e410586f927ea13bc2298083016210fa1a2c5cd0431091638c833d0bd2086c2b18361068a09121b1c40510f90d7e0d0819b1d610d46781819b1d4d04a60679464807f11a401f401380263b7c78c92bb02510ae615c84b9234504a60c981288683152c07c4325a0ca20048a2800f0de60bac17690bd26aa2ee217cc0e723250bce09584a1021209e414f426383f20abc13142f187861ef216dc14f279a131c97b4211842218320f7c1ef1f950b662198d8a85af06ec0dc8082858f10c417e9120858b15fc0d6414982922caa15fc4570e61005e00b85e68577050453342b985b64272154c0ab0bc109c60a282a901f1099605585de84a70e841f2927907b1002e2e685c90015076e367854d07d903e607c91ab149503e61298b1b223a2bf41298b1b23a227f407f86f1065209b413281db0282111407c87b503621e8415c82d706ad09960ed82531636099438f830d23a20c844fe89a504da085419484911f2e1ed4081840b0f42508457e86f101fe0ae416b821284cb1b3c0a242538e5e076c38f864083b7515458c40f981f215842c29145163503e619486f101fe06b43bc87770efe1e843d98879057603e487181db0c92269439a82d91635061e8d58265155228c40c38aa704e2094c40a90e5209645bc4c84271830e309c553425384ca2aa40c38aa704a614942a88a9d16722a32132c18704ca2a9a0c3d1ab14620c4c13891ab14622b7c554825323a22794194826d030e0bcc3db83f120ca451454486f30b1a2a8c3898a9c830f2b7c55491ab14621c6410a8187132109c6334867115422fbc4c84187867a061a129c253154e2a7c3a38aa483af044407481d684a72a7c552825304cb2a9442e8a3105f22bfa129c7451551091e369869684432a043a28a8482e705ec0b993b8843b088410e41ef893a126c7e741d983b21ab417382e90da61a5c0f78699079e02aa0ecc0ab0baa082427784ed161217240ec84790a464bbc58484790a46421438d8b8b0d3246ac5cb810f0f76)))) (q (q (q (ReplayFast.packedGroup 6 0x4ae41ca849703820a9414183a907f63c92002c0011e4d000e05c8037116e0d1c0018037116e025401b807f257624c2001c037164226e405c807f008a195c95d806500060d042f383db00ba148400284b1126100160f485a5125d000e01b80b9164a0804063807f25760c4408c80dd01a202d412a8025049e0abc1318b810006055c52c8fd7092e183c080878d03bd000e03180050006458a131c07f01a21fe405a4065806e01fc95d80650b1e24c2032c03706c2019421b85e280cb00dc0228b2100fe26e495d831102320d8456393ed082a010c2d381570742098c24e8b8106ca060c59088b71a2200bc062846f063e01921b2c1350cb20ef44da853484c70e8401b807f25760c4406e80b90306050c6888923018a098c12a824e86c301fc01b92bb068b10bc49841579eee055c6a84045806e26e405c807f052a01141a0c5e30e6e01742f34045817200dc4dc82950bc600dc4dc80b9052a00dc02285e7006e01fc4dc83db00ba12c42d2833f96121482022c037137202e402280b9006e26e414a80370bc50ac609a936c806f01fc01b829d89fe50fa08fd0c700c100de06780b9069601fc098834916ce4aec122811928ca169c08f82b106820aac1b092d30ba6163c21b833f0746127414e82ab068a083c05980332312061c01b820109d21c2486343618172033c03f813106920aac95d824506962d9ca32811f0bba01ac21684cb067e12741fa8345855623ec3858143165d0d0615880cf02620d24a32834b0ba2176c14e8699078a083c37a42b186920ac435a86bd05850cfe7f381631aa10c7e0fe8297063d0ac65cf816318d502e605c807f1a8e055c7b281631fba0a5c249811f06422e340a086e4849f093c79f40b981720ac403f431f9e7a055c68d431199ce055c74942b1a57623b2071c6bb01c50ab638d851d0d760b0a155cd5902c63fc2122c24519cd09a630585f70451044e1e287bc817301fc05c811303323ab4673834d048b058c75b4113823e124c0679465022608d429584ff0169047e067946527da44ac93641138e6606640a1814112ba298c2e887091d99036e0a18141065e276a05cd2bb00ff015c067807f02260d341a488f71362066405c812b037a047c15382ab021247c406d802101d2494c1ee943f04a2163c18587c50e6608d208fc05700fe033c08993b1069a23dc1a489b1033202e409581bd040209145a08709024e0b843d587990fee24cc2e9811e848b015c03f80cf02260d244d88199017204ac0de85d1023f06843e24113921a1a1c0b18cd081b734740ae8e30817337fc0ae8ce680ff01fc70a8cfd02ea24340208057019e0d349d888f701b602e479b83c5077e0f0c5a08d4d082624cc24583e500b102e602b8cfd1c2a01040ba890d27620d3447b811f018602e206dc11f0402030c00e80db1de20ac411787ab0f3209a206dc20f1e6e02e6383848e80ff385467e804100ae044c09581371cfe23dc02180db017204043b6807f048a4ec203fc2ad00ae04e45a0807f182e0eb41d18f2b0c460c16216832a855b06e402b40b980ae04e45a0812b1cfe01fc24b849b093a3cd440d86228083026407982ad127a02e402042ad81e602640ba890d00ae0574067834d06920c1447b89b1037a0ab40958e7e860b03cc04c82a700ae0c145a0815d062205d4486834d06924ec447b89b101861c24156832f067e39fc8f883dd12d90c162d380f3013205d4486805702ba00c42ed85d112661f141a68349018a4ec447b89b1023e08040d38e7f23e212dc81a8f2680830a9c0ae80f3013205d44868057127a0c7c0208b410ba21f140d48304808303cc04c815d02ea2434153831f127a010402b8311067f04842d380f3013205d4486805702ba00c41a68349037606e49d888f7136208043848b7705564fe479b8ef714c2353218fc93d00ae467c85e83491362267c0d491f10d7e3cd413884b3126616fc5a04311892e0a9c07f91f11cfd0c161a489b083f307e40df883d0f0e0b72180ce991f3e12747ce42fb876e0acc84342d987760dda16bc47b26490b1e90a83fc85671be427b42a99ca6385c0cc8e00853337e40ae8ce0850329bc13fc27f033e066c6bf427f9b2e069473a426584024c9a122c2010ed108f62ec80aa83db2bdc3a38af883bb07743c7829883cf163c0f69256829b050c2234125847a0b0206fc58f099101ce37e842880b351540398a95152e1b8c02c80df15360cf49c283f1228a2a34543858d0d160e0c159842501f1037e0928a9880e701cc8b68a9a80e72a5ca2a80de80df01cc037807901e101ce2328072824b1d0454b40f9824a079c07c4125824a2c440f3827e824b04944d181e7161e053452491d113f6438c872886b161a076c0ea8a8e824b0c8409241e78646049609281e701f303e41328b0e83cf079c5888125161e0534524828113f609144d18311270a075c57d832901fe0cf4758428183ce4744588424583ce2c4433d824483cf09fc092c72b28aa1564a2a812504fe2c42092cb0f161a14940a68a490d9e47449c289fb024a3e5c2ec81e681072e2c0418642829b0c5c0a6828122ed053619a9049103a053213fcaed161d09963a38b0c84bf11e42c490950a46175458441ed8b1e07b2123c03d177108de2c7845722821fb41f041ed872207b2119cb8b061508ae9d192d90902222210ec5d50155) (ReplayFast.packedGroup 6 0x4b420f8002808351541af85d3098612cc0058497028623dc2d380410a7214cc0308e1302ee33ea030c70900c220243e1874c80830004499894916824ec467e8e1514e22274384820100821ec21afc58904cf099c0a74351a8aa103c16a4343823613943b388fc85834b6c160837e8683515420543378b7e0bfe7988e6502ba356a111c2110506072411382230059025e1eb80968113022422e42ef81aa242c2f3423d8d2e488c11e413b86b20d42076d2530b1203b409d420f8b0a15fc107408f811e014c7b684891c45098696d91ec84bf0bfc571857f15f1084601380210421092e34c83b90c3a082c5dc421185de00b20a5c0a900dd03b6364827d01da0122047c053090e1234714406f80de162404783370296132c0ec8341037606e41a481570d320ee43de84f282971624047833700de1624265814b03b20d3c1a081bb037208440ab86988297023c037858903b20cdc9b5834b23f20a7a047c58908f242542918157161101be037831700de14a40378479068501be2c4810f09da11e41af825f066e134c03783952086098404d808d0012092a037c58904be0cdc1af84ef24a21c6c03786570cf6026c83a938705de092c0ab85d702961a64046863701b2023a1afc4b50df213bc276803904be091c03c914906be055c83a86630fe611ca1afc6990416087a1a8c8b926050d160679341123d0d062c49379208a11e435384cb1fae177219bc2f925a20762191c3c301ae007209dc6fd0495004609d82810022368a0efc1df1f963abc24c8ea8863f066c0cf8d88863737140cb8eae863300046da406780ce147a0ebd2f303fe075a18ac31505ca419a18ac63504190c46256807285f70f6c02d42f1a03a16fc80d42538b52094a02cc5430a7e01620fbc18f19ad025e225809703ed071607681c485db149429685430a8a171c4f7425d84ba0bb443b4145828a2634292852d0a9a171c3a742ed85e2015205cc73f0172437a170c2e11e3e351c0b18fdc85c30b8469b816719e90b860bd8b0a85bf512c5814069810201e43c2801d00d20fd2106c2ed05d600720fac1f51a21071607081c5041a0a7a15dc0d308050ad615a87090e0a34d215acd310e0e3572158d075222509fe13f81a7035206846ba42ab9b42069473f429d9e121c1478741738ba64d52077c14f2682023482180ef029504764aa817302390a4e9dd88851ac6063c19b428f86a23f0a131c719050509868a08829029e0c6c2ae42558432003a129c0950b6101ae32f806b0871093e1558f2e84770eb499341fd8a9a152c02c41ef958a2cac5a3880f16e9073e05585e6820f008401386fd020d004e0098153041e16140f485f5039e07f418a823b089e055c9b08ab11412153469f8317057607ba11dc01302a6073c0fe8315041e16142fa8561014e07540fc869915622d4c314870101f1073e2fa81d50026054c10785851562153407c855d039e1f2c18c8a1501fe0a3c9da81d716a642ac1b6837d1d85073e2a68a67029e073c0008a15067244fa009c1e90bea1584826916f041e161418d8a6703fa0c3c0a782bb0ac2282407c8b13064607fc009887d19e5083e1078221a8aa2cc2107caef1665029e05385e283fb07f42bf8585135d07f64df8579136d07e60dc81bb00da1a620fbc50b005907d6673818b030632d49ad8cfc83df053c67e41ed818a094a0efc0fd03dd077658b88b08393054421041c1800224f2071c6b301c506fe25a82fa831b1b0c22841578baa08f208cc15107d103d601080f4822f08ec215410183da1d1447440dd84421d0c30140c7881228744e98a1e818303041898812818325d418a89e281731aec02d409191222432047c6c90d7a1254271407f81361c6c161808480cb050c0a08a6280c700044cf4037806e3ae478c81991fbd00de1af86771e21000e0008c17176e000c0c28c3680071c5c38e871b124a2edc0018037033e3282001c71d0e361c640018234806f195484440058fd21fda001c7430f11000600092f522824822000c00319fa00bc03f92bb1cfe010c00080cf28ca00dc77b8eff018607dc002834b06923c2c78b8119055e08c40fc8ef1210209841ce87970392432410782e10e0e3cda002c00300fe000401b800500a3023c12b400580063bfc03f8001006e3bdc78f92bb1cfe0ad40fb8cfd0186033ca32943f126e1a5c20a85db085a001479740458e1213aa01bc0cf0262519495d8e7f008633f40178eff018600dc0288f2f0ba2044c79a804502323c2c1a581a71e3d014601792bb1cfe033c09894651dfe030c01b8f2b0b4e010c08d80450f7a29841dc8f251e4e12741298415053901167958eff05263cda01bc5a70086174c2ed82f11e6a3cbc79b811b09362dba000c001000601fc77592bb1cfe063412a8f1e8003000c03f88b7051a3c2c14b8ef119fa3bac60b92bb1cfe045c0218ef7055e0004797805d006e01141a28f2a808b01141d083a71e4e3c9425a82b0808b07f4060802f0f5900de0df8e7f055e07f47758117008600dc79581dd07420e9c7938f25096a45ca01bcc1707820cac2e78930800339fc77b82af03fa33f477580c1022e010c0178001008a3cac06881f50ec61e943a882df073a138405a80250122023c01b4045837e07f41d681dc800333f477580c11cfe10540008f27086e24c201bc043182e0cac2d380511e4e)) (q (ReplayFast.packedGroup 6 0x374211cc1a9033e3c7a10dc9a1063e0aaa10ac2151dd636d40cf8f86842b25344c14213a7b609cc17282cf0aa64aec1908f7b1605082e1978266821f043c987916a83c3086c16041ad81fe15b40d640f9812a0c92068c33d00f502060f080f880f701ec8e8873d21d214ac26b820b01a202d42e98023044e4c14109407ba3a243a4295807b010223fc90e420ba1d21a5c5dc8699041624da0edc53913cd047608682fd0239072e8d581cb03022854533868516b21b3c19089bf03b60ac47cb41db8d0a2d643a381d51699072e3428a67062606045338a1516b21a143a38b4d0372053c11a8445180e0eac0ea90e5137e2ac443581da83031a141728181069e0ccc533870d137e0c9c51180f883030c5c342870d16b21d1c5a6823503aa26fc18b8a67042a0c34342867105ca2ac4504854d03b6219c43487930ee608e40c081cb01e62c0a158c54d15610146028943f04ae198c21c4289a5de0a22009c1530a72004a026c1a50099068e67481a3196d0a961ae943e8513515417d425fa8aa097a13ed455056102e6a2a80b883df51540f7427ba8aa2592133d4550ec10306a2a80c081bb515406e4101a8aa04020f0d45503c10996a2a912482a751540a9424fa8aa27ba063d455018d03dea2a80f6849751543ba4233a8aa236a10bd4550c7507dea2a8a2883e751544c241dda8aa13720e1d455113d06d6a2a82d480b7515402d4103a8aa040a0d9d455107506c6a2a8f92835f515441241aba8aa15aa0c4d4550a810616a2a9112830751545604155a8aa2bd20a6d45514550526a2a8b46828b515457c413ba8aa157a096d45513d90486a2a89c481fb515459340eda8aa2c12066d4550ab502fe49c80bf031207da05fcce9030633fa057d45505da0512038c127023635ea032c27d03850156037809b01d9014ea2a8235124a1d040324041a8aa157200bc01717f205945c4401782b6005a019ce6b02ca336200bc1711709000e0a880028017515401980170b22163c00585890082014c02a8455029d0156a2a800b0b1e00cc2c48591002e174402080530ba6125c00192db0b4e06e40dd81f908aa097434c821f014a0d241a5879114c2093c5b3813b0e120192029d3410001010629c805280675154019800b0b1207548d5814f00be51542c49112802f515401985910b1e002c2c481d5017e010400b8071015e1154112833500aa12f41838289061502bea2a814f13de18bc29b80fd086101c6a2a8041017e0754019858f0016162434b8b090bce195425882b100ba01540a7805f800210c202ac45524120772020d455015e07542c8800b0b1215842d385d30ba206e40dd92db00be249402a804116ae29944de868d0dc240fa02fc5d316121a640dd81b90b120cd423f805f15b6082c0384055a8aa125c0a780552226000202ad4550d32087c02a8a6104960ce409d853713dd02bea2a80bf03aa16442c4856116b62b140a18537029a20543bf80cd0362174c0d792db015e276422a847115090336a2a85910b122d6c0ea8ac50a6e00cc0058561019a03f422a894e819b51540ea8ac50d2e1a6433a8629029102fea2a8591064e017c05f8a2f06520da202fc0330dfa4cb200bd4550d5a0ba4173805f007a005a05fd455235627da02fc4af0b9e40a434b83cf0d3100ce95d803280a715340ea80cd0e822ac2019c0330b1251540ea91128067515426184b30016125c2d3805f027e00044a480331bc235c46f4803102aa057c09083a3063237242e98de51b7a0d3406581b51b8500cea2a805f027e00cc02084c30966002c2c48497017e174c02b80f9058e061402940bf827e00044a485a70bce04b48078e5b201a3edc018815f0242227405f8fe7069a3f34100887e825b106c132901680bf5154261800b0b12017c1338f2680bf5154005858900be04b41338f2a825b51542c484b30066002c2e9835f00ae3cbc70a80f9058e122c79240fda6b6000202fc0330082110c20d841928aa002c25985e7036200cc02080fd0b22163c2c4856100be04b43a086cf0d3207e40d5862916a61dec3bb866910561d4c2fd872307da072c18689bf267211aa096d45503622d6c0d586e10efe21e44228735042e1a5c509832714ca49dc13d93410465017ea2a80330b122d5ca2a800b0966179c0d8803301fa16442c4856103561dec3bb877f10561d4c43c8b590d3207e43148b4f0cd21b542fd8607108a072c18685b914210106a2a85910b1e16245718ae915c900cea2a84c30966163c00585890b4e01049048963025a017c2e9812b01a606cc0a18f2f1b423c9c70a8f2b1dfe00c4090928503e6080c0198f3684cb397c7dd83a3017a00c40af81211fda0d347e881b58e1209920d9d45500be174c09685890082258c2c79209098612cc00584970b4e050c09dcf2f1b423c9c7958f25074602fc20d813a80bf5154005858f00824824261812d129216244b180990966158424b85a7002e110c0a18eeb1e5e3c9c70a81b3036a0e8c01882c71e4a122c1ac82a506de017c1e584470cd61f52096c5890082258c07e85910b1e158429c8533025a06c40a1945511662cac162832f065a28048688a52858b0f3416287770efe42c443c85090d42192a096d4550b1212cc00b84612225018659b816d02e2333a020d4550b12002c020826700ad0106a2a800b0b12174c1af80410136) (ReplayFast.packedGroup 6 0x2ea4095805517fe304c0358c0300ca08040938077054e0b743d2878b054e1c6c360871d066204a42c3857f003e28f203bd1f12326128401082a104ae50fc0f3906680d7195417580f080cb010460581a717ae06a45d480cf02561c6c38c86c30d6e19540258c0300ca4bcc92f91f103d2075c1508027059a079403583210a0e0ecc8df406598160ca402081a717ae06a45d48bff0402012c02a8c13024e0b743d587cf065a1c6c38c86c10d6e19842d384c900ca50fc12b802500424d748c98c1d03021c2c1204065882a10b460883ad01961122020c04b00ca075438d81850082255a032c04b03b20194102810d025e026c0de82b905921032032c06500ee012c0ec813504f901de02581d900ca012c0a584ed09de017407d82b3004208dc12380790169019616980650096052c02b89a7008242dc8a0816e80cb0194169805680cb0b4c02580ab00ee0194115812f1216099a032c04b02460b4c03b803f0a9e02ac26a8157014e46ac00c89a725b61a641a381f10c520a8429186970d761804922827303de01942c280f680ef012c0ab80a701a2054c4d3404b809601dc3ae810300020852066c34b06920bca001c0cd0312000a051c07700961d74081893080ef012c03b8123066a028a03bc0770096148c240847925764e8c0eb832104a609c2051c0770146147a03bc04b00ee07c4086407780ee03ac1194077a5760f4c08880a90216497c03b89e9027504460d58110827704ec02b41f1a25a2c220f6cfaf1ffa3f146a480c3172505ee7298e17033a35ca026c17b009a35fc0c98e88802309fc00841bf837e283a0f1c2f9205e464a0e0c94705a62c820dfc3b5138106f604d83110571048633d832106ae056434b40c5818a085c1768120832b15fc574825e82fb01ec04a417b809a06540d48d7682df05f412f4147961249ba092c0910f8a0d2413f41078ba64b6a082c04311cd037e2d0800b0b49022648d8057024a090c04440b1828e3efa00fc1070dfa037c266838707160414058801f044e1942058d39303c602c400e405980b207da0b5cea31e02065c6df41498ba62b42030c061142d01360d3804c80cf019c28e401b80f6006a094c72f041d038e36080e281af19e420e406980d20c8a062c217138d02e692d833a80b7160c0a4404f88ae45041308b8680970d04025805b025606f406780b9009e08e47ff8ded033a3cd205cc05b217a467c35f92bb009602e406282710b5a16ac53f40c580b60d2c95d804b246e0a7a05cc05b2576012c85e919f0d7e291413892e50b7e1f3202dc04b018a0d2c05c805b0d661b0436486bb05860a7a062c04b009e02e61a0816a812f1cb4728815f1e3d012e1a090bd06920d3417480d7037a5194095812902d6016c3ae813b0d821b2435d804b01720b3c13880c505a6025c0b78337135505be2b685730c4105ae000821a8253035c0de812b05d20d241a090bd04f6159c265827102520c144cf4129a4ba4254178826b00022e1a06bc3490682033c06980d704f605ac95d821a81af034c03b83490682035c979810b01d6016c09440d7819e0d0406b86bb00b6086a06bc0d301ad05ae13d812983821f140d489b081af033c03b83490e7e035c979810b01d6016c11985f50f89035e1a4873f05d2124c13880c594fa0a041738132809f09ec3ae804b00b61acc36086bb05860fbc163813b07a60844015804f0252035c06980c5006e2eb40f94129947e0d3a062c16b0491013e36480cf147e0a7a025c04b0692013a04bc6c107fe025c19540a38276016c360875d07a61aec35982230cf204ea014c02925760a3409480e50692124c18981290bb2033c2d180c50146069c73d8e711cfa0c2c73740a38252176406785a30145031609485d9019e168c7988f2d1e020c2c78640bf9cda335c1178e6e81473c6c77d8f1d06163c12014c00d257600a401b81fb01ca17641a5828f1716451405191af00a5028e06785a31df23c541858f128053003495d812903f50036122830d05a600340f888b6801b07c412292bb05a600341268245043a0b4c1868289148e28ec138400d848a0b4c16a87df017e05bc773830d05a609140b7884f02f600340558270801b03140b7830d05a604d4967805d005206fc772849f082e07b47718fd307be4ba43f287e30f821d9498e800d014608c43f540bfa57602fa16ac24525760b4c126c163017d091612280e5245201040109141287d0916094805526d6039400085dd24520614010844f287d05ee18692bb05a60bec094936b00aa0394122817b02c600047378e7d0bb208c473d830b1ce20a44172834b060e09340608e7500f60b52122c12900aa0c3466d8cd719ca059c12285d919c60c2c66e834b060e0c4e03d8052861713fc002c201287e1054002885a81cb04a49b5922900420394444943e85f74aec16981f116f10bb63a0831c85d3015497242e7865a037216ac32f140d0abe73982af1de9015602a82c7827209f64c984f680ab175c02a85d704fa46ac0a785d1270a026c0008003043612b415c8053089a08e479a427d8bae176c09c8b09132613dc0ea827c828b09940a242b181ae0ac2162c1b907a21a62064c0c926b602ea160c22f0f510ac60678b86823303ac92f406f80de11e441490410dfa023404d8118855715b441042738a761a62133d06b016908e611c8da10342))) (q (q (ReplayFast.packedGroup 6 0xb44906803104020b6c01087fd02d2007c81c8f788073184c01b810d02ae282c2f0811d021a1eec39483db01c2012201bc00525b2076201ac03908ae162c886806f0cb219d401a81eb056200dc34c8791003a095c19a810e806f162c22b8035037207aa01ac06f0072115c2c5803524e604e42f14035806a144c414808d0072115c38d910d00de19d4483809b0d32140430c838d001209d201ac58b000900b60a780408057053c00240298386076c096401d8c6e18d400e400d9a720032010d3b91102063c0c98ca8801b451404a833d228a00342cc834f06a6020c9a0825a801b0cf4006801b069d00368a28597001a474492d8021001e09c409b834b14fa16fc9aa8902804345142cc80210696020c5d0943e8043003c8a2401f839a0e6200ac04d037d00461cf89cf05050036a1084d0800b0014006819b033e01040258055002a007c0088d791b0e0d2c1a480711af635f4100870902c632a402785a705c61ebc406874b0e5e161c09e814b0329007e00a804b008206ec0dc8005001a06840cd801f05a6008446c806901ca055c35d829903f21a64012c34b069201aa010c00d000a00848a291ab046a050c0a0858714790086020804b00aa00da00ac04b00820034002801f2576008403d809b092600540f88025046a15fc2c38129005201cc8c980650c7e03a407a8157087100a60dc86bb01d60424109903d0cea0a92012c041009601a40a58118802b0084249804b00f64aec02081bb000a00340d0819f1ad6014c0ae815f24d232c46e383210159003600a800d00434aec020834903fe033200ac00d003e4aec002804b00f6005401082d30f8a055c029802b0296075a010c015009601ec00692bb000a05ec0af8161004a06747ef80211ffd0096002800d257605ec0b0815f002a012c03d8ded1b9600860ab802b00a500560068051008100360028007003e0044169800d008205940ae895d00520aa2006cce903323522003c00500820d240038eb9032e372c00f82d31a8200140208165169200a4000400780820d2c0258015000a003418d816b04021c2409380070b4e058c0af81670436055c0128197004232dc6b9803506c6376a012c0071b1633a47658e01017a0eb41b183f71d8900861008127032e379c1d680cb264e03fc336400d800a058c00f82d3000a057c0068cd2802b001400f80410096015400a8a6d1d9e0d240cb8ff31bd60b4c0b18d5a802b4aec025804100aa3994002801f05fe057c1698ff31bd60d240ce8ffc80270514132805a800b007c00a802100220b4c025804100aa00140098f011d023cc467f811b0186003478c834d052e3c3425182c11de5004e002801500420044016804b00f601040dc8055003e00a42ee80010026038c26586a7085a0dcc0128fd6806f115c036400580ce007c00a802100220b4c020804b00aa169c01f80051e3a39d47068cf514b6010c24d803102ea030c0bb8f1100020d340ab8f0512d60804384823a800b010400a8021003e00441698067007e00b4025807b00aa069c3998e7d19ae37cc0bb8175000200dc0ab834d1cf639c40e580050e1202cc120406780823c0400f8015004200441698cff018600bc1548e81022a012c02a8f311e421f140ba81571e323cb41a683ad1e1a128c1008104807f348c0d38e6e804300840258015008206ec0dc825c8043007c95d802d009600540208055013600fc0eb81ff2326008407480f500ca50fc41f8157036500fe02080152576012c0dd81b900aa0d3401f85dd00ca2c0c033845704cd019e2ee86fd27b6081c01e40658082012c02a80b92326008415f943e80a3434411281e2807f012c0ab8041002a06e401f9193212207e4109403f809600fc04d8041003e4aec0168055004203a407a943f107e06ca01fc32100820d3495d804b0372063492f82a1004e09ca016c0150082012c9348065061a0c848f9802d02ae00aa016c04b0296026c02081bb055a236428e8067024a1aec109860480570c84020834d0096052c015801124be009c0108b09005900ae025814b007e00ac02081bb01ca0a84162805080d3277c1a2405183f23dec0284065802a012c0a5803f005601040dd801f03ae004401b88d9001a055c14f82a30d320c541628050802b0104025834b0692005404d808500fe0ab435d8157161229ea00ac0650d7a01041a4834b009606e402a923d00ee055c0348461007a11cc0e9801523e63c2c14e8350802b012c03b8041069601540dc834900ca1af4034846102ae0a7c95d8079043600540da407980ca1af4020834906960a7c03b80790402007c14a8659061202040068f188103012c0ab801f2576010402a85a70002003478a8e73024e1c2424d811f035e152c29986fd010101e600f92bb00820d247808ef91cde06940068d9080ef0104025805500db07540d9406580820d241a5804b037606e400f806502ae026c34c806d058601ae14f829b0e921b241d5828480cb010402580550bba1184020804b030a01542ee834b1e5e3cd478587090e72115c1208b590b0e2b8200fc0410096195438d801f00ca01541a58c1318061c2434b8461047a06d460b40658e361c6438e8052803f1c7438d87190d6e1954020804b003e31d460c8199046a2fcc06d812b27b60794078401f8e3a1c6c38c80530d861b0433080410096302c0d381a917ae) (ReplayFast.packedGroup 6 0xc0008121000a00040838003801e000c000867b001a0c84a2280d70575003e38e80068003005c007800d069a0d2417490930032001c0008011037200140b9800b04322c248f888f7081e018c00a8351005e1c2401d4019802e003c00280950ba6003c34c9309004647cc8a0834900360d3400081f905ee001406f82a104321b2482840178002004400c9103004a007c0e780170bc6002c15e889700be05b40b08bf905de029200fc01f001d009600c800f26c2118400fc095000900660008057002f0954002400f8002003c00c8005001a46bc00f834b053e0a6c3618277004a005c13985d30292467c213867500e9007e00691af003e00960688024803f00140138219003d009e007800d235e00040088091005a082c060401f801a46bc003400f800a003400791f3261219e40458263002f07548a0839f0b41003e002800104aa246a006c027001a19648448004801b198432c8001000608f40158b8a8003000400f8026800300340008807001a04c4000800502e6075406992db015900360008003024207542ba4003801e0012000c001283e004400284a1001a000c098946526aa051a001c00300bd0036068941501bd000e0028bab001a040a000c01700b2005c00180110942001402f806300020d2447a81d106962d9c0198435058e12c402e40178022128400280310052195484480168063001400580d10022017c00085d30d32005406f835b0982087a014c0050016034400884a10062174c2e88015005e00a40da92db0076004425080370e1200e201dcce502ca39f201cce7102ca337201bcb8b00221284146829106960a1c18482e100a60cbc05f8a06806300140058011094222dc018802f00722e9401b828d038100de008803701fe1c244f5854d029900e62e783db067d00de0058187036215340764033824e1c2488440318066056c0b88cd6805f004401480ff030e14dc2a68220805b1cb404b816702f23832015c057011210aa00bc0171375009e8d58006802300445354021a35600b2008c011062e0084009c0130055008618b800680230254008800b0ba60864010834902fa0d341908699161207e401792f324be2c0c01382f6805f0b2c84687910d764ce429080df030a000421d402180220d248d59133012a06e40dd80ef04b9004617286ac800f09c400380250022031c06e8329004219e48a081010ae24ce4231845f041a0d541a7919f26aa519435f8095156a0aac05181c70496072437c87da8043009406e80070022031c0178531018a0c849cf4007804a0044063802104e20374003802f0a62031433d92db08d6473408b80038e36000a003c02504e203740a080110042031c04d867922824ce4080846308be15c41068357019a467ca32829f05361b0c13b8279022e07840e480c500ea001c5d58aaf061e14bc85a82ae804b03e4006802a80234744008870d0189004613880dd004a0b94002814f279a1ab411680050152092c2b68a6b02a20b9415382e9069242f48cf933d04de423416586fb072e077c0f68bb9065a1dbc9aa8031095219d40088251034604cc04e80b0804b0254535402184e20c341908347069202540029197001a031c062813f02a20c9c06e81b70f7e120c13687b90ee61df40d6824b015e4ab40bf80f301320094017867926720a54010402f849e0bb43c04025800a05440de80e7210a42643d381c900fa4b5c1bc8375038d008605d809501460bf4138834711463d5c4309197001a0ce40ee9108803f08640024009a6b6173c2e98219001605440108025232e0bf428b8519279a026c988802f0076007c01b88c9010e03548368008803f169c2308465003e0ddc03084df0b0223cc1d1818b093a38ac0478342806f465c01a81510072002404980368077113427a400985fa4f340048347054100e62d3828b007201842c08b23074608043848461008a1e8c2a48182807308fc9d24037930e22342fc85a700c2160444588370746118423d81fd118a1c141018b6d0c620e0c0aa402f8016008401282fd279a4c4404d91970a3205449ad85cf0ba6086495d828d006e2ebc14b888d007a00e4017846108f60ad43d181830a9203f2017c88b08b622340b8884d02e200bc230847b05b23da48a940398ba6222c2e7845b00164c4444681f5109600bc230847b05ae511c16c8039045209a4840803b03160e9201ed35b0f2a38cc8cb851902a24d6c017817108f624ec7a380c907622cb201cc0a1045e0c040c3403786060fe2012c5d308ce119410683568043174c1a9800b26b6174c10c8321274a1bdc0c8847706a9007e177920c803b082400940158026174c0fc80130b9a174c00a8b0924d9005600a80130b9a174c2c480350e3606e40dd869916120074290918f0d921aec018801f004a097404f943e802b00d400985d30b124d049b5826f037206ec0fc86991716007400a87bb004200c60ff82e506920c8416f401f8f0a1a62009c035002600149a081bb03724dac00f85d9235600f40ac87bb04ba0d2414f81c50d92012200fc035002600149a081bb03721a645c5801d23561eec00f8021856e096200fc013000a00d49a081bb03720ce412e4015806a4d0422a40138296001401a8013097a07ac4859148802700dc00a8037021a003401a85a710c2184c01c81eb0d32029c977930d0026242c14988a31eae)) (q (ReplayFast.packedGroup 2 0x1a001d1ab000e000c00e82190041000e000800301c20bd4001800123562ebc0098009043e1a6406c81cf026a044a001d1ab0002004c0048699039e002c090930d0002004c004800b000623ac0a78035279a073c97b85810742011c464801109ea1eec4518b23040202dc1398836800700040ea93868003) (ReplayFast.packedGroup 0 0x2356000c000814f002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28341 : (runProg 6 (evenMask 217) (s28341,get4 s28341 0) p28341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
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
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h90 h96 h106 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u88 := (R u120 (R u96 (R u87 Z1217 87) 96) 120)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28341 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,Z7803,(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z5471 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1965,Z6250,Z1965,Z1965⟩,⟨Z2599,Z7050,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z173 68),Z4130,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R Z5584 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6618,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2786 117),Z7185,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z517,Z4552,Z517,Z517⟩,⟨Z1481,(R Z5756 u106 106),Z1481,Z1481⟩,⟨Z2316,Z6780,Z2316,Z2316⟩,⟨(R u64 Z3057 64),(R Z7340 u88 88),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u14 Z677 14),Z5101,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨Z2418,Z6909,Z2418,Z2418⟩,⟨Z3488,Z7476,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,Z7849,(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z5496 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1998,Z6298,Z1998,Z1998⟩,⟨(R Z2660 u119 119),Z7073,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u14 Z248 14),Z4346,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u90 Z1338 90),Z5674,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2210,Z6692,Z2210,Z2210⟩,⟨(R u57 Z2921 57),(R Z7234 u88 88),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4588 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u90 Z1537 90) 96),(R Z5778 u106 106),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2346,(R Z6819 u88 88),Z2346,Z2346⟩,⟨(R u64 Z3174 64),Z7367,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u15 Z721 15),Z5147,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1825 4),Z6018,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2451 u79 79),Z6928,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3575,Z7562,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,Z5537,Z1121,Z1121⟩,⟨(R Z2029 u119 119),Z6386,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u53 Z2722 53),Z7128,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4414,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1373,(R Z5705 u124 124),Z1373,Z1373⟩,⟨Z2232,(R Z6736 u88 88),Z2232,Z2232⟩,⟨(R u121 Z2940 121),Z7262,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4646,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1592,Z5810,Z1592,Z1592⟩,⟨Z2362,Z6845,Z2362,Z2362⟩,⟨(R u64 Z3265 64),(R Z7423 u88 88),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u1 Z817 1),Z5172,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1862 68),(R Z6122 u88 88),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2472,(R Z6980 u88 88),Z2472,Z2472⟩,⟨Z3620,Z7693,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5561,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u120 Z2070 120),Z6514,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u117 Z2750 117),Z7160,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4512,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1419 u32 32),(R Z5729 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2256,Z6755,Z2256,Z2256⟩,⟨(R u57 Z3000 57),Z7298,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z659 14),Z4704,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u65 Z1700 65),Z5842,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z6879,Z2401,Z2401⟩,⟨Z3357,Z7449,Z3357,Z3357⟩⟩,⟨⟨(R u87 Z944 87),(R Z5428 u124 124),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1925,Z6202,Z1925,Z1925⟩,⟨(R Z2503 u128 128),Z7018,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3686,Z7743,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3730,Z7812,(R u1 Z10 1)⟩,⟨(R u68 Z1004 68),(R Z5478 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1971,Z6258,Z1971,Z1971⟩,⟨Z2608,Z7057,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z207 65),Z4181,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u90 Z1320 90),Z5654,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2149,Z6638,Z2149,Z2149⟩,⟨(R u53 Z2817 53),Z7193,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4561 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1498,(R Z5761 u106 106),Z1498,Z1498⟩,⟨Z2321,Z6784,Z2321,Z2321⟩,⟨(R u64 Z3071 64),Z7348,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z709 15),Z5110,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1799,Z5972,Z1799,Z1799⟩,⟨Z2428,Z6913,Z2428,Z2428⟩,⟨Z3495,Z7484,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z5502,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2007,Z6310,Z2007,Z2007⟩,⟨Z2666,Z7077,Z2666,Z2666⟩⟩,⟨⟨Z277,Z4362,Z277,Z277⟩,⟨Z1342,Z5679,Z1342,Z1342⟩,⟨Z2215,Z6714,Z2215,Z2215⟩,⟨(R u57 Z2928 57),Z7241,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4604,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1565 15),(R (R Z5787 u106 106) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2350,(R Z6824 u88 88),Z2350,Z2350⟩,⟨(R Z3207 u128 128),Z7383,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5154 u106 106) u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1833 4),Z6040,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2457 64),Z6936,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3583,(R Z7643 u88 88),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1126 u88 88),(R Z5543 u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2055 u56 56),Z6418,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u53 Z2729 53),Z7133,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4470,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1386,(R Z5710 u106 106),Z1386,Z1386⟩,⟨Z2236,Z6740,Z2236,Z2236⟩,⟨(R u121 Z2944 121),Z7275,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z644,(R Z4664 u124 124),Z644,Z644⟩,⟨(R u96 Z1635 96),(R Z5820 u124 124),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u14 Z2366 14),Z6853,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),(R Z7430 u88 88),(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨Z859,Z5178,Z859,Z859⟩,⟨(R u53 Z1874 53),Z6142,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2481,Z6997,Z2481,Z2481⟩,⟨Z3642,Z7708,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5566,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2078,Z6554,Z2078,Z2078⟩,⟨(R u53 Z2758 53),Z7168,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4520,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1426 96),Z5736,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2267,Z6761,Z2267,Z2267⟩,⟨(R u57 Z3010 57),Z7302,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4724 u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1724,(R Z5850 u124 124),Z1724,Z1724⟩,⟨Z2406,Z6891,Z2406,Z2406⟩,⟨Z3417,Z7461,Z3417,Z3417⟩⟩,⟨⟨Z952,Z5447,Z952,Z952⟩,⟨Z1942,Z6214,Z1942,Z1942⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7027,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3694,Z7751,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7824,(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z5485 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,Z6272,Z1975,Z1975⟩,⟨Z2623,Z7062,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z4186,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u90 Z1328 90),(R Z5665 u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2159,Z6658,Z2159,Z2159⟩,⟨(R (R u120 (R Z2906 u119 119) 120) u128 128),Z7197,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4568 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1509,(R Z5767 u106 106),Z1509,Z1509⟩,⟨Z2326,Z6789,Z2326,Z2326⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7353,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z713 15),Z5129,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1808,Z5989,Z1808,Z1808⟩,⟨Z2433,(R Z6920 u88 88),Z2433,Z2433⟩,⟨Z3527,Z7518,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,Z5523,Z1090,Z1090⟩,⟨Z2014,Z6326,Z2014,Z2014⟩,⟨(R Z2691 u56 56),Z7103,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u87 Z317 87),Z4378,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1352,Z5686,Z1352,Z1352⟩,⟨Z2221,Z6722,Z2221,Z2221⟩,⟨(R u121 Z2932 121),Z7248,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4616,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1575 u23 23) u32 32),Z5794,(R (R Z1575 u23 23) u32 32),(R (R Z1575 u23 23) u32 32)⟩,⟨Z2354,Z6834,Z2354,Z2354⟩,⟨(R u64 Z3219 64),Z7389,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z758,Z5158,Z758,Z758⟩,⟨(R u4 Z1838 4),Z6070,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 Z2464 64),Z6940,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3589,(R Z7661 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3858,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z1167 87),(R (R Z5548 u106 106) u124 124),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u120 Z2059 120),(R Z6462 u88 88),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2736 53),Z7141,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4488,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1391,(R Z5715 u106 106),Z1391,Z1391⟩,⟨Z2240,Z6744,Z2240,Z2240⟩,⟨(R u57 Z2948 57),Z7287,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4672,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5826,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2377,Z6865,Z2377,Z2377⟩,⟨Z3325,Z7436,Z3325,Z3325⟩⟩,⟨⟨(R u90 Z899 90),Z5185,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1900 117),Z6158,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2487,Z7005,Z2487,Z2487⟩,⟨Z3651,Z7719,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1254 57),Z5571,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2091 57),Z6582,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2762 53),Z7177,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z4528,Z436,Z436⟩,⟨Z1448,(R Z5744 u124 124),Z1448,Z1448⟩,⟨(R (R Z2289 u106 106) u124 124),Z6768,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3015 57),Z7316,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z667 14),Z4730,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1735,(R Z5860 u124 124),Z1735,Z1735⟩,⟨(R u15 Z2410 15),Z6897,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3430,Z7466,Z3430,Z3430⟩⟩,⟨⟨Z967,Z5456,Z967,Z967⟩,⟨Z1949,Z6222,Z1949,Z1949⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7034,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3710,Z7759,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z7834,(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),Z5489,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1983,Z6284,Z1983,Z1983⟩,⟨Z2647,Z7069,Z2647,Z2647⟩⟩,⟨⟨Z228,(R Z4330 u106 106),Z228,Z228⟩,⟨(R u90 Z1332 90),(R Z5670 u106 106),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2194,Z6674,Z2194,Z2194⟩,⟨(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z7211,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4581 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1528 96),(R Z5772 u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2336,Z6798,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7359,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),Z5137,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1816,Z6002,Z1816,Z1816⟩,⟨Z2441,Z6924,Z2441,Z2441⟩,⟨Z3548,Z7535,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3799,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,Z5530,Z1101,Z1101⟩,⟨(R Z2024 u119 119),Z6338,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u120 Z2704 120),Z7119,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4398,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1364,(R Z5695 u124 124),Z1364,Z1364⟩,⟨Z2225,Z6732,Z2225,Z2225⟩,⟨(R u121 Z2936 121),Z7254,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4624,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5800,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u14 Z2358 14),Z6840,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7399 u88 88),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z5166,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1854 68),Z6092,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u64 Z2468 64),Z6944,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3595,(R Z7673 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3862,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R (R u87 Z1178 87) u88 88) u119 119),Z5554,(R (R (R u87 Z1178 87) u88 88) u119 119),(R (R (R u87 Z1178 87) u88 88) u119 119)⟩,⟨Z2065,(R Z6478 u88 88),Z2065,Z2065⟩,⟨(R u117 Z2741 117),Z7153,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z384 u88 88),Z4506,(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1403,(R Z5722 u124 124),Z1403,Z1403⟩,⟨Z2245,Z6749,Z2245,Z2245⟩,⟨(R u57 Z2954 57),Z7294,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4686,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u1 Z1663 1),(R Z5836 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6874,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3351,Z7444,Z3351,Z3351⟩⟩,⟨⟨Z913,Z5192,Z913,Z913⟩,⟨(R u117 Z1913 117),Z6174,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2495,Z7012,Z2495,Z2495⟩,⟨Z3675,Z7728,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5576,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2121 121),Z6602,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7181,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4544 u124 124),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1472,Z5752,Z1472,Z1472⟩,⟨(R Z2293 u124 124),Z6773,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3039 121),(R Z7333 u88 88),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z671 14),Z5095,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1761,Z5868,Z1761,Z1761⟩,⟨(R u15 Z2414 15),(R Z6905 u88 88),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3463,Z7471,Z3463,Z3463⟩⟩,⟨⟨(R u4 Z978 4),Z5463,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1961,Z6236,Z1961,Z1961⟩,⟨Z2581,Z7044,Z2581,Z2581⟩,⟨Z3718,Z7777,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,Z7804,(R u1 Z6 1)⟩,⟨(R u4 Z989 4),(R Z5472 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,Z6252,Z1966,Z1966⟩,⟨Z2602,Z7053,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z174 68),Z4164,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u90 Z1315 90),(R Z5585 u124 124),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2140,Z6622,Z2140,Z2140⟩,⟨(R u117 Z2787 117),(R Z7190 u88 88),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z523,(R Z4554 u106 106),Z523,Z523⟩,⟨Z1487,(R (R Z5758 u106 106) u124 124),Z1487,Z1487⟩,⟨Z2318,(R Z6781 u88 88),Z2318,Z2318⟩,⟨(R u64 Z3063 64),Z7343,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u15 Z706 15),Z5107,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1782,Z5966,Z1782,Z1782⟩,⟨(R u15 Z2419 15),Z6910,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3489,Z7479,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5497,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2001,(R Z6302 u88 88),Z2001,Z2001⟩,⟨(R Z2661 u119 119),Z7074,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z251,Z4350,Z251,Z251⟩,⟨(R u90 Z1339 90),Z5675,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2212,Z6694,Z2212,Z2212⟩,⟨(R u57 Z2922 57),(R Z7235 u88 88),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4589,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5781 u106 106),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2347,(R Z6820 u88 88),Z2347,Z2347⟩,⟨Z3183,Z7372,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z722 15),(R Z5149 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1827 4),Z6022,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2452 u79 79),Z6929,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3579,Z7602,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,(R Z5539 u124 124),Z1122,Z1122⟩,⟨Z2030,(R Z6402 u88 88),Z2030,Z2030⟩,⟨(R u53 Z2724 53),Z7129,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4416,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1375,(R Z5706 u124 124),Z1375,Z1375⟩,⟨Z2233,Z6737,Z2233,Z2233⟩,⟨(R u121 Z2941 121),Z7268,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z4648,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u87 Z1594 87),(R Z5814 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u14 Z2363 14),Z6850,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u64 Z3267 64),(R Z7424 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5175 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),Z6130,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 Z2473 64),Z6988,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3633,Z7694,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5563 u124 124),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u120 Z2072 120),Z6518,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2751 117),Z7163,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4514 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5730,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2263,Z6758,Z2263,Z2263⟩,⟨(R u57 Z3001 57),Z7299,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4721 u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1706,(R Z5844 u124 124),Z1706,Z1706⟩,⟨Z2402,Z6884,Z2402,Z2402⟩,⟨Z3359,Z7450,Z3359,Z3359⟩⟩,⟨⟨Z945,Z5429,Z945,Z945⟩,⟨Z1935,Z6206,Z1935,Z1935⟩,⟨(R Z2504 u128 128),Z7020,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3690,Z7744,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,Z7813,(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),Z5479,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1972,Z6260,Z1972,Z1972⟩,⟨Z2610,Z7058,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z208 65),Z4182,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u90 Z1325 90),Z5661,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2151,Z6642,Z2151,Z2151⟩,⟨(R u53 Z2818 53),Z7194,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4562 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1499,(R Z5762 u106 106),Z1499,Z1499⟩,⟨Z2322,Z6786,Z2322,Z2322⟩,⟨Z3072,Z7349,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z710 15),(R Z5112 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1802,Z5978,Z1802,Z1802⟩,⟨Z2429,Z6914,Z2429,Z2429⟩,⟨Z3498,Z7486,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R Z5506 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2008,Z6312,Z2008,Z2008⟩,⟨Z2668,Z7078,Z2668,Z2668⟩⟩,⟨⟨(R Z279 u78 78),Z4364,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1346,Z5680,Z1346,Z1346⟩,⟨Z2216,Z6715,Z2216,Z2216⟩,⟨(R u57 Z2929 57),Z7243,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4610 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1566,(R Z5788 u106 106),Z1566,Z1566⟩,⟨Z2351,(R Z6825 u88 88),Z2351,Z2351⟩,⟨(R Z3208 u128 128),Z7384,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5155 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u4 Z1834 4),Z6042,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u64 Z2460 64),Z6937,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3585,(R Z7649 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,(R Z5544 u106 106),Z1127,Z1127⟩,⟨(R Z2056 u56 56),Z6430,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u53 Z2731 53),Z7134,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4476 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1388,(R Z5711 u106 106),Z1388,Z1388⟩,⟨Z2237,Z6741,Z2237,Z2237⟩,⟨(R u121 Z2945 121),Z7280,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4666,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),Z5821,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u14 Z2367 14),Z6858,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z7431 u88 88),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z864,(R Z5180 u124 124),Z864,Z864⟩,⟨(R u53 Z1879 53),Z6146,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2482,Z6998,Z2482,Z2482⟩,⟨Z3644,Z7713,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1235,Z5567,Z1235,Z1235⟩,⟨Z2083,Z6556,Z2083,Z2083⟩,⟨(R u53 Z2759 53),Z7173,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4522,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5737,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2268,Z6764,Z2268,Z2268⟩,⟨(R u57 Z3011 57),Z7303,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4726 u124 124),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1726,(R Z5851 u124 124),Z1726,Z1726⟩,⟨Z2407,Z6892,Z2407,Z2407⟩,⟨Z3422,Z7462,Z3422,Z3422⟩⟩,⟨⟨(R u87 Z954 87),(R Z5451 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1945,Z6217,Z1945,Z1945⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7028,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3696,Z7754,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z7827,(R u65 Z20 65)⟩,⟨Z1023,Z5486,Z1023,Z1023⟩,⟨Z1976,Z6276,Z1976,Z1976⟩,⟨Z2634,Z7063,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z4188,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u90 Z1329 90),(R Z5666 u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2161,Z6662,Z2161,Z2161⟩,⟨(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z7198,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨Z546,(R Z4572 u106 106),Z546,Z546⟩,⟨(R u14 Z1510 14),(R Z5768 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2328,Z6790,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7356,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z714 15),Z5132,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1813,Z5990,Z1813,Z1813⟩,⟨Z2435,Z6921,Z2435,Z2435⟩,⟨Z3531,Z7522,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1092,Z5525,Z1092,Z1092⟩,⟨Z2016,Z6330,Z2016,Z2016⟩,⟨(R u120 Z2693 120),(R Z7109 u88 88),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u87 Z323 87),(R Z4382 u106 106),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1353,(R Z5690 u124 124),Z1353,Z1353⟩,⟨Z2222,Z6725,Z2222,Z2222⟩,⟨(R u121 Z2933 121),Z7250,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4618,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1580 96),Z5795,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u14 Z2355 14),Z6835,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 Z3221 64),Z7390,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5159,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u68 Z1848 68),Z6078,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2465,Z6941,Z2465,Z2465⟩,⟨Z3591,(R Z7662 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3859,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u87 Z1169 87),(R Z5549 u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2061,(R Z6466 u88 88),Z2061,Z2061⟩,⟨(R u117 Z2738 117),Z7142,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4496,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1392,(R Z5716 u106 106),Z1392,Z1392⟩,⟨Z2241,Z6745,Z2241,Z2241⟩,⟨(R u57 Z2949 57),Z7288,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4676,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5827,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨Z2388,Z6869,Z2388,Z2388⟩,⟨Z3331,Z7439,Z3331,Z3331⟩⟩,⟨⟨(R u90 Z901 90),Z5186,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 Z1905 117),Z6162,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2489,Z7006,Z2489,Z2489⟩,⟨Z3670,Z7723,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5572,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2093 57),Z6585,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2763 53),Z7178,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z4530,Z440,Z440⟩,⟨Z1469,Z5746,Z1469,Z1469⟩,⟨(R Z2290 u106 106),Z6769,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),Z7317,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z668 14),Z4732,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1736,(R Z5861 u124 124),Z1736,Z1736⟩,⟨(R u15 Z2411 15),Z6898,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3456,Z7468,Z3456,Z3456⟩⟩,⟨⟨Z970,Z5457,Z970,Z970⟩,⟨Z1950,Z6224,Z1950,Z1950⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7037,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3712,Z7760,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,Z7837,(R u65 Z24 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5491 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1984,Z6286,Z1984,Z1984⟩,⟨Z2648,(R Z7070 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u14 Z236 14),(R Z4332 u106 106),(R u14 Z236 14),(R u14 Z236 14)⟩,⟨(R u90 Z1335 90),(R Z5671 u106 106),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2196,Z6678,Z2196,Z2196⟩,⟨(R u57 Z2916 57),Z7212,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4582 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1530 96),(R Z5773 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2342,Z6802,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7364,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z718 15),Z5142,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1817,Z6006,Z1817,Z1817⟩,⟨Z2444,Z6925,Z2444,Z2444⟩,⟨Z3550,Z7541,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1108,Z5531,Z1108,Z1108⟩,⟨(R Z2026 u119 119),Z6340,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u120 Z2705 120),Z7120,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4402,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1367,Z5697,Z1367,Z1367⟩,⟨Z2226,Z6733,Z2226,Z2226⟩,⟨(R u121 Z2937 121),Z7259,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4638 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1586 96),Z5801,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2359,Z6842,Z2359,Z2359⟩,⟨(R (R Z3259 u119 119) u128 128),Z7400,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R Z5169 u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1857 68),Z6094,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2469,(R Z6976 u88 88),Z2469,Z2469⟩,⟨Z3596,(R Z7674 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u119 119),Z5557,(R (R (R u87 Z1179 87) u88 88) u119 119),(R (R (R u87 Z1179 87) u88 88) u119 119)⟩,⟨(R u120 Z2066 120),(R Z6482 u88 88),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u117 Z2747 117),Z7154,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4508,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1404,Z5723,Z1404,Z1404⟩,⟨Z2248,(R Z6752 u88 88),Z2248,Z2248⟩,⟨(R u121 Z2977 121),(R Z7295 u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z656 14),Z4688,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u65 Z1689 65),Z5837,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2398 u78 78),Z6875,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3352,Z7445,Z3352,Z3352⟩⟩,⟨⟨Z917,Z5423,Z917,Z917⟩,⟨(R u117 Z1914 117),Z6176,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2498,Z7013,Z2498,Z2498⟩,⟨Z3677,Z7730,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3890,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1274 121),(R Z5578 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z6606,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7182,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4546,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1473,(R Z5753 u106 106),Z1473,Z1473⟩,⟨(R (R Z2294 u106 106) u124 124),Z6774,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3040 121),(R Z7334 u88 88),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z672 14),Z5096,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1762 u106 106),(R Z5872 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2415,Z6906,Z2415,Z2415⟩,⟨Z3464,Z7472,Z3464,Z3464⟩⟩,⟨⟨(R u4 Z982 4),(R Z5465 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1962,Z6242,Z1962,Z1962⟩,⟨Z2582,Z7047,Z2582,Z2582⟩,⟨Z3719,Z7787,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,Z7808,(R u1 Z7 1)⟩,⟨(R u4 Z990 4),Z5474,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1968,Z6254,Z1968,Z1968⟩,⟨Z2605,Z7055,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z202 65),Z4167,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u90 Z1316 90),Z5586,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2145,Z6630,Z2145,Z2145⟩,⟨(R u117 Z2788 117),Z7191,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z529,(R Z4556 u106 106),Z529,Z529⟩,⟨Z1495,(R Z5759 u106 106),Z1495,Z1495⟩,⟨Z2319,Z6782,Z2319,Z2319⟩,⟨(R u64 Z3069 64),Z7344,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z707 15),Z5108,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1787,Z5968,Z1787,Z1787⟩,⟨(R u15 Z2420 15),Z6911,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3491,Z7480,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5498,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2003,Z6306,Z2003,Z2003⟩,⟨(R Z2662 u119 119),Z7075,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4358 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u90 Z1340 90),(R Z5677 u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2213,Z6702,Z2213,Z2213⟩,⟨(R u57 Z2926 57),(R Z7236 u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4593,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1541 96),(R Z5782 u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2348,(R Z6821 u88 88),Z2348,Z2348⟩,⟨(R Z3205 u128 128),Z7373,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z723 15),(R Z5150 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1828 4),Z6034,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2453 u79 79),(R Z6934 u88 88),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3581,Z7613,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1124 u88 88),Z5540,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2032,Z6406,Z2032,Z2032⟩,⟨(R u53 Z2725 53),Z7131,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4418,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1377,Z5707,Z1377,Z1377⟩,⟨Z2234,Z6738,Z2234,Z2234⟩,⟨(R u121 Z2942 121),Z7269,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z609 14),Z4656,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u87 Z1597 87),(R Z5815 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u14 Z2364 14),Z6851,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u64 Z3270 64),(R Z7428 u88 88),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z845 65),Z5176,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z6134,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u64 Z2474 64),Z6989,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3637,Z7702,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R (R Z1206 u23 23) u32 32) u56 56),Z5564,(R (R (R Z1206 u23 23) u32 32) u56 56),(R (R (R Z1206 u23 23) u32 32) u56 56)⟩,⟨(R u120 Z2073 120),Z6526,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u117 Z2752 117) u119 119),Z7164,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4516 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5731,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2264,Z6759,Z2264,Z2264⟩,⟨(R u57 Z3002 57),Z7300,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4722 u124 124),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1712,Z5845,Z1712,Z1712⟩,⟨Z2403,Z6885,Z2403,Z2403⟩,⟨Z3373,Z7457,Z3373,Z3373⟩⟩,⟨⟨(R u87 Z948 87),Z5445,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1937,Z6210,Z1937,Z1937⟩,⟨(R Z2505 u128 128),Z7023,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3691,Z7749,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z7819,(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),Z5480,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,Z6262,Z1973,Z1973⟩,⟨Z2611,Z7059,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z212 65),Z4183,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u90 Z1326 90),(R Z5663 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2154,Z6646,Z2154,Z2154⟩,⟨(R u53 Z2820 53),Z7195,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z543,(R Z4563 u106 106),Z543,Z543⟩,⟨Z1500,(R (R Z5765 u106 106) u124 124),Z1500,Z1500⟩,⟨Z2323,Z6787,Z2323,Z2323⟩,⟨Z3076,Z7350,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z711 15),Z5113,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1803,(R Z5982 u88 88),Z1803,Z1803⟩,⟨Z2430,Z6915,Z2430,Z2430⟩,⟨Z3503,(R Z7508 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5507 u124 124),Z1076,Z1076⟩,⟨Z2010,Z6318,Z2010,Z2010⟩,⟨Z2680,Z7079,Z2680,Z2680⟩⟩,⟨⟨(R Z280 u78 78),Z4366,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1347,(R Z5684 u124 124),Z1347,Z1347⟩,⟨Z2219,Z6716,Z2219,Z2219⟩,⟨(R u121 Z2930 121),Z7244,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4612 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1569 15),Z5789,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u14 Z2352 14),Z6829,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3209,Z7385,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z728 15),(R Z5156 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1836 4),Z6044,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 Z2462 64),Z6938,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3586,(R Z7656 u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3840,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1128 u88 88),(R Z5545 u106 106),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2057,Z6434,Z2057,Z2057⟩,⟨(R u53 Z2732 53),Z7139,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4480,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1389,(R Z5712 u106 106),Z1389,Z1389⟩,⟨Z2238,Z6742,Z2238,Z2238⟩,⟨Z2946,Z7283,Z2946,Z2946⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4668,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1644 96),Z5822,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u14 Z2368 14),Z6859,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),(R Z7432 u88 88),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨Z877,Z5181,Z877,Z877⟩,⟨(R u53 Z1885 53),Z6150,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2484,Z7003,Z2484,Z2484⟩,⟨Z3645,Z7714,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1248 57),(R Z5569 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6570,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2760 53),Z7174,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4524,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5740 u124 124),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2273,Z6766,Z2273,Z2273⟩,⟨(R u57 Z3012 57),Z7304,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4727 u124 124),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1729,Z5852,Z1729,Z1729⟩,⟨(R u15 Z2408 15),Z6893,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3427,Z7463,Z3427,Z3427⟩⟩,⟨⟨(R u87 Z956 87),Z5452,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1947,Z6218,Z1947,Z1947⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7031,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3707,Z7755,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z7828,(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z5487,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,Z6278,Z1977,Z1977⟩,⟨Z2635,Z7064,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z4314,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u90 Z1330 90),(R Z5667 u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2162,Z6666,Z2162,Z2162⟩,⟨(R u120 (R (R Z2908 u88 88) u119 119) 120),Z7199,(R u120 (R (R Z2908 u88 88) u119 119) 120),(R u120 (R (R Z2908 u88 88) u119 119) 120)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4578 u106 106) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u14 Z1520 14),(R Z5769 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2330,Z6791,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7357,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z715 15),(R Z5135 u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1814,Z5994,Z1814,Z1814⟩,⟨Z2438,Z6922,Z2438,Z2438⟩,⟨Z3546,Z7523,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,Z5527,Z1093,Z1093⟩,⟨Z2018,Z6334,Z2018,Z2018⟩,⟨(R u120 Z2698 120),(R Z7114 u88 88),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z329 u79 79),Z4386,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1358,Z5691,Z1358,Z1358⟩,⟨Z2223,Z6727,Z2223,Z2223⟩,⟨(R u121 Z2934 121),Z7252,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4620,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5796,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2356,Z6837,Z2356,Z2356⟩,⟨Z3237,Z7392,Z3237,Z3237⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z5163,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1851 68),Z6086,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 Z2466 64),Z6942,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3593,(R Z7663 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3860,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1172 87),(R Z5550 u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u120 Z2062 120),(R Z6470 u88 88),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u117 Z2739 117),Z7148,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4502 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1393,Z5717,Z1393,Z1393⟩,⟨Z2242,Z6746,Z2242,Z2242⟩,⟨(R u57 Z2951 57),Z7290,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4682 u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z5831,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨(R Z2395 u106 106),Z6870,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3337,Z7440,Z3337,Z3337⟩⟩,⟨⟨(R u90 Z905 90),(R Z5190 u124 124),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1909 117),Z6170,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2491,Z7009,Z2491,Z2491⟩,⟨Z3671,Z7724,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5574 u124 124),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2095 57),Z6592,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7179,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u14 Z453 14),Z4534,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1470,(R Z5750 u124 124),Z1470,Z1470⟩,⟨(R (R Z2291 u106 106) u124 124),Z6770,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3037 121),Z7322,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z669 14),Z5088,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1750,Z5862,Z1750,Z1750⟩,⟨Z2412,Z6901,Z2412,Z2412⟩,⟨Z3460,Z7469,Z3460,Z3460⟩⟩,⟨⟨(R u4 Z973 4),(R Z5461 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,Z6226,Z1954,Z1954⟩,⟨Z2560,Z7038,Z2560,Z2560⟩,⟨Z3713,Z7764,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,Z7843,(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),Z5492,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1986,Z6288,Z1986,Z1986⟩,⟨Z2649,Z7071,Z2649,Z2649⟩⟩,⟨⟨(R u14 Z242 14),Z4334,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u90 Z1336 90),Z5672,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2198,Z6682,Z2198,Z2198⟩,⟨(R u57 Z2917 57),Z7222,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4583 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u90 Z1531 90),(R (R Z5776 u106 106) u124 124),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2344,Z6814,Z2344,Z2344⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7365,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z5145 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,⟨(R Z2449 u79 79),Z6926,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3551,Z7548,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3806,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1110,Z5534,Z1110,Z1110⟩,⟨(R Z2027 u119 119),Z6342,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2716 u124 124),Z7123,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4410 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1370,Z5700,Z1370,Z1370⟩,⟨Z2228,Z6734,Z2228,Z2228⟩,⟨(R u121 Z2938 121),Z7260,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z595,Z4642,Z595,Z595⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5804 u124 124),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2360,Z6843,Z2360,Z2360⟩,⟨(R (R Z3261 u119 119) u128 128),Z7407,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5170,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1859 68),Z6106,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u64 Z2470 64),(R Z6978 u88 88),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3606,(R Z7678 u88 88),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u119 119),Z5558,(R (R (R u87 Z1180 87) u88 88) u119 119),(R (R (R u87 Z1180 87) u88 88) u119 119)⟩,⟨Z2067,Z6494,Z2067,Z2067⟩,⟨(R u117 Z2748 117),Z7158,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4509,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5724,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2253,Z6753,Z2253,Z2253⟩,⟨(R u121 (R u90 Z2979 90) 121),Z7296,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4692,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1692 65),(R Z5840 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6876,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3353,Z7447,Z3353,Z3353⟩⟩,⟨⟨(R Z938 u23 23),Z5424,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u117 Z1917 117),(R Z6186 u88 88),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2501 u128 128),Z7014,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3683,Z7737,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3891,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1276 121),Z5579,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z6610,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2784 117),Z7183,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z4550,Z493,Z493⟩,⟨Z1476,(R Z5754 u106 106),Z1476,Z1476⟩,⟨Z2295,Z6775,Z2295,Z2295⟩,⟨(R u121 Z3041 121),(R Z7338 u88 88),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u14 Z675 14),(R Z5099 u124 124),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R Z1763 u106 106),Z5954,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u15 Z2416 15),Z6907,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3465,Z7474,Z3465,Z3465⟩⟩,⟨⟨(R u4 Z984 4),(R Z5466 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1963,(R Z6246 u88 88),Z1963,Z1963⟩,⟨Z2585,Z7048,Z2585,Z2585⟩,⟨Z3721,Z7788,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,Z7809,(R u1 Z8 1)⟩,⟨(R u68 Z999 68),Z5476,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1970,Z6256,Z1970,Z1970⟩,⟨Z2607,(R Z7056 u88 88),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z206 65),(R Z4178 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u90 Z1317 90),(R Z5653 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2147,Z6634,Z2147,Z2147⟩,⟨(R u117 Z2789 117),Z7192,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z535,(R Z4558 u106 106),Z535,Z535⟩,⟨Z1496,(R Z5760 u106 106),Z1496,Z1496⟩,⟨Z2320,Z6783,Z2320,Z2320⟩,⟨(R u64 Z3070 64),Z7345,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z708 15),Z5109,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨(R u15 Z2421 15),Z6912,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3493,Z7483,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5501,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2005,Z6309,Z2005,Z2005⟩,⟨(R Z2665 u119 119),Z7076,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4360 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1341,Z5678,Z1341,Z1341⟩,⟨Z2214,Z6713,Z2214,Z2214⟩,⟨(R u57 Z2927 57),Z7238,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4600,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,(R (R Z5786 u106 106) u124 124),Z1553,Z1553⟩,⟨Z2349,(R Z6823 u88 88),Z2349,Z2349⟩,⟨(R Z3206 u128 128),Z7379,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u15 Z724 15),(R Z5151 u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1831 4),Z6036,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2454,Z6935,Z2454,Z2454⟩,⟨Z3582,(R Z7639 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1125 u88 88),Z5541,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2052,Z6410,Z2052,Z2052⟩,⟨(R u53 Z2728 53),Z7132,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4420,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1379,(R Z5709 u106 106),Z1379,Z1379⟩,⟨Z2235,Z6739,Z2235,Z2235⟩,⟨(R u121 Z2943 121),Z7273,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4662 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1633 96),Z5816,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2365,Z6852,Z2365,Z2365⟩,⟨(R u64 Z3276 64),(R Z7429 u88 88),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z851 65),Z5177,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨Z2476,Z6992,Z2476,Z2476⟩,⟨Z3641,Z7707,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R (R Z1207 u23 23) u32 32) u56 56),Z5565,(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R (R Z1207 u23 23) u32 32) u56 56)⟩,⟨(R u120 Z2076 120),Z6538,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2753,Z7167,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),Z4518,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1425 96),(R Z5735 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2265,Z6760,Z2265,Z2265⟩,⟨(R u57 Z3003 57),Z7301,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4723 u124 124),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1720,Z5846,Z1720,Z1720⟩,⟨(R u15 Z2405 15),Z6886,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3413,Z7458,Z3413,Z3413⟩⟩,⟨⟨(R u87 Z950 87),Z5446,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1939,Z6213,Z1939,Z1939⟩,⟨(R Z2506 u128 128),Z7024,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3692,Z7750,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,Z7823,(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),Z5481,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,Z6270,Z1974,Z1974⟩,⟨Z2613,Z7060,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z4184,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u90 Z1327 90),(R Z5664 u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2157,Z6654,Z2157,Z2157⟩,⟨(R u120 Z2897 120),Z7196,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4564 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u14 Z1508 14),(R Z5766 u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2325,Z6788,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7351,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z712 15),Z5114,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1805,Z5986,Z1805,Z1805⟩,⟨Z2432,Z6917,Z2432,Z2432⟩,⟨Z3505,Z7517,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z5508,Z1088,Z1088⟩,⟨Z2012,Z6322,Z2012,Z2012⟩,⟨Z2681,Z7080,Z2681,Z2681⟩⟩,⟨⟨Z281,Z4368,Z281,Z281⟩,⟨Z1349,Z5685,Z1349,Z1349⟩,⟨Z2220,(R Z6719 u88 88),Z2220,Z2220⟩,⟨(R u121 Z2931 121),Z7245,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4614,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1572 15),(R Z5793 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2353,Z6830,Z2353,Z2353⟩,⟨Z3211,Z7388,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z729 15),Z5157,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1837 4),(R Z6054 u88 88),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2463,Z6939,Z2463,Z2463⟩,⟨Z3587,(R Z7657 u88 88),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1166 87),(R Z5546 u106 106),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2058,(R Z6450 u88 88),Z2058,Z2058⟩,⟨(R u53 Z2735 53),Z7140,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4484,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1390,(R (R Z5714 u106 106) u124 124),Z1390,Z1390⟩,⟨Z2239,Z6743,Z2239,Z2239⟩,⟨(R u57 Z2947 57),Z7284,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4670,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5825 u124 124),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2376,Z6860,Z2376,Z2376⟩,⟨Z3317,Z7434,Z3317,Z3317⟩⟩,⟨⟨(R Z885 u26 26),Z5182,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1893,Z6154,Z1893,Z1893⟩,⟨Z2485,Z7004,Z2485,Z2485⟩,⟨Z3647,Z7715,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1253 57),Z5570,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2089 57),Z6581,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2761 53),(R Z7176 u88 88),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4526,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨Z2275,(R Z6767 u88 88),Z2275,Z2275⟩,⟨(R u57 Z3013 57),Z7315,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4728 u124 124),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1734,Z5855,Z1734,Z1734⟩,⟨Z2409,Z6895,Z2409,Z2409⟩,⟨Z3428,Z7464,Z3428,Z3428⟩⟩,⟨⟨(R u87 Z961 87),Z5453,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1948,Z6221,Z1948,Z1948⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7032,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3708,Z7756,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7833,(R u65 Z22 65)⟩,⟨(R u53 Z1041 53),Z5488,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1982,Z6280,Z1982,Z1982⟩,⟨Z2639,Z7065,Z2639,Z2639⟩⟩,⟨⟨Z225,Z4326,Z225,Z225⟩,⟨(R u90 Z1331 90),(R (R Z5669 u106 106) u124 124),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2189,Z6673,Z2189,Z2189⟩,⟨(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z7200,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4580 u106 106) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z5771 u106 106) u124 124),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2334,Z6796,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7358,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),Z5136,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1815,Z5998,Z1815,Z1815⟩,⟨Z2439,Z6923,Z2439,Z2439⟩,⟨Z3547,Z7528,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3791,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,(R Z5529 u124 124),Z1100,Z1100⟩,⟨Z2021,Z6336,Z2021,Z2021⟩,⟨(R u120 Z2699 120),Z7118,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z334,Z4390,Z334,Z334⟩,⟨Z1363,Z5692,Z1363,Z1363⟩,⟨Z2224,Z6728,Z2224,Z2224⟩,⟨(R u121 Z2935 121),Z7253,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4622,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1583 96),(R Z5799 u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u14 Z2357 14),Z6839,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3256,Z7393,Z3256,Z3256⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5164,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1853 68),Z6088,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2467,Z6943,Z2467,Z2467⟩,⟨Z3594,(R Z7669 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u119 119),Z5552,(R (R (R u87 Z1177 87) u88 88) u119 119),(R (R (R u87 Z1177 87) u88 88) u119 119)⟩,⟨(R u120 Z2064 120),(R Z6474 u88 88),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u117 Z2740 117),Z7149,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4504 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,Z5718,Z1394,Z1394⟩,⟨Z2243,Z6748,Z2243,Z2243⟩,⟨(R u57 Z2952 57),Z7293,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4684 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z5835 u124 124),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6871,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3341,Z7441,Z3341,Z3341⟩⟩,⟨⟨(R u90 Z908 90),(R Z5191 u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1911 117),Z6172,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2493,Z7011,Z2493,Z2493⟩,⟨Z3674,Z7727,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5575,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2099 57),Z6594,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7180,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4542 u124 124),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1471,(R Z5751 u124 124),Z1471,Z1471⟩,⟨(R (R Z2292 u106 106) u124 124),Z6771,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3038 121),Z7328,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u14 Z670 14),Z5090,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1760 u106 106),(R Z5866 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2413,Z6902,Z2413,Z2413⟩,⟨Z3462,Z7470,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z976 4),Z5462,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1959,Z6234,Z1959,Z1959⟩,⟨Z2576,Z7042,Z2576,Z2576⟩,⟨Z3716,Z7772,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,Z7846,(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),Z5493,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1995,Z6294,Z1995,Z1995⟩,⟨Z2659,Z7072,Z2659,Z2659⟩⟩,⟨⟨(R u14 Z243 14),Z4338,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u90 Z1337 90),Z5673,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2207,Z6690,Z2207,Z2207⟩,⟨(R u57 Z2918 57),Z7224,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4586 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1535,(R Z5777 u106 106),Z1535,Z1535⟩,⟨Z2345,(R Z6818 u88 88),Z2345,Z2345⟩,⟨Z3158,Z7366,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z720 15),Z5146,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1822 4),Z6016,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2450 u79 79),Z6927,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3574,Z7557,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3808,Z88,Z88⟩,⟨Z1119,Z5535,Z1119,Z1119⟩,⟨(R Z2028 u119 119),Z6370,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u53 Z2721 53),Z7124,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4412 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1372,Z5701,Z1372,Z1372⟩,⟨Z2230,Z6735,Z2230,Z2230⟩,⟨(R u121 Z2939 121),Z7261,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,Z4644,Z599,Z599⟩,⟨(R u87 Z1590 87),Z5805,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u14 Z2361 14),Z6844,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3263 u119 119),Z7419,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u1 Z814 1),Z5171,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),Z6110,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u64 Z2471 64),(R Z6979 u88 88),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3613,(R Z7679 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R u87 Z1181 87) u119 119),Z5559,(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨(R u120 Z2068 120),Z6506,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2749 117),Z7159,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4510,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1418 u26 26),Z5725,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2254,Z6754,Z2254,Z2254⟩,⟨(R u121 (R u90 Z2981 90) 121),Z7297,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4698 u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u65 Z1698 65),Z5841,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6878,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3355,Z7448,Z3355,Z3355⟩⟩,⟨⟨(R Z942 u23 23),Z5426,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1924,Z6194,Z1924,Z1924⟩,⟨Z2502,Z7017,Z2502,Z2502⟩,⟨Z3684,Z7738,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3892,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),Z5580,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6614,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2785 117),Z7184,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4551,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1479,(R Z5755 u106 106),Z1479,Z1479⟩,⟨Z2299,Z6776,Z2299,Z2299⟩,⟨(R Z3050 u124 124),(R Z7339 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u14 Z676 14),Z5100,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1764 u106 106),Z5958,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u15 Z2417 15),Z6908,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3467,Z7475,Z3467,Z3467⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5470 u106 106) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1964,(R Z6248 u88 88),Z1964,Z1964⟩,⟨Z2598,Z7049,Z2598,Z2598⟩,⟨Z3722,Z7791,Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28341 ok28341)
