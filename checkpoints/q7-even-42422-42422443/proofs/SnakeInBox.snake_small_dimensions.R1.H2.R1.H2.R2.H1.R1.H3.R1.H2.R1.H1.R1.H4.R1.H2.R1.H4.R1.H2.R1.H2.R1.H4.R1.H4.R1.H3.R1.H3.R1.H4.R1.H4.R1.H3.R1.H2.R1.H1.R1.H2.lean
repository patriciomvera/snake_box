import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s19253 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1144014371513876510) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 1080990362728530022) (lf 15637749927) (lf 15637749927)) (lf 8781650092566125297806) (lf 3309863)) (node (node (lf 7453250302387237781643) (lf 1144040760732860460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607917) (lf 1022420479572934678) (lf 132504104607917) (lf 132504104607917)) (lf 59930430971973) (lf 3539301)) (node (node (lf 819742003801809030) (lf 8855364996966898057270) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 35738222026797) (lf 1130506872374657072) (lf 35738222026797) (lf 35738222026797)) (lf 7449927759) (lf 94566926286892)) (node (node (lf 122608365592731) (lf 1144027567935307840) (lf 122608365592731) (lf 122608365592731)) (node (lf 8338874188302428700867) (lf 7010609506107596963860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1024123) (lf 113258757996620))) (node (node (node (lf 1089541) (lf 86867459014686) (lf 1089541) (lf 1089541)) (node (lf 1532075) (lf 1022421578413490188) (lf 1532075) (lf 1532075)) (lf 6107586627) (lf 3440955)) (node (node (lf 10671480971) (lf 102262903357492) (lf 10671480971) (lf 10671480971)) (node (lf 29140480991253) (lf 1130500273828397082) (lf 29140480991253) (lf 29140480991253)) (lf 1908841) (lf 3473779)) (node (node (lf 50031738740763) (lf 1144046258962169910) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 1022431477239513148) (lf 35738356244511) (lf 35738356244511)) (lf 132507057856721) (lf 9060712500)) (node (node (lf 1297071879269580816) (lf 1080977167783411788) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1035937878814244998) (lf 7674701301061115166742) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 25770721344) (lf 113258758373454))) (node (node (node (lf 1630343) (lf 139648580665374) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 1130506870092955662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12618104422856315781190) (lf 3457359)) (node (node (lf 10805715087) (lf 139651801792564) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091751) (lf 1022424878290599968) (lf 105015777091751) (lf 105015777091751)) (lf 614443) (lf 3244417)) (node (node (lf 1548443) (lf 139650459598906) (lf 1548443) (lf 1548443)) (node (lf 17114325179) (lf 138001863344196) (lf 17114325179) (lf 17114325179)) (lf 2007267) (lf 100064618840118)) (node (node (lf 11208532131) (lf 113255738146894) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 6936723459416915230756) (lf 15638012101) (lf 15638012101)) (lf 3260685) (lf 9060712538))) (node (node (node (lf 1253521) (lf 8486340038001930223660) (lf 1253521) (lf 1253521)) (node (lf 1071961176731336846) (lf 1022421578950361108) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 14966972575) (lf 3211609)) (node (node (lf 10403094675) (lf 8855274924974350483510) (lf 10403094675) (lf 10403094675)) (node (lf 864792845495894168) (lf 1022421580024102948) (lf 864792845495894168) (lf 864792845495894168)) (lf 9224444023323630321834) (lf 86870344892446)) (node (node (lf 34636831121431) (lf 1080966172667314234) (lf 34636831121431) (lf 34636831121431)) (node (lf 4362543153) (lf 6051198665889813790732) (lf 4362543153) (lf 4362543153)) (lf 7852433461) (lf 139650460065850)) (node (node (lf 10847144912192706764806) (lf 17046470740) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1695823) (lf 8191237177614407335996) (lf 1695823) (lf 1695823)) (lf 3522847) (lf 17046667271)))) (node (node (node (node (lf 1138821) (lf 837756400431480862) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 124807858315334) (lf 12416589993) (lf 12416589993)) (lf 12396716465226540187664) (lf 3211569)) (node (node (lf 9887797121270128132100) (lf 100060658843700) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 1022425977131155478) (lf 1466419) (lf 1466419)) (lf 107598678076773038304280612) (lf 3506535)) (node (node (lf 5972893719) (lf 1080963973643927606) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 1022425978875985968) (lf 68723570860077) (lf 68723570860077)) (lf 1974511) (lf 139649520541740)) (node (node (lf 7010483411371519295630) (lf 139650862317632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 55531042054213) (lf 6936669408524805292054) (lf 55531042054213) (lf 55531042054213)) (lf 2056379) (lf 9060712524))) (node (node (node (lf 565253) (lf 139648580550686) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 1130512367516958732) (lf 24741897609229) (lf 24741897609229)) (lf 64327135043605) (lf 3350935)) (node (node (lf 1187857) (lf 105558753935412) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 1022431474957811738) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 13282160193960348811304) (lf 3449251)) (node (node (lf 10671579275) (lf 864793389076840506) (lf 10671579275) (lf 10671579275)) (node (lf 12953575611) (lf 1044959920737026108) (lf 12953575611) (lf 12953575611)) (lf 8892402629997261095088) (lf 17046757428)) (node (node (lf 12953329823) (lf 6711574604) (lf 12953329823) (lf 12953329823)) (node (lf 4899528773) (lf 7010609509406131847194) (lf 4899528773) (lf 4899528773)) (lf 3416479) (lf 9060434004))) (node (node (node (lf 335889) (lf 1080950780309930014) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 1130517865209397262) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1549287205720621080) (lf 3244369)) (node (node (lf 11879456909) (lf 8322187316) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 1022431475360464928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2056429) (lf 17046757381)) (node (node (lf 1548449) (lf 1144027567532654650) (lf 1548449) (lf 1548449)) (node (lf 9371810785588751548574) (lf 1130517868967493702) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 2023603) (lf 864793392096739386)) (node (node (lf 55528357437477) (lf 139651801890894) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302231115) (lf 6936804524210208047140) (lf 5302231115) (lf 5302231115)) (lf 3244303) (lf 8926494820))) (node (node (node (lf 1646745) (lf 864785694777147436) (lf 1646745) (lf 1646745)) (node (lf 62126769446957) (lf 1130512368053829652) (lf 62126769446957) (lf 62126769446957)) (lf 1826977) (lf 3359067)) (node (node (lf 46732801122323) (lf 864791189650931766) (lf 46732801122323) (lf 46732801122323)) (node (lf 94905178124558541550665770) (lf 1022431475628900388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7584194637) (lf 86870479306782)) (node (node (lf 52228882915351) (lf 1035930177198932026) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115691421873) (lf 7231970430594467725324) (lf 106115691421873) (lf 106115691421873)) (lf 974903) (lf 105562042433600)) (node (node (lf 1384489) (lf 17046667348) (lf 1384489) (lf 1384489)) (node (lf 52232104501263) (lf 8560181070686570725444) (lf 52232104501263) (lf 52232104501263)) (lf 3277089) (lf 7084324430306089467934)))) (node (node (node (node (lf 1138823) (lf 864777995511398430) (lf 1138823) (lf 1138823)) (node (lf 3020251171) (lf 1022401787203895308) (lf 3020251171) (lf 3020251171)) (lf 14027448465) (lf 3424565)) (node (node (lf 774698310208405636) (lf 100063880069172) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 124804636803094) (lf 3959873587) (lf 3959873587)) (lf 61029942616103) (lf 3391851)) (node (node (lf 5972959257) (lf 1035927976699183158) (lf 5972959257) (lf 5972959257)) (node (lf 68723570810925) (lf 1022439173015715888) (lf 68723570810925) (lf 68723570810925)) (lf 17114718415) (lf 102263641554996)) (node (node (lf 8191210140627843072142) (lf 1035933474257403968) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 109964384813188) (lf 7674566193072293806102) (lf 109964384813188) (lf 109964384813188)) (lf 140203773386943) (lf 17046757452))) (node (node (node (lf 1613957) (lf 927828392979054622) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 1022439170599796748) (lf 33538124849165) (lf 33538124849165)) (lf 5973368903) (lf 3490115)) (node (node (lf 5435957263) (lf 105561438289972) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 1022408385615937568) (lf 31339772698647) (lf 31339772698647)) (lf 1080992019110232232) (lf 3391869)) (node (node (lf 837756402512576650) (lf 864793391358541882) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691372703) (lf 124807321157694) (lf 106115691372703) (lf 106115691372703)) (lf 974965) (lf 100064484343862)) (node (node (lf 12953329817) (lf 8322236492) (lf 12953329817) (lf 12953329817)) (node (lf 5973286981) (lf 6789194540624220913696) (lf 5973286981) (lf 5973286981)) (lf 3211529) (lf 17046741076))) (node (node (node (lf 1187975) (lf 864785690750517292) (lf 1187975) (lf 1187975)) (node (lf 12819243151) (lf 1130485979774369812) (lf 12819243151) (lf 12819243151)) (lf 12765696388194831515674) (lf 3424597)) (node (node (lf 14027202705) (lf 17046388788) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 1022439171941974048) (lf 1515577) (lf 1515577)) (lf 2056431) (lf 837756401035460638)) (node (node (lf 1548429) (lf 102262903570490) (lf 1548429) (lf 1548429)) (node (lf 35738356228145) (lf 1130525565549002822) (lf 35738356228145) (lf 35738356228145)) (lf 1728691) (lf 102263507550266)) (node (node (lf 88255274378863047984037892) (lf 1144046260572782670) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107521035) (lf 7305793448880598712356) (lf 6107521035) (lf 6107521035)) (lf 3195157) (lf 1080990363466727526))) (node (node (node (lf 1006739467) (lf 1144027566593130540) (lf 1006739467) (lf 1006739467)) (node (lf 11216124835161333628944) (lf 1044959918052671508) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 1859683) (lf 3490139)) (node (node (lf 83572884127876) (lf 864791192335286326) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124557991190806554) (lf 1022420480646676518) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8389501005) (lf 94567060111404)) (node (node (lf 86441664369572614550798358) (lf 139650459992122) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7121298999747529801888) (lf 7231862345302922264590) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 17114783975) (lf 105562042564672)) (node (node (lf 3288670245) (lf 139653412601946) (lf 3288670245) (lf 3288670245)) (lf 122609573945547) (lf 3457315) (lf 837756396002246686)))) (node (node (node (node (lf 1335435) (lf 864777998195752990) (lf 1335435) (lf 1335435)) (node (lf 3959775243) (lf 1022408384273760268) (lf 3959775243) (lf 3959775243)) (lf 1080978823360086160) (lf 3424567)) (node (node (lf 9961593089371192508422) (lf 102260219002932) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824099) (lf 1022405086678351898) (lf 12550824099) (lf 12550824099)) (lf 108203214782563297027211302) (lf 3482023)) (node (node (lf 12416393365) (lf 139650191360054) (lf 12416393365) (lf 12416393365)) (node (lf 12953559213) (lf 1130507972691607612) (lf 12953559213) (lf 12953559213)) (lf 62129856913489) (lf 113258757996596)) (node (node (lf 1297054836638023696) (lf 1080969472007602240) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 6912860231) (lf 8560081966206000955414) (lf 6912860231) (lf 6912860231)) (lf 1148555359906676926) (lf 113258758176846))) (node (node (node (lf 581639) (lf 86869740781598) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 1022405085873045518) (lf 97318390243469) (lf 97318390243469)) (lf 6376071191) (lf 3440973)) (node (node (lf 3288604689) (lf 6711509044) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161703) (lf 1022420480244023328) (lf 65425170161703) (lf 65425170161703)) (lf 909387) (lf 3506557)) (node (node (lf 10403094669) (lf 102260621803578) (lf 10403094669) (lf 10403094669)) (node (lf 12819325111) (lf 1022425980218163268) (lf 12819325111) (lf 12819325111)) (lf 679987) (lf 1080963973643681797)) (node (node (lf 2885984291) (lf 139653412601932) (lf 2885984291) (lf 2885984291)) (node (lf 7047159881) (lf 6936804522011184791584) (lf 7047159881) (lf 7047159881)) (lf 3326217) (lf 126452897726554))) (node (node (node (lf 1187973) (lf 819749696892747820) (lf 1187973) (lf 1187973)) (node (lf 855780697633505422) (lf 1022408384810631188) (lf 855780697633505422) (lf 855780697633505422)) (lf 6376087583) (lf 3424599)) (node (node (lf 1812111379) (lf 139653412601908) (lf 1812111379) (lf 1812111379)) (node (lf 12416639145) (lf 1022413883442593828) (lf 12416639145) (lf 12416639145)) (lf 1859755) (lf 927828393717252126)) (node (node (lf 18144022454287) (lf 1080966172667232314) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222010401) (lf 1130525566220091472) (lf 35738222010401) (lf 35738222010401)) (lf 8389566549) (lf 1080966174076698682)) (node (node (lf 94569275629700) (lf 131948912263252) (lf 94569275629700) (lf 94569275629700)) (node (lf 44535388872717) (lf 8191183127821809025072) (lf 44535388872717) (lf 44535388872717)) (lf 3227927) (lf 139653412872294))) (node (node (node (lf 9597722763) (lf 94564711612460) (lf 9597722763) (lf 9597722763)) (node (lf 12953460905) (lf 1022407285433204758) (lf 12953460905) (lf 12953460905)) (lf 811043) (lf 3375461)) (node (node (lf 100615985504407) (lf 100061598548022) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224218816401005428890) (lf 1130517866820010022) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16108069036) (lf 864785695381127212)) (node (node (lf 105014166282391) (lf 105559827775552) (lf 105014166282391) (lf 105014166282391)) (node (lf 869298094524989600) (lf 5682272796012252938260) (lf 869298094524989600) (lf 869298094524989600)) (lf 16510779576) (lf 105562042761280)) (node (node (lf 7046897705) (lf 126452159529060) (lf 7046897705) (lf 7046897705)) (lf 122609439662223) (lf 3260709) (lf 86869740519454))))) (node (node (node (node (node (lf 286731) (lf 7084387480700872769566) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 1144046262183395430) (lf 11879653541) (lf 11879653541)) (lf 8781650092566125265038) (lf 3375405)) (node (node (lf 1155085) (lf 1144046258291081260) (lf 1155085) (lf 1155085)) (node (lf 132503030833297) (lf 1130506870629826582) (lf 132503030833297) (lf 132503030833297)) (lf 59930430971941) (lf 3359079)) (node (node (lf 1253401) (lf 927841587118587958) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 1130507971886301232) (lf 68723839311931) (lf 68723839311931)) (lf 16175194343) (lf 94566926483500)) (node (node (lf 105014031999119) (lf 105559156752448) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 8191201126827155750932) (lf 1613893) (lf 1613893)) (lf 1007707) (lf 9060384844))) (node (node (node (lf 106501) (lf 86868130103326) (lf 106501) (lf 106501)) (node (lf 1400971) (lf 1022424876948422668) (lf 1400971) (lf 1400971)) (lf 6107586579) (lf 3473723)) (node (node (lf 113810124955787) (lf 139650459451444) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538661720085) (lf 1022420479841370138) (lf 33538661720085) (lf 33538661720085)) (lf 62129454243941) (lf 3506547)) (node (node (lf 50031738707987) (lf 139650191556662) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211743) (lf 1130517868296405052) (lf 35738356211743) (lf 35738356211743)) (lf 132506789224625) (lf 17046077445)) (node (node (lf 12953329823) (lf 113258019799116) (lf 12953329823) (lf 12953329823)) (node (lf 1035941177416278150) (lf 8560226081394077073430) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3162371) (lf 139651802243150))) (node (node (node (lf 335879) (lf 1035914782559731742) (lf 335879) (lf 335879)) (node (lf 8707655931444491223180) (lf 1022424877082640398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12618104422856315781142) (lf 3490127)) (node (node (lf 11879456911) (lf 6040485940) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091735) (lf 1130511269347491872) (lf 105015777091735) (lf 105015777091735)) (lf 109412288176133264657432618) (lf 3277185)) (node (node (lf 1319061) (lf 8486430117691059191866) (lf 1319061) (lf 1319061)) (node (lf 12819292319) (lf 1022439174357893188) (lf 12819292319) (lf 12819292319)) (lf 2007219) (lf 139650191630390)) (node (node (lf 12013838499) (lf 113258019848270) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 7231871364596804927524) (lf 15638077641) (lf 15638077641)) (lf 3326221) (lf 17046757466))) (node (node (node (lf 1384593) (lf 837764097012875308) (lf 1384593) (lf 1384593)) (node (lf 1071961176328683662) (lf 1130507970007253012) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 17114587295) (lf 3227993)) (node (node (lf 10403111059) (lf 837769594571014198) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1130507971080994852) (lf 1531963) (lf 1531963)) (lf 1941613) (lf 1035914784774340638)) (node (node (lf 34636831121423) (lf 102262903701562) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362543137) (lf 7674512144379207122956) (lf 4362543137) (lf 4362543137)) (lf 2023543) (lf 139650459451399)) (node (node (lf 127005875298467) (lf 139653412601940) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232238784583) (lf 999902477678215228) (lf 52232238784583) (lf 52232238784583)) (lf 3178785) (lf 17046757500)))) (node (node (node (node (lf 1204357) (lf 1144016570537164830) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 1022395190134030348) (lf 15637815465) (lf 15637815465)) (lf 12396716465226405969936) (lf 3244337)) (node (node (lf 9887797121270329483268) (lf 100061195714612) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 1130512368188047382) (lf 3691421747) (lf 3691421747)) (lf 107598678076771388835266596) (lf 3228009)) (node (node (lf 2214797333) (lf 100063880314934) (lf 2214797333) (lf 2214797333)) (node (lf 35738221977645) (lf 1022431476434206768) (lf 35738221977645) (lf 35738221977645)) (lf 17114718439) (lf 139649519812615)) (node (node (lf 8191075032088930599054) (lf 1080969471202115648) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55531042086981) (lf 7231817313704694988822) (lf 55531042086981) (lf 55531042086981)) (lf 8389566525) (lf 17046274053))) (node (node (node (lf 1155205) (lf 927828390294700062) (lf 1155205) (lf 1155205)) (node (lf 33538124898317) (lf 1022431474018287628) (lf 33538124898317) (lf 33538124898317)) (lf 12544308436063486623812) (lf 3547567)) (node (node (lf 1140973581) (lf 105559156588596) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 1044959918455324698) (lf 1499191) (lf 1499191)) (lf 16175145191) (lf 3187075)) (node (node (lf 12550660251) (lf 864793389747929146) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 1022424880303865918) (lf 106115691405471) (lf 106115691405471)) (lf 1085498367919390896) (lf 864791192939266102)) (node (node (lf 1319065) (lf 131948912214092) (lf 1319065) (lf 1319065)) (node (lf 5436416071) (lf 8191201130125690634266) (lf 5436416071) (lf 5436416071)) (lf 3514795) (lf 131950321729620))) (node (node (node (lf 335897) (lf 1144046257351557150) (lf 335897) (lf 335897)) (node (lf 12819243179) (lf 124804099932174) (lf 12819243179) (lf 12819243179)) (lf 12765696389844703002698) (lf 3260753)) (node (node (lf 14026940557) (lf 17046339636) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 1130517866417356832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1941707) (lf 774706006252159006)) (node (node (lf 12684796045) (lf 102260621869114) (lf 12684796045) (lf 12684796045)) (node (lf 1581121) (lf 124807858028614) (lf 1581121) (lf 1581121)) (lf 2056419) (lf 102263641702458)) (node (node (lf 55528894308389) (lf 139651801972814) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107537483) (lf 7231970443788607258660) (lf 6107537483) (lf 6107537483)) (lf 3260687) (lf 9060712548))) (node (node (node (lf 1646761) (lf 1144019870011621420) (lf 1646761) (lf 1646761)) (node (lf 11215908654132547092496) (lf 1022431474555158548) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 14966988961) (lf 3391835)) (node (node (lf 46732801155093) (lf 864791190053584950) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665754) (lf 124805576327204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8389501029) (lf 139648581017630)) (node (node (lf 52231030431771) (lf 1144040761672384570) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115691389105) (lf 7674521152677973508110) (lf 106115691389105) (lf 106115691389105)) (lf 2089207) (lf 105562176651328)) (node (node (lf 2751782949) (lf 8322318426) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465414) (lf 8560226106682844512324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3293473) (lf 774706004037566494)))) (node (node (node (node (lf 1204359) (lf 864777995914051614) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 1022405085738827788) (lf 3959791659) (lf 3959791659)) (lf 132505178595473) (lf 3473717)) (node (node (lf 43432789811215) (lf 139650190983220) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550856883) (lf 1022439171270885398) (lf 12550856883) (lf 12550856883)) (lf 65427989127207) (lf 3457387)) (node (node (lf 10268893333) (lf 1080963973643976758) (lf 10268893333) (lf 10268893333)) (node (lf 106115557187757) (lf 1130525564072607792) (lf 106115557187757) (lf 106115557187757)) (lf 2089199) (lf 105562042269748)) (node (node (lf 1318945) (lf 139650862448704) (lf 1318945) (lf 1318945)) (node (lf 13222035588) (lf 6789140491931134230550) (lf 13222035588) (lf 13222035588)) (lf 1148555360443678942) (lf 113258623828046))) (node (node (node (lf 122887) (lf 1144027565653606430) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 1044959917515800588) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5973368855) (lf 3342661)) (node (node (lf 2214731789) (lf 139650862153780) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 1130494776672829472) (lf 34638307680295) (lf 34638307680295)) (lf 893027) (lf 3416479)) (node (node (lf 10805797005) (lf 1144019870951145530) (lf 10805797005) (lf 10805797005)) (node (lf 12953575583) (lf 138001460691006) (lf 12953575583) (lf 12953575583)) (lf 958547) (lf 100064618561590)) (node (node (lf 12953329809) (lf 17046388812) (lf 12953329809) (lf 12953329809)) (node (lf 7047028805) (lf 6936768493214165762080) (lf 7047028805) (lf 7047028805)) (lf 3227913) (lf 17046339591))) (node (node (node (lf 1253511) (lf 94566321913900) (lf 1253511) (lf 1253511)) (node (lf 16040583345) (lf 1022405086275698708) (lf 16040583345) (lf 16040583345)) (lf 104576584825607806998102042) (lf 3473749)) (node (node (lf 7674638256168252850316) (lf 131948912345140) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35737953558581) (lf 1130525562998865952) (lf 35737953558581) (lf 35737953558581)) (lf 1958091) (lf 864777998799732766)) (node (node (lf 846764701211852940) (lf 139650459664442) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4362592313) (lf 1044959921408114758) (lf 4362592313) (lf 4362592313)) (lf 9224480056518695862450) (lf 102263507599418)) (node (node (lf 774711505958748292) (lf 139651802169422) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893198019) (lf 8560172045895129923620) (lf 13893198019) (lf 13893198019)) (lf 3277077) (lf 126452763689062))) (node (node (node (lf 1812045835) (lf 94564040474668) (lf 1812045835) (lf 1812045835)) (node (lf 91882494649641645356941328) (lf 1022401787874983958) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 827491) (lf 3539291)) (node (node (lf 1237015) (lf 1144019870682710070) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1022424878693253158) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8389500973) (lf 819749699107340332)) (node (node (lf 86441664369572064459407374) (lf 927847081589702720) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 869299194305118368) (lf 7674638246268285353998) (lf 869299194305118368) (lf 869299194305118368)) (lf 17114783927) (lf 105562176782400)) (node (node (lf 7046766629) (lf 131949717749850) (lf 7046766629) (lf 7046766629)) (lf 114912858300559) (lf 3178789) (lf 864777994169122846)))) (node (node (node (node (lf 1597587) (lf 1144019869072097310) (lf 1597587) (lf 1597587)) (node (lf 1417387) (lf 1022413881831981068) (lf 1417387) (lf 1417387)) (lf 696403) (lf 3522871)) (node (node (lf 9961593097067841052678) (lf 102260621656116) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12550824083) (lf 1130491477735243802) (lf 12550824083) (lf 12550824083)) (lf 9076870068535266394310) (lf 3359091)) (node (node (lf 12416458905) (lf 8855473083357955145782) (lf 12416458905) (lf 12416458905)) (node (lf 105565801365676) (lf 1022424880169648188) (lf 105565801365676) (lf 105565801365676)) (lf 7584161873) (lf 8926216244)) (node (node (lf 1297071879269629976) (lf 1144046259633258560) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 98531217785703672605851654) (lf 6936804516513626652694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9408965512754617893054) (lf 1035941173053407310))) (node (node (node (lf 1171591) (lf 139648580616222) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 1130491476929937422) (lf 103915728511117) (lf 103915728511117)) (lf 5973270551) (lf 3457357)) (node (node (lf 5436088337) (lf 131948912148532) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855638) (lf 1130506871300915232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 909355) (lf 3539325)) (node (node (lf 1269909) (lf 102261292892218) (lf 1269909) (lf 1269909)) (node (lf 105015911309471) (lf 1022431477776384068) (lf 105015911309471) (lf 105015911309471)) (lf 111830139851395718072385586) (lf 1080963973643681799)) (node (node (lf 2886000675) (lf 131949717749836) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 8191183119025716002848) (lf 13490512069) (lf 13490512069)) (lf 3178765) (lf 131950321729626))) (node (node (node (lf 1253509) (lf 7084387488397454164012) (lf 1253509) (lf 1253509)) (node (lf 1071961176731369638) (lf 1022413882368851988) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 52232909873183) (lf 3473751)) (node (node (lf 5570207763) (lf 139654083772468) (lf 5570207763) (lf 5570207763)) (node (lf 12416639129) (lf 1130500274499485732) (lf 12416639129) (lf 12416639129)) (lf 2056395) (lf 86870344761374)) (node (node (lf 34636831121435) (lf 102262903619642) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362575929) (lf 124809468690520) (lf 4362575929) (lf 4362575929)) (lf 8389566517) (lf 102263507877946)) (node (node (lf 1368103) (lf 8322236500) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 7231979464182001549372) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3277079) (lf 139654083944560))) (node (node (node (lf 10403029131) (lf 139649520189484) (lf 10403029131) (lf 10403029131)) (node (lf 12953460881) (lf 1022408384944848918) (lf 12953460881) (lf 12953460881)) (lf 1892579) (lf 3424613)) (node (node (lf 100615985488019) (lf 100062269636662) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227823600260169882) (lf 124805710544934) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1957999) (lf 864785695515344940)) (node (node (lf 105014166282383) (lf 105561438388288) (lf 105014166282383) (lf 105014166282383)) (node (lf 97322144410151951708749891) (lf 7674566191972782178324) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 16510681272) (lf 105562176979008)) (node (node (lf 11342766245) (lf 139653412601956) (lf 11342766245) (lf 11342766245)) (lf 8781650092566125297862) (lf 3162407) (lf 139648580354078))))) (node (node (node (node (node (lf 548883) (lf 837756398149779486) (lf 548883) (lf 548883)) (node (lf 12416524453) (lf 139653412782182) (lf 12416524453) (lf 12416524453)) (lf 1712209) (lf 3440941)) (node (node (lf 9887652990688889487364) (lf 139649520468012) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132504104607889) (lf 1022424877619511318) (lf 132504104607889) (lf 132504104607889)) (lf 57731139018789) (lf 3408231)) (node (node (lf 1677910037) (lf 1144027567264219190) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504365) (lf 1022424879364341808) (lf 33539064504365) (lf 33539064504365)) (lf 17114734831) (lf 94567060701228)) (node (node (lf 122606218043535) (lf 1080969471202066496) (lf 122606218043535) (lf 122606218043535)) (node (lf 55530505150531) (lf 8191210134026410508308) (lf 55530505150531) (lf 55530505150531)) (lf 1007675) (lf 9060433996))) (node (node (node (lf 172037) (lf 1080950779504328734) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 1130511268005314572) (lf 12550758563) (lf 12550758563)) (lf 48933972369429) (lf 3506491)) (node (node (lf 13892837519) (lf 105558217064500) (lf 13892837519) (lf 13892837519)) (node (lf 93091568025198314593337380) (lf 1022421579353014298) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 57731273498697) (lf 3539315)) (node (node (lf 50031738707979) (lf 864793388137316410) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576148511) (lf 124807186939964) (lf 34638576148511) (lf 34638576148511)) (lf 1085498367919587536) (lf 17046741044)) (node (node (lf 1319071) (lf 139651801792588) (lf 1319071) (lf 1319071)) (node (lf 1035941177349128326) (lf 6936696432321592819738) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3227907) (lf 139651802259534))) (node (node (node (lf 335877) (lf 86869740912670) (lf 335877) (lf 335877)) (node (lf 8707709976289488486540) (lf 1022425976594284558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12618104422855913029654) (lf 3178833)) (node (node (lf 14026940559) (lf 6711574580) (lf 14026940559) (lf 14026940559)) (node (lf 101717107859607) (lf 1022425977802244128) (lf 101717107859607) (lf 101717107859607)) (lf 1958125) (lf 3309953)) (node (node (lf 12684894349) (lf 8855364999165921312826) (lf 12684894349) (lf 12684894349)) (node (lf 17114325175) (lf 1044959921273897028) (lf 17114325175) (lf 17114325175)) (lf 2056439) (lf 139650191646774)) (node (node (lf 1351717) (lf 139651801841742) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747652) (lf 7231916400593078714404) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 3162383) (lf 126452763508836))) (node (node (node (lf 1646737) (lf 1144016571476688940) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 1022424877485293588) (lf 1450033) (lf 1450033)) (lf 139652943691934) (lf 3277145)) (node (node (lf 7748434236364146507923) (lf 1144016572147777590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 1022424878559035428) (lf 34638710399003) (lf 34638710399003)) (lf 7584194661) (lf 1080950781048127518)) (node (node (lf 17044242358287) (lf 139650459795514) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362477601) (lf 6936714439023520940044) (lf 4362477601) (lf 4362477601)) (lf 974951) (lf 139650460082234)) (node (node (lf 15503646887) (lf 131949717749844) (lf 15503646887) (lf 15503646887)) (node (lf 44535523106831) (lf 8191237178713918963774) (lf 44535523106831) (lf 44535523106831)) (lf 3211553) (lf 774706000816341022)))) (node (node (node (node (lf 1335429) (lf 864777994974527518) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 1022398488668962828) (lf 15637881001) (lf 15637881001)) (lf 14027448521) (lf 3309873)) (node (node (lf 11610988683) (lf 100061598367796) (lf 11610988683) (lf 11610988683)) (node (lf 3959857203) (lf 1022431474689376278) (lf 3959857203) (lf 3959857203)) (lf 1892455) (lf 3342697)) (node (node (lf 3825410069) (lf 139650191228982) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311925) (lf 124806381633584) (lf 68723839311925) (lf 68723839311925)) (lf 16040911055) (lf 139649520558124)) (node (node (lf 8191210140627843104918) (lf 105561438502976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926090784102505085681668) (lf 7674539171474529533974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8389500989) (lf 17046741068))) (node (node (node (lf 1220741) (lf 927828390697353246) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 1130517865075179532) (lf 26941055082509) (lf 26941055082509)) (lf 12544308434414017740820) (lf 3359043)) (node (node (lf 2214731791) (lf 105559827677236) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930791) (lf 1022407286104293408) (lf 34638441930791) (lf 34638441930791)) (lf 16175145161) (lf 3219847)) (node (node (lf 12550627475) (lf 8486367067296275890234) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117051) (lf 1022431477373730878) (lf 140200686117051) (lf 140200686117051)) (lf 1085498367650955440) (lf 864791193073483830)) (node (node (lf 1319057) (lf 8322187340) (lf 1319057) (lf 1319057)) (node (lf 5973286983) (lf 6936714450018637217824) (lf 5973286983) (lf 5973286983)) (lf 3383707) (lf 8926494804))) (node (node (node (lf 79791760605869320014184452) (lf 139648580943902) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819243175) (lf 137998239465486) (lf 12819243175) (lf 12819243175)) (lf 12765696389844703002650) (lf 3342673)) (node (node (lf 11879587985) (lf 131948912263220) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 124805307891744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1941675) (lf 86870344499230)) (node (node (lf 1220749) (lf 1035930175722389562) (lf 1220749) (lf 1220749)) (node (lf 35738356260897) (lf 138001997561926) (lf 35738356260897) (lf 35738356260897)) (lf 1859795) (lf 927843786745823290)) (node (node (lf 55528894341157) (lf 1144040763014561870) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107553867) (lf 7674692301558441803812) (lf 6107553867) (lf 6107553867)) (lf 3326223) (lf 17046741092))) (node (node (node (lf 7379454317793767374980) (lf 139649520074796) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124835161333661736) (lf 1130517865612050452) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1712289) (lf 3440987)) (node (node (lf 10182836929063844724740) (lf 864791190724673590) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 1044959919126413348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7315693645) (lf 139648581034014)) (node (node (lf 34636696838159) (lf 1080966173472718906) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115557171377) (lf 6493974567954688507918) (lf 106115557171377) (lf 106115557171377)) (lf 2023655) (lf 105562042482752)) (node (node (lf 3288670247) (lf 17046470746) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644900102929465358) (lf 1044942872669519940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3359011) (lf 774706005648179230)))) (node (node (node (node (lf 1335431) (lf 864777996585140254) (lf 1335431) (lf 1335431)) (node (lf 3020251147) (lf 1130491476795719692) (lf 3020251147) (lf 3020251147)) (lf 16174948553) (lf 3522869)) (node (node (lf 9961376916589078724614) (lf 864793387331960884) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12282388643) (lf 1130525562327777302) (lf 12282388643) (lf 12282388643)) (lf 57731273252903) (lf 3506539)) (node (node (lf 10805780631) (lf 100063880364086) (lf 10805780631) (lf 10805780631)) (node (lf 12953559227) (lf 1022424879901212728) (lf 12953559227) (lf 12953559227)) (lf 1958095) (lf 105562176487476)) (node (node (lf 35736342749201) (lf 1035933475733815360) (lf 35736342749201) (lf 35736342749201)) (node (lf 13423386756) (lf 6936714444521079078934) (lf 13423386756) (lf 13423386756)) (lf 1148555360443678910) (lf 113258758045774))) (node (node (node (lf 188423) (lf 86867459080222) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 1022399588314824718) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 6376071239) (lf 3162439)) (node (node (lf 3288473613) (lf 113254932774964) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 1022413883174158368) (lf 30239992635415) (lf 30239992635415)) (lf 893003) (lf 3441021)) (node (node (lf 12684894363) (lf 927843783054819386) (lf 12684894363) (lf 12684894363)) (node (lf 17114341567) (lf 1130525565012131902) (lf 17114341567) (lf 17114341567)) (lf 958515) (lf 100064484425782)) (node (node (lf 1335331) (lf 17046470732) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 7674638256163890004000) (lf 5973352521) (lf 5973352521)) (lf 3260681) (lf 17046757460))) (node (node (node (lf 1384583) (lf 139649519878188) (lf 1384583) (lf 1384583)) (node (lf 12819193999) (lf 1130491477332590612) (lf 12819193999) (lf 12819193999)) (lf 1826911) (lf 3490133)) (node (node (lf 1204243) (lf 17046470708) (lf 1204243) (lf 1204243)) (node (lf 106115288719513) (lf 1044959918857977888) (lf 106115288719513) (lf 106115288719513)) (lf 1958059) (lf 864777998933950494)) (node (node (lf 1302559) (lf 102261293006906) (lf 1302559) (lf 1302559)) (node (lf 4362592305) (lf 124808529117264) (lf 4362592305) (lf 4362592305)) (lf 2007157) (lf 102263641817146)) (node (node (lf 774711505958748292) (lf 6711623764) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893197963) (lf 1044925280483475492) (lf 13893197963) (lf 13893197963)) (lf 3162391) (lf 126452897906790))) (node (node (node (lf 2885787659) (lf 94566322176044) (lf 2885787659) (lf 2885787659)) (node (lf 12953460909) (lf 1022405086409916438) (lf 12953460909) (lf 12953460909)) (lf 843875) (lf 3318163)) (node (node (lf 3691241495) (lf 927841584031563830) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029082) (lf 1022425978204897318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315497005) (lf 837764097616855084)) (node (node (lf 88521357615247) (lf 105558754033728) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194305052832) (lf 8191201123528620867598) (lf 869299194305052832) (lf 869299194305052832)) (lf 16577781943) (lf 1035933476472012864)) (node (node (lf 3825606697) (lf 139654083772506) (lf 3825606697) (lf 3825606697)) (lf 114912858267791) (lf 3195173) (lf 86866519293982)))) (node (node (node (node (lf 1597603) (lf 927828389892030494) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 1130500272888872972) (lf 12550774955) (lf 12550774955)) (lf 6107603027) (lf 3359035)) (node (node (lf 10671497359) (lf 102261292744756) (lf 10671497359) (lf 10671497359)) (node (lf 33538661834789) (lf 1022408385213284378) (lf 33538661834789) (lf 33538661834789)) (lf 9076870068535266394278) (lf 3391859)) (node (node (lf 828750302635278484) (lf 1144040761403949110) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564735) (lf 1022425979681292348) (lf 1564735) (lf 1564735)) (lf 7584161841) (lf 131950455947316)) (node (node (lf 1297071879269629968) (lf 139650862645312) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 127007486173379) (lf 7010609507207108591638) (lf 127007486173379) (lf 127007486173379)) (lf 8389533761) (lf 1080977169192976462))) (node (node (node (lf 1237127) (lf 1080950779504443422) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 1022413881966198798) (lf 103915460010125) (lf 103915460010125)) (lf 7986733127) (lf 3490125)) (node (node (lf 5436219409) (lf 17046274100) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 1022421579755667488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 811083) (lf 3383707)) (node (node (lf 12684845197) (lf 1080966172667117626) (lf 12684845197) (lf 12684845197)) (node (lf 140200551866551) (lf 1130517868833275972) (lf 140200551866551) (lf 140200551866551)) (lf 2023669) (lf 1080963975187660854)) (node (node (lf 3422871587) (lf 139654083772492) (lf 3422871587) (lf 3422871587)) (node (lf 14027399367) (lf 7010609512704666730528) (lf 14027399367) (lf 14027399367)) (lf 3195149) (lf 131950455947354))) (node (node (node (lf 1384581) (lf 837764094731173932) (lf 1384581) (lf 1384581)) (node (lf 1071953479747289230) (lf 1130500273425743892) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 6375989279) (lf 3490135)) (node (node (lf 1812127763) (lf 17046667316) (lf 1812127763) (lf 1812127763)) (node (lf 12953526441) (lf 1022420480512458788) (lf 12953526441) (lf 12953526441)) (lf 2056363) (lf 86870478979102)) (node (node (lf 52229017165851) (lf 139650459713594) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362575921) (lf 138003608223832) (lf 4362575921) (lf 4362575921)) (lf 7852564565) (lf 102263642095674)) (node (node (lf 56628540153895) (lf 17046388820) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124497688531386380) (lf 855787289199493180) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3162395) (lf 139654083960944))) (node (node (node (lf 10403045515) (lf 139649520271404) (lf 10403045515) (lf 10403045515)) (node (lf 16174817457) (lf 1022413882503069718) (lf 16174817457) (lf 16174817457)) (lf 1859779) (lf 3457381)) (node (node (lf 6715326495144419672198) (lf 100063880249398) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 1022439172344627238) (lf 1548349) (lf 1548349)) (lf 7584211047) (lf 94566926155820)) (node (node (lf 105014032031887) (lf 139650862252096) (lf 105014032031887) (lf 105014032031887)) (node (lf 13356277955) (lf 7231862348601457147924) (lf 13356277955) (lf 13356277955)) (lf 16376463544) (lf 139650862719040)) (node (node (lf 11879653543) (lf 139654083772516) (lf 11879653543) (lf 11879653543)) (lf 8191291231262545068174) (lf 3211559) (lf 8855256897381701435422))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855274911780210950174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 139654083870832) (lf 15637749925) (lf 15637749925)) (lf 62127843434573) (lf 3457325)) (node (node (lf 9887797105876965343236) (lf 864791188308672564) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8855301943827363070096) (lf 1130511268676403222) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 107598678076773038304280644) (lf 3457383)) (node (node (lf 2214797335) (lf 100061598613558) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 1130511270421233712) (lf 68723570860085) (lf 68723570860085)) (lf 16175194319) (lf 139649519812613)) (node (node (lf 122608365592719) (lf 105561438453824) (lf 122608365592719) (lf 122608365592719)) (node (lf 55531042021443) (lf 6789095455934860443670) (lf 55531042021443) (lf 55531042021443)) (lf 2089211) (lf 8926494796))) (node (node (node (lf 303109) (lf 86869740716062) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 1022425976460066828) (lf 1417261) (lf 1417261)) (lf 48933972254741) (lf 3522875)) (node (node (lf 7600770206283894702214) (lf 927847081589604404) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337364) (lf 1022424877887946778) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 57731273498665) (lf 3252619)) (node (node (lf 10404224882845061103626) (lf 864793388674187322) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691405495) (lf 138001326473276) (lf 106115691405495) (lf 106115691405495)) (lf 1085498367919587504) (lf 17046077447)) (node (node (lf 10805829777) (lf 6040485964) (lf 10805829777) (lf 10805829777)) (node (lf 1646665) (lf 6936804518712649908250) (lf 1646665) (lf 1646665)) (lf 3260675) (lf 8926216276))) (node (node (node (lf 204817) (lf 139648580747294) (lf 204817) (lf 204817)) (node (lf 8707709974640019669132) (lf 1022431474152505358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5973385241) (lf 3211601)) (node (node (lf 10805715085) (lf 131948912214068) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 1130512368859136032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1941731) (lf 8926494727)) (node (node (lf 1319053) (lf 927843786141843514) (lf 1319053) (lf 1319053)) (node (lf 17114325151) (lf 1022431477910601798) (lf 17114325151) (lf 17114325151)) (lf 2023651) (lf 864793391962521658)) (node (node (lf 55528894275619) (lf 113258019897422) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 8560081973902582349860) (lf 1663051) (lf 1663051)) (lf 3211535) (lf 126452897726564))) (node (node (node (lf 1384601) (lf 864785691555921964) (lf 1384601) (lf 1384601)) (node (lf 62125695672361) (lf 1130511268542185492) (lf 62125695672361) (lf 62125695672361)) (lf 1827025) (lf 3342681)) (node (node (lf 1220629) (lf 864791189114060854) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 1130511269615927332) (lf 33539064487979) (lf 33539064487979)) (lf 8389533805) (lf 86870345089054)) (node (node (lf 34636696870935) (lf 8855473085556978401338) (lf 34636696870935) (lf 34636696870935)) (node (lf 106115691421881) (lf 7231862344203410636812) (lf 106115691421881) (lf 106115691421881)) (lf 7986798647) (lf 927847085414924352)) (node (node (lf 8486322021408760414342) (lf 139654083772500) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61029271347279) (lf 999903577189843006) (lf 61029271347279) (lf 61029271347279)) (lf 3244321) (lf 6862963501421172195358)))) (node (node (node (node (lf 1597573) (lf 7600923336363444011038) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1022399588180606988) (lf 1400875) (lf 1400875)) (lf 16174948559) (lf 3375413)) (node (node (lf 11611021453) (lf 1080963973643681844) (lf 11611021453) (lf 11611021453)) (node (lf 3557187619) (lf 1130517865746268182) (lf 3557187619) (lf 3557187619)) (lf 65428391796839) (lf 3359083)) (node (node (lf 5972893717) (lf 100062269751350) (lf 5972893717) (lf 5972893717)) (node (lf 68723839311917) (lf 138000521166896) (lf 68723839311917) (lf 68723839311917)) (lf 1958119) (lf 102263507337268)) (node (node (lf 8191210140627843104910) (lf 139650862366784) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 109964384813188) (lf 6936696430122569564182) (lf 109964384813188) (lf 109964384813188)) (lf 14020088513050675347516) (lf 17046274055))) (node (node (node (lf 1351813) (lf 8855364983772758523934) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 124803965714444) (lf 33538393350157) (lf 33538393350157)) (lf 6376071251) (lf 3457347)) (node (node (lf 3288473615) (lf 1035933474257109044) (lf 3288473615) (lf 3288473615)) (node (lf 65425170178103) (lf 1130493677161185312) (lf 65425170178103) (lf 65425170178103)) (lf 16175145129) (lf 3375485)) (node (node (lf 12550627467) (lf 8855301948771138011194) (lf 12550627467) (lf 12550627467)) (node (lf 12953575607) (lf 1130517868430622782) (lf 12953575607) (lf 12953575607)) (lf 1085497268139327664) (lf 100064618446902)) (node (node (lf 1581217) (lf 17046339660) (lf 1581217) (lf 1581217)) (node (lf 5436416069) (lf 7231862355198526914592) (lf 5436416069) (lf 5436416069)) (lf 3178761) (lf 17046339589))) (node (node (node (lf 1106053) (lf 837764092583641132) (lf 1106053) (lf 1106053)) (node (lf 11879637135) (lf 1022399588717477908) (lf 11879637135) (lf 11879637135)) (lf 12765696389844702937114) (lf 3375445)) (node (node (lf 14027071633) (lf 8322236468) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 137999447425056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1958115) (lf 819742002525945886)) (node (node (lf 1548437) (lf 1080966172667183162) (lf 1548437) (lf 1548437)) (node (lf 4362592317) (lf 1022439174492110918) (lf 4362592317) (lf 4362592317)) (lf 1859763) (lf 927843786880041018)) (node (node (lf 88253503491431971867082756) (lf 1080977168588996686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521091) (lf 7231979450987862016036) (lf 6107521091) (lf 6107521091)) (lf 3178773) (lf 17046757476))) (node (node (node (lf 1138699) (lf 927836087949836332) (lf 1138699) (lf 1138699)) (node (lf 11216124826914660876304) (lf 124804502585364) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14899871904) (lf 3473755)) (node (node (lf 10182981044251920580612) (lf 8855301946572114755638) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178115550791936065562) (lf 1130500274633703462) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7315693613) (lf 94566925893676)) (node (node (lf 52231030431767) (lf 1144046259230605370) (lf 52231030431767) (lf 52231030431767)) (node (lf 106115288670369) (lf 7674566188674247294990) (lf 106115288670369) (lf 106115288670369)) (lf 2023607) (lf 105562176700480)) (node (node (lf 7046766631) (lf 126452159529050) (lf 7046766631) (lf 7046766631)) (lf 100949364644899552838074382) (lf 3424547) (lf 1144008873955655710)))) (node (node (node (node (lf 1597575) (lf 8855301933377975222302) (lf 1597575) (lf 1597575)) (node (lf 3959775267) (lf 1022407284762116108) (lf 3959775267) (lf 3959775267)) (lf 16174948497) (lf 3408183)) (node (node (lf 81605370651179753903570950) (lf 102259682132020) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12282388627) (lf 1044959918186889238) (lf 12282388627) (lf 12282388627)) (lf 108203214782563847118798918) (lf 3285391)) (node (node (lf 12416393367) (lf 139650191278134) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 1022421581634715708) (lf 12685107373) (lf 12685107373)) (lf 1974385) (lf 113258623778868)) (node (node (lf 10625612834976808763408) (lf 1144040762075037760) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1630279) (lf 7674638250666331865110) (lf 1630279) (lf 1630279)) (lf 1148555360443547838) (lf 113258758094926))) (node (node (node (lf 319495) (lf 1080950779504394270) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 1022401787338113038) (lf 103915728511141) (lf 103915728511141)) (lf 7986733145) (lf 3375437)) (node (node (lf 5435957261) (lf 5637767220) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1130500274231050272) (lf 34638307581975) (lf 34638307581975)) (lf 892971) (lf 3473789)) (node (node (lf 1319067) (lf 102260219150394) (lf 1319067) (lf 1319067)) (node (lf 140200686117023) (lf 1044959920871243838) (lf 140200686117023) (lf 140200686117023)) (lf 811059) (lf 1035927978913873974)) (node (node (lf 2617548835) (lf 1080990361923141708) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 8191147090228696973344) (lf 7047094345) (lf 7047094345)) (lf 3293449) (lf 8926298202))) (node (node (node (lf 1646727) (lf 819749696221659180) (lf 1646727) (lf 1646727)) (node (lf 12819161231) (lf 1022407285298987028) (lf 12819161231) (lf 12819161231)) (lf 6376087631) (lf 3408215)) (node (node (lf 1543675923) (lf 126452159529012) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 1022408385884373028) (lf 12953526455) (lf 12953526455)) (lf 1859787) (lf 86870478913566)) (node (node (lf 18144022454295) (lf 1035930175722438714) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362592289) (lf 138002668650576) (lf 4362592289) (lf 4362592289)) (lf 8389566565) (lf 102263641899066)) (node (node (lf 92370051022980) (lf 126450683035732) (lf 92370051022980) (lf 92370051022980)) (node (lf 113263322349706) (lf 6936804530807277813808) (lf 113263322349706) (lf 113263322349706)) (lf 3211543) (lf 139653412855910))) (node (node (node (lf 1812062219) (lf 139649520140332) (lf 1812062219) (lf 1812062219)) (node (lf 16174686381) (lf 1130491477466808342) (lf 16174686381) (lf 16174686381)) (lf 811075) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 100061195894838) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150619963546) (lf 1022431475763118118) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16175177901) (lf 837764097751072812)) (node (node (lf 105014166282395) (lf 105559156686912) (lf 105014166282395) (lf 105014166282395)) (node (lf 869299194036617376) (lf 7674701296663068655630) (lf 869299194036617376) (lf 869299194036617376)) (lf 16510779624) (lf 1080969472611582016)) (node (node (lf 7046832169) (lf 17046667354) (lf 7046832169) (lf 7046832169)) (lf 122609573945487) (lf 3227941) (lf 1080950779504132126)))) (node (node (node (node (lf 7158066364012550996100) (lf 86867056361502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1022420478901846028) (lf 1400995) (lf 1400995)) (lf 745555) (lf 3391803)) (node (node (lf 13892722831) (lf 1080966172666970164) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834773) (lf 1022413882771505178) (lf 33538661834773) (lf 33538661834773)) (lf 9076870067985174806694) (lf 3424627)) (node (node (lf 1269787) (lf 1080963974449463350) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 1130512370738184252) (lf 35738356244535) (lf 35738356244535)) (lf 7583965233) (lf 8926494772)) (node (node (lf 10625612834976808763408) (lf 113255335444556) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8486430125394151096454) (lf 8191201127926667378710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 25770819696) (lf 1080977169327194190))) (node (node (node (lf 1368199) (lf 86869740830750) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 1022420479036063758) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6375923735) (lf 3408207)) (node (node (lf 9731956877) (lf 113258019799092) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 1130507970812559392) (lf 101717107957927) (lf 101717107957927)) (lf 811051) (lf 3178881)) (node (node (lf 1269901) (lf 102262903504954) (lf 1269901) (lf 1269901)) (node (lf 12819325087) (lf 124807723810884) (lf 12819325087) (lf 12819325087)) (lf 2056437) (lf 100064484622390)) (node (node (lf 87650737709102135901454371) (lf 17046667340) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638012103) (lf 7674701306558673305632) (lf 15638012103) (lf 15638012103)) (lf 3244301) (lf 8926494810))) (node (node (node (lf 1646725) (lf 837764095402262572) (lf 1646725) (lf 1646725)) (node (lf 1071961176731369614) (lf 1022420479438716948) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 17114587343) (lf 3539287)) (node (node (lf 10134659219) (lf 837769592289312822) (lf 10134659219) (lf 10134659219)) (node (lf 12953526425) (lf 1130506871569350692) (lf 12953526425) (lf 12953526425)) (lf 1663147) (lf 86870479028254)) (node (node (lf 18144022421519) (lf 1035930175722520634) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575905) (lf 5903624713299868942348) (lf 4362575905) (lf 4362575905)) (lf 7852564533) (lf 139650459451397)) (node (node (lf 10846928731713944436742) (lf 8322318420) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12249124496039062568972) (lf 8191210156016643063868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3277083) (lf 17046741116))) (node (node (node (lf 13624270987) (lf 1035922480617537580) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 1130500273559961622) (lf 16174686353) (lf 16174686353)) (lf 1859747) (lf 3506533)) (node (node (lf 711652314142883974) (lf 139650191163446) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738222026805) (lf 1022420481317765168) (lf 35738222026805) (lf 35738222026805)) (lf 7584211023) (lf 94566926204972)) (node (node (lf 122606218076303) (lf 927847084676726848) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161600707) (lf 8560027921910960783380) (lf 14161600707) (lf 14161600707)) (lf 2056315) (lf 139650862735424)) (node (node (lf 12416524455) (lf 17046667364) (lf 12416524455) (lf 12416524455)) (lf 8781587041621250719886) (lf 3227943) (lf 819742001921966110))))))
set_option maxRecDepth 524288 in
private def p19253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b0a025c5450a7e15e429184af0a2e0e540258aef00da3084081811714ba161c2d0898912fa1b141c58675160e17ac05c81a094bb0d945878a7f160e297406b8b01805219862138adb01de19842e8c6ad0ba12bbe26e84d112fd012e26e84d105be012a571c85515bf0c1c4324adb87621122559c04d010a28762fb85b0932b179c0d0497f807600fc12e41c18a8a14fc0e0857890ff308c2de471192460c7c4ce41c189a21c4412b84dd03820b7c43f804b80960b7243fc4d1036918662b389228c131aa430c41c198e21344388852b095612bc022825703822acc56d80530236045c16d840f132a28740f3801d03b218241cf897f08ce21fa4bfc589063624c4434897f11620e641828b1e9567134438881b4838331c426887110a5612ac257825709ba070456d80cb1566090a56dc4dd09a201b4025cc1d00952ade2af869f8d521a7c29d4ab383ae005463341c189ba014c08b82db143a079c0e08c8104812abe2f186ab0b892a860cc866314c71a9c2f34a1d8b0e1374268858904ba096c1a48187014a0e8c4ca8b5d152a10ec5a8487f90fe2b4a4cac58713ee115c4e9487f86ca2c4a388cc71095e1c4402246098b120c6c43f899512d2235c17f8608913b115423747118b0e16244b8827d04ee267444283010636076446e8609839a2b7a2fbc6ad0b7909ce066806c84df0c2418386ee84db0c0c388404584ae13446348045041212bc29342578a8a14fc2568576809700ec12e4045808a13440258c7b0a55012e022804a847b0c34181889c808b01142c3857f09a2162411e852b18ca31a416d827718fa259446a887d12320c1c146855b042613cc18f82e918a2163a11ecc650b12161c4b285450a7e15dc2bc852302360b7c46a8993060e2c041b28aba808b151429f80450af106d620b852a808b161c2688c71041a12b40228c790a56012e2c38c72808b011426e84d10b12145c02d80530206046c16f81170636089c13b8c7f009606d40ed823d14ee2afc5678c6b04ba061c21c8ad2847b02e41b2827303a318340d086750bd506d6638820d09560114029810305be0b6c2c4831b04ee012c08d8c7f044e046402d8517047a31ac0aa81b50b0e2acc1b28992836b079c6148257036a09b4305860d0d4e19d42fb85eb04de07441b2819e83a32954557802503a109be05780b9147509b6136826f06ca02bc51d423d89ba134412d8abf14c6079c61480b9004a06d4571826f0c120742025c58905be0c6c08b811b00a6016c26e84d118fe29fc5878aef1606076c635825d030e10e4589404598e212b410684dd09a21624024804b18ee14ac63d805b00a6046c16f831b044e31fc64181db03d607b456d8b03156e08f46358a1d02aa09740cc817d0bca2a8435685bd0089320e10684ad18f6046c57781f118fa0d945578c29156531f616f8c7c95df13745778c29190305441214c7f98fa0d541ab8ab698fb161c4c94c7b8b0e31e620b8c6c98ef16241b68c7584ee0c6a639c27f18d9192632485b288170ed408884490816198c324c6a70c9131c62a2853f0aed31be35385f698db1f343e7806c98d7161c26e84d10b120d2416c82db05820c6c13b852b0a4e097425680c500d931a62a2853f0af1319e20b806c98cb161c4ff4c6384260c241764c6184ee317e284825e98bb0bb4313845298b704ac5fbc31717ed30ee2c38513187531662c1829102422fec22686278c4e18ac3394c578b0e15c42858594857b15a415e46598d52196231fc4ff080e130c31f83ea8c8719dc3214c558c56189a343c6990d0d0cde231833698a71614148832505d131465ff86ae9863161418f8c30981316141908121189e0bac2608c08989f0c845f74c4d8186029a15ec0f50579312e1cc849698930f040364c47894214922eec6ab0bb931162f485b58b6a013231fc6910d6618fa221c41f0885310e284852a8d271a4c26146b18a0a164a2d4c5a90d6119c62c482210ce1310611084e0987f04ac61f46698d7a19a261fc58905260cec17a4c3d8a0e13821eac3d507a6007a24cc475093130ee1a085948d1f0d142ca45ad8b5a1a3c261467186520bda2d5c5ab0ce130e6359866a986f11f423f801e8c771a6431d4c35862a0bca619c4c30cde1a643494c3185220ba2617c44b07ba19a435e8636985b19a435e86ae9857037c07845b58d2e16d2614c02f03f607040eb4c2785860b82612c10b01b203b40cd85d118471ab42f24045809201140398084984300b408c806c83ab07040ea4c1f8b1208742704c19807e306260ec03f03fe01b260dc513069130660f3801d0741305e02083bf00d9182630485f58d5a17d2006c03f001930560fd803f0382079a006c1e7001a01b231ac6ab0c69304e2c3856b181530462c08533089e0bac3348535181f16b4606c6af0b1d14ce2c0861d0c4a16b42d586af0ce211342278533096a163a605c513066a1652604c53908a1301e10e8247027e0be216ec2dd05be01b2602c3c300d9300e601858f0d5e16b430e869b05d212fc29d4c03896612dc29d82e918031a7c354862097fb0cac5fe46958c7a130c2d5869497ff1af430e4bfd8b12087418982f697f311cc2af84ef17f12fee09082f08c3f1acc30f4bf9839a122a5fbc21d05ed2fd62e286ab0c890cde2c383370b312fce149829903cd2fc62c1841d08952fbe2c1812105d9) (ReplayFast.packedGroup 6 0x1284268873f0ade1a3c3ef453f98261f7a268c4ef08e6157c185828b05a61224253c2a50cfa1a6430943e987121c0c3e481cd0e3d0eae2a485788747084c1808c30871300ac01782770436090a10ac67b0d5218120cfcc010a75003e00780998a82151c2bb4021943a0132007c0310f9200bc022819f0a861eb438f83a30e7e003c04c85090096149c3bc82770e060c2c3c3838b179604d418d822106720bea007c0210712003c0cf871f0f5a15543e484730a12012c293877904ca09dc38184ef0616085411986050d5219ec1f4848a87130eac3e9871f0f5a00c43e4802d005e129c0e58b7f17a6109c5ea400f8712003a252c317048d0e263d687c900420fa4015802f00622ebc0598b6680431c7c01087c8801f00c43e487ad005e003c04c85090096149c3bc878707162ebc1ab802f00622dc41288bce81331c7c010c1cd0e0609dc252400f89a21f241d583890fa61c7c3d686c7009e003c02f85090a4e09dc38181cd004202641f0839f07d200bc0188bc317a612545e844dd8a0a165226dc2d706620dda252c02b005e149c26a824287131f4c3d6804f001e00c402f84a507122fb41da83ad17d62fa4207839e89a3067c29e80450a12149c12685950fbd0fa61c58786804300b40158021005e00c42e485c50d4e1aac2d985bb009a03ac5b08b7d0716021a1d5c3a30e7e067c29e81e504ad0e8e0cf805d00b60aac29e804b05c215ea12bc5030939067e3ef856b0aed025e283840f0a49012e284827d0a4d01162c3804b0fbe025c0258c71094201142c3857f0b12155c27584730ec21e343d883030716163c34e8486812f012c015802f18e2011426e80970a46090c2c3878d0fbe12842c3819f0f61070634c867c812f012c268852b04fa025a0cfc55709d600b4015802f006211cc2bf838b090e28945338ae70cf61aa435a858f04620a8c37740978b0e1df2025cc71008a095c2a284d10a7e0704025852b09b60fa4025853f0a8a095c63884af09a214ac02281c109b6130c0cf83a30756025c13b858910a20c6c55d40978a7e151425784c31596162404b834f18ea2aea1c7c46108dd025e0aa853f0a8a12bc2618517157e31a404b806d022e29dc1288035147602c404d8bf5071d025e05480c901860e3c50a8a3b0c8a01c401986ab0b8a025a1d5c19f074614fc2a2825718e212bc268804b0a5601140e084db0986161c2c483ab0b9a2afc2de85788b9b14fc2a284af09860d3c55d858918e90eae29f854504ae134429584c30b0e16241d580c300da094455f893310360c9447982db0af10eae12b84d10a5614fc2a284c31596145c51d80b1071e191435585c5075601c403b8a15027e2a6a1d5c0330131067e33583a30a7e151412b8c71095e1344025852b008a070426d84ab0af209fc0368117020630842e6851707562d5c5368a8f01ae067c0568a4904a22cbc0b085eb0335067e08b8a8f006a0b6c08186b3165e05840cf85e30d56175407b843b056e2d2460c8af8875701b4081851701760e3c32586970bd206821c7c409076a0eac1d78b4d16820df41c746b3822e040c2c385890b7a09440aa8277033e0c6c42885e31506290435580350b8a026a2e6c5870b12145c1af835704fe09dc036811706362c8c5938a83163202ec1da80350b7a094420481551482193404d86290b991ab635385b300991926204864900991a7633d86a90d690e8e33583a28d23045c036466b808a31c40e0804b09b6134429582570a8a14fc1f4c28505ba15e21d1c25707c231c425580450382012c26d83a307d116f61a4827f05b601b2261c2730af10fa61f0804518e2070402584db09a214ac25584af04ae161c2a2853f098615e413983e907ca0f8c2de8acf14762b4c2328185087629da331c6ab0ba916f62a2853f0af20fa41f183e50756161c2c480bb0b7a0a0c06183990cd60c6c52045bd8a8a14fc2bc83e10b0e145c0368103022e0b6c2de8663149a2d74232818716660d5c0cf85eb8bd619d436285a08cc7151429f857900da045c0818c211542112421d8a51084e0e5454345bd8b0e16240aa846506922a540b08b3487d309cc5ab8acb07d201b408b843b151d0fa608883ad07c2161c05480c9018628b4524802300e20fa45ac846502aa06642f285e70d5a1a9c2de8663010e11241c583951679130e12b8c71095e1344025852b008a070426d85450a7e15e425584a10b0e1624261866b0d2109ce08d82728d232c7c5a6855709d611cc2c3857f0b1e053c35b8a690d3219f4243842713c519ae335830312d519ae4968307115d130e5a68b490aae13ac239857f0a02159462586830d0a1af435986790d5e19ac348869d0912121c2c784c31516045c0368283019203345148ac707b208c41af88668987161c2bf8589087210cc5a8853b08d22b1c261835f079a263a261c4c308960b9c4ae44db89a214ac2ab84eb0956128423985870afe136c01d804107fe1bec17e885b0fb214042b28c4b181e1a0a15ac5010ace312c34282b514ab1acc34e853a90b7161c3d246fb8b0e162413e885b0eca0c0c18482770df5216e01e8041164e2c7c21d8a82809701146388257082e012a428c66110b60c1c428466186120c4444a45d98332298c2ec404b8a4612bc02584dd09a225fc2a2853f0af201b461081030236045c1ca8a5514ee035c0128acf0cc2)) (q (ReplayFast.packedGroup 6 0x6f61e6841f0d0a1a2461c86430cba114c1f781650889024e1cc8501079a107c2c1856508ea15645f8866f0cda134434386590d3e0fbc1f5868b0932110404983b703de06f422385b10c02077a4fcc22105e5256e42d844e8c1b16c4306827090cf13b435346ab8d561a8a42dcc2d0c391f4e279861c8f93088418a82f28f0f01f405347798a261dc62b585928ec3117c4904743866a144c2cc4735890e1c7e215871b8caa19fa377c4d10cdd1b3620f86cb8796112a288c5110d951af61e6844a8d5710ac328866c8d53082c25846a78716121a352c5110d990ff626983fc8d470f2c5f842b588ea0ad2350c58518b918fe1e4863e8d37160c61746998b12301a34bc58118051a4e10986ee8d1b0c9462c41d5805e0752205c0bb08151a2e2b28c4a8d0716145fd4661861e198229fc5870a7d191627b864484e70824139467b8b0a318a24bc117184d0bb62c282ec890f11cc24340ed804a03b21c6c475092d073e01381ce81ef00a41c6408980460222042c0230109021e01180868117008c0454095806a03da019c0330129026e019809a83bf00dc0ef41e1806e0782077c02501dd0e6e01c839a8be31af42f845ed8d7a17b22dbc6bd0b6d19de35e8682800f1a5c00345f98d2e17e22e0c6970b81172e34b85ca8c971a5c32545a58d4e1692315c6a70d1517fe35385fe8c3718ac30d46158c5618522f0c62b0bc117be33b85ee8cbb19dc32e46558cee195231ec6770c7919d634c869286f71a641bd41bf8d3206fa2dcc6a90b71184635486108ca31aa432846338d5219ea314c6290c65199e314868c8c9b18a433346318c521932306c6750c19180633a86008b471aac2d145fb8d5617ea29dc6a50a7518be351853a8c5b1a8429d45f18d3614ea1bdc62f06f517be318837a8bdb18b41bd41bf8be206fa2dcc5ef037d16de2f681be809b16e402645b18b6e01322d7c5b10099169e2d7804c800f169c00345a58b4a001a38bc38b09da15741ef8083048e071424542e98b0a0ba2178c58505e10bae2c282ea85df1614177444f8b06113a229c58308a5112e2c1844a889b160c22644518b061142244c4730911122e239848a801f13dc00743538b0e0d4a26ec58709b91c4e01d8c4c8e1f16245fb47038b12316a37dc21b18c11ac62c386b08deb00b461546f38b0e302a0f3c03f03cd0e8602083a0874b01041d2439f80820e7a2cbc5870b2d16562c385948b33161c2cc45938b0e164a2cdc5870b350bee2c482fa870311f41c0449f88f6127a07fc03d01fd040601e8100814f00ec053409180560242078c02d01e103f601e80fc893b11ec24e449b88f6126a0e9c02f03a5076601781d883af00bc0eb439380620e4a1c8c03107210e56018839485e7162417942f58b120bd217bc58905ed0be62c482f887e700ec1f9468f8b021a3a2bec5810af9012e017804a871313dc1c446ef86121b86090853317dd1b2e2c386ca8b47168c00346cd8b0e15ac365c45f0b2501fe03f84e086ff0e8423e837f0aa51b162a980e509b21b12363c10f16011b1626b8081186d0d863628bb906c22eca362c36306ca2f5a1f9c0c507e601fc053425788f6079412b468f8b0616144ad458f89de0734119457d8b0627da2bdc47f09b2075c121428388e611d44fc400f8506003a0c3c36106ca2eea0bdc17b030e11ba027c2db009d14f62bd853d0af9104e08b857884df15242a18576809f0b64036404b80aa00540eb400f8a0e104c295400d808a0174027800f001a012c255868f04de0034609800f0d8a1f3402584a11826155c23984f30b021c940e684890cf61aa435a858e8d6709f435946c5801a304c1c487088d670b5c19781af06ed1a3e13e850904420ca412d8bf3186919f62ab84eb0c3919ae0d4837684df00ac01782fd0c8a09bc38783110de9191614082488c3b16042c745eb8aae13ac2c08c0c856311ec12b400d801a0ac438943538ad61372158c00f07120ac4006804506a5173618783030de90d4e2c0870f0dde1c9418182130ad61ac426e8455063a0d1c366845f0e2e1c6c1e68121083e3172158c00d0b8a1c92006c389001e01141a987710df20c440e685cd06361df40178add0a12016c02c800b009e017402f856b0d1e13742f5872b05c20d1c00680fd056117361a9877d0b8b15ac61d42b197922e541588bc086a7003c186855b0712160402285c5063617342b583530f991736186805b00ba187417083890016013c2e686b109ba0d1c07e86450cd6073439a86410dc119ae02d805d05c200bc5e4836308d22eb2322c00b00b6013c07e86f30d96190616980f5173517361c485cc8c3b0e24284856f0d1e17363e6830d0ab616041a9c4eb0ec21c242e6828d039a084c1a98355054a08cc303c6130bab1a6430345cd8ec21c2414681cd04260ba430e86bd0c06183c11983610549171602d805d008a08842e682e10c8217542a485c48bab30ec3e68c3b0712016c02e82e10ba919061c4833f06821f34005805b009e03f401787430e121bac16981cd01ea2e4a2f5c5090956127412685448bab1d0c38483e9094215ea2e6c221008a0a4c19c85c585e6050417d45bd8c121ad22d9c3cd17e1095e255856d04ad15fe283840f0a55151625585030a4d14fe19e84dc89a31a6432043e9839a1342007c53f0f920e24284800f008a0fa438f87790e06) (ReplayFast.packedGroup 6 0x2fa60828bd781ae0252428c2a310a129be088810b14dd2f562e980ee97a702cc5e8c07301092c9e23f8b26979f02f40578a46979300a40138ae4945702cc05d8a2a978700940148a649783148c22348ad81b21b1a326ca61084e2caa224c64d089122a645488ad0716229243fc87f03312eee28f8ad8977311fc1024bb597fe183a5d9c039006a2a225d7c4c108a1075e23f820703ad1cd6276838b0e692eb6560842715992e6e1fb8b2e972b032c29540e1805a03825c9c47b00ae01542584b5b8a8e15041e185768d0b151c2a08684840b08140eb4b4f8abe12141524a93969e2d6c21d8a9296ff09dc2934b7d841a0b82070c0e100f630da033c47b00d2019c2584b718ce631541754b5387322d4a37ac4c5099a097a0ffc1ff03cd044e08986f496db14b41b7853c96cf0b7403684af0a7929761c584868d17140c25585248a772974366452f839a14ea296c52f098a14b208ac4750d1503fe08a80fe96c30a2c2b485f096bb045c08046778cee1aba4cac6ad1329104614982f2834f069c208453b963e0a2c29d4b59838219ba243c48707b62d5e31e867e872b0f041ca4a8389a20faa29ac121150d14c629a85310aaa18245414b5184260ba21d4c47d07512d36257800d00d90ea61d38b4f07220ea45a142258532089417c4b498bf6077a599cb330b5d18a608d80c11141100e1af81a087fb0ff420140f781ee18a42e145998a260d1c2cc4b198aea143c0f2849c859b132c26f8240858f0b342a482c6817f02fc58c4b4198de16fc0424b3d81b203ba59ac5d71667174407745c78bee171a597c079017e029a593c20303ad2c8e10281d2963f0a2c16982a4914300c46244869916221a4182893090a72284180885290c70c2c17f8862963301e40484b13814a0d22587c0af015a2ed2583c0bb01622db2581c2c302012c06072801e90a306dc0e742398472074a427ca7105462bb2330c8510cc20c0c186884e95f30f942224a1d85262872541ca8305752b4e08a8100857b0af42e289f487370c8c1cd4ac385162922531c55914c51f4e2ac87d2957713b45474a87851a0bfc1754a1d8672088417d46a787960f7a1cdc0f50ad2299a1acc28905f10af61cd82bd150e1a9c4b6866d0ce6182462a8a0702aa117c4e783cd159e0c84090829101ea15a41758a1d06b20aea543c2bd150e281a54dc293067228ea54ac1e5059d2a1e15e815508be273c20f83cd089619b432c8abb01ea15a42228399140215c461d42bd87362a1c35386730b56315435c82bd12de2a5429a88d38242234a54ac30315de313a15eca870d4e19b432c86090736055422f8acf064616344a2841f01ea15a422283970732259c2b8850b093e076c34682bc950f0e6c54a8a7702aa2a6a533c2d305160aea51dc22114cd163619181210b19266610e831705e5258607a82ba91a70c0c19085328b1b0c0c543439b873616344cd48c785260c9c1794635839a157c244458d8b1a18d435348bb89820bc2353c41f089a112c09083cb127918d60aa8635064e0a4c18a82f5023e28ea2c6c39b133216ac35c867318aa19bc0e081550c6a15bc16b85790a7a15542508a0712c20484561858d060e231c45d86a711a525864a7893d12c213c4353499982aa18d43e4c293064e1f2239cc3130e7118be16b837287372b4c1cd899915a60e6c57c892f0b06261420f85690ab218ba57ccad307360aac0aa8a9b13310e6e155815507352b0e30e8ac309e20a3445d4aef896e1872573c21b04892b4e0aa8acf81262b2e2b983450a261652045c0b301152b1e09082ee8de715cc3794ac38c3a12dc27882ef12792afe0e682a49577024c53bc33d052615cc53b8594954310742264a1d943a113a54dc6350b8a266c54ac9e7137a156427886a30b561ae430e830d11b52a3e1c5848a95070b442bc46358c6a0e6c3a18a06943b28740b84635950618d44fa43d587aa1382545c27506f12a1e1488532950718d446d855b01260a2c2c089e7083a26f4351866d0ad21a7c23989fc94ff12f42254a4d8ab613cc5264a7789aa299e17d814105e518d61cd8742891b01e400f439b98260e6c50344438ada127a1cdcc1313ea304c23283e10afa024c1a5884b01ea15a420f89e7137a1564351866d0cb2111422183ad0b421afc46d8a670c6a0a2c246839b08ee1a7a536c27506e929a613a832906e9299e46d8a030516156c5244a6389e21872346c2910d192976278885a94a303d41cc8444949b0c4430e4a4988ea159c34f4a41864a25ba51dc41f089928b6109830918a518be09082910c5d065e622819694530a4415e468d8516227a317c68d089a12fc3174a2585220baa299c53305d528762f086728a77185429d4441862e110250ac213051a0bba48dc51509c1244e20d842a8e730874179409381261ce449089098ae2142c2c94901865227e2477c5610d3d1d8618a86708e731d8439c48e1894215da447c38b08560f6c3fec63b0ca51cee29b86828e73024c23289130ffa115448f8c57063a107c48083cd1826171447788e102420c0c229867318aa0bac146888e8d5704641704689835e11ba342c3bf0aed197608f86708c5f16ac317464387161aaa049c92101261de2208c41108dd111e10684b08883087417c409392361ff4049892087df0824170409388aa117c4898901123e1ce439d80931211))) (q (q (ReplayFast.packedGroup 6 0x18d41c58b569873109c61c4cbf800e177c0934ca3844204ac6514a7f949a0c440e68a7f0d69246e110891a8d7b107c22b86bc804300845e94c8f88ae14ea644c3cb0ce9310618383031165306e2c18c8e957716246204a8f8aba2a3a433c55d15750bd619582f48c6b157443345ed89de18d2102c03b0bd9070e0e1820495170c64545424984ea09221b8c1a306e1129e2778635039a129a358c4630d6129b618c8a6c866f144c19b469f863232fa0cec41d033a187425984b50d3e19b45f844bf8cda19cc34f8c55097e0bba516c4f31459166623185988b2f0c1444245938b26306c2cb47fd8ffa0f7a178c32505e11a561e4869498730f6c202846e91770c94644452984ee14a230fc61f187222ea5bfc4f70a122dfa666c50707fd0f5628383d4917722ec22946fb87e61bea665c40f08dd332607a883e997706a465d466b84fa0ccc3354cc78436142413b825a998b142412e4cc384360972660c4cb09a6149a65fc2751699063e13e8b4c825304a4050818e99770ccc62e4c898522160c27ac1211976322427a4cbd89ee149a628cbaf05d128b61848a2d175f314430e419f88b2067a53fc61105491a0e11886a6833b1ad4357869f0cd229fa0cdc19b008e067227acbaf05e112f61e484f4833f0c941488585083a048465d8453098212f40cf868299770c9414881211901085610a858e995b15d46564bb5851a084c0e682ef176a0aa265bc27d18852fbe5ff86788cbf0c2432f87d28d7704845f7862518aa16ac35d8cb699730c641408374996f187425a8c64832302940c84c9189ee090a17ac31505e932360898152878b139433a439387260f12563cbff158d0a5614a8c8c989b086c626467b8836324232fcc510cf5186e30d865e950f0c8454345378b0a187c29b4c418a1231025fac50917e9323e23a83cd191d32d62c38513188132462398c908a6f14dc52a4535864214d2659c12b14391a861e681210642116c3504c0d824231ba34ac6951819321e20e8c8685eb04ac17a4643883a190a658c4750a020f3433a4caf831e044c05f8152993b0a442ac8c9c995b143424d4cab8ab2160420d8c848a6f12fc29b82e8993b106c64e4ca98b4616ea653c4370d3d2be622b85b282e703d42b48af902e532961c58c0c92c315a44b04ca3867e0bda650c56d0935327e19f8c5c99270e2c6494c9d8ad21a5a604cbff0cd20c0c604449f807e010424f4c9b88b616ca63fc41d18fd0f761e583dc90ff01cc059887e993303640764c97804a00a42164c8588ea3212543c12118de189c5434c95880e303238dc71b0915324e21686a701ce020c0a94c918b0a0a441d18569033d14661c5855d08e60f2c27481c10c7619d4433851907b52a561a18a948d0f1a1c08a409d813a034a5abcb570d4d323e28085ac991b0a5c00f42ed88a213041764c8b86863172622cc4518dd32263108451097a1a7a643cc8118dd32162b2869e9907142c2b8849c9903161433686730d3e315425f82f0837b0e640de811498ff0f342284c778b0a04841e58c7698fb00bc015823e98f7202418087ec98f303240484c77986631ba27ac4f50ce9302e0718c0a98e7116c3514c698aba0e2c6348c6f883a31ba638c1c10c761c5a637c3cb08a131ae2f8867898d32d6424549f9867227e2633c4a314092a562ba8a9498cb10742284c63807a00ec0c8471384b61c4c13144998a020e640de849898c3160c20e8a5498bb1184052818e98b70a4c19d82fa98b3088419f82fa98a713dc2954c4f921a0c9441d4a258522048420f819f14493136284827709ee149c12084a1038a122627585570911312e27b8c25843a0902602c56b0b292fd610d84f709c1256e1e5895a96a310546334b4d83520ccc1ba4b27851a0c145a84b0f895a2d320dec45b03790dfe020837e8c7f13a431f469b87961a6a489c559122529a60838c048c871574321457b898e15ea428c025184918a60f588508bdb083431441a788c2069a15ec455057916e61898a6888ef11dc2f6447988f216e20dfc479037d16de23c85b686f711dc1bd45ef88ee17ba11cc4c7164d05fe0bf8bf4822b140408a4203840608e2583c0b1161d2c0e05e8b068a7f045c58144c98ae614fa022c4c900890cf619e841095cf09dc5734c498ad61ac2622c62705dd30d62ba849e985f080c0e94c2b806a04243564c2780d60194284828687ef03141fb817f0f0d145628a83fe8a5313dc2944c2382b22fb25f9c20b17e5307e27883cb07b50e3626084bb09a21a1c1f5851b0719307628983470b2930662208c1f181f04bc0968c36981b0f241ed49c9877a0e7a130c2611066115c420426188ba11644e4425984c2135412c4739895614f2193c293064e1ce24fcc29313f11bb613e8c5e81af035c3764c0b822e0b0c07e4c07836e077a43fc87f010d2e6e0c28b9a8bd316d42f48198980b055c0cc4c0380e62fea124c21b048108fe11f84cd049130061df83a086fb0df41dd839097f702dc1ec808697af01cc0434b35841a01b2376c105166a2f5a375c6ed0dd601b25fbc009002201b259ec50d09392cce0858b3c83f70f041c841d583f607522ecc0251665031e01580c700d9037608380dd02ae176404a4bf587f21e1a5f9c0d118092fb603b803280fb01f461b4b2789b22c9a523c0ad148d2c9e1238b2704892fae529810f1599) (ReplayFast.packedGroup 6 0x2cc1b281ed0c1904e626c84cf12fe131c67e8240818b133c26c84c704fe031412e40d788f60f0c5e040cb841a151c23d8541088e130c67340c98bda2fbc59340a3944628c45178a0d084e33ba045c47f185d00360648ce50efa1dfc0068ce304d2133c26382db0ae209fc0da4081817604444ca400d8192338c6748269027200344ce824301962ca2006cce319d209a426c800d0102090c59488c7109d020600680c919c633a44c9886b177233ca006c0c919c609a426784d70a9e131c040877f0efa3064006408189b2131c140824317720902006c0c912661dfc6718ce904d213642638bb918822ca40408aab027a0032040cce9019224cc6208b2919c62ee43bf826909b2131c0408ad5028a0032040cce9027229c406c811f1652338c5dc80c91326155c275877d0efe089c155810b0296206c0408a9719fa035c04a823b129a175c51985f701150206064877d08f6265c3bf8ce909ae136423f847d01f6007c046808101460e945a989808297056c0ab8b3705862a5a09cc0c919c633a4134813917722bb41218993116607340a5886a8487133c263836d0a4d052e67181391772032413484d9098e1dfc0a5800d801a090a09cc0c919c633a413484d90a9e2ca45dc8aed08e204e417c82a714e626746208932854f213c15388dc909f213c5714a7389b2131c1408240909f0c4418488a288e333a46718bb915da2ca406484d9098e28cc123823110d6221442a88c715bd032e5dc884f11b9032606587e308e2338c13484cf098e31b453980c9172931b60658ce311ba2ee4238834b19d209a426784c71a02213c6368b289a03032c46e87e308e233a4070814b09b2153c59482f905fe25c2065c0cb013131b6293823b847604f450e831a8197032c4fc80cb08e204f450e40cb99c60834238802b05a209a416d84ad01960994064804f18da09dc394870d0eca219467540cb99c611c40158269099e1364263852b019625fc0274cff943e2c6c1ec8b2090cb0c0c187886482ef151c2a6854f0a9615040bd86c502ee06042374bbb89d62532238ca9b0696338c6748269098e2ee416c82db19fe11c4113831b19f60c3c5948add095a29cc63681cd0e5111c61348ce315362ee467f834b09b2131c2388d00801b131c0068bba9a03338c6748269098e1c3418d888514e619845944cff8696133c26c84c719fe09fc121831b110a198457f852b06ca033c55c4cff8696089c18d8cfb061e2b7450f822d04fe2bfa33bc3890e11045633b811494e70b6c58740c5818a14aa51bca73146e057c54c4cfd8a9a13642a784c708fe11f4121814b011a04f45804cfb933a221446e897106020a9c56e4cf1981e0be2673c4cf098e14aa633ca3b06352eee26784c70a4a2d6c068804e88e309dc121442598ce27fa1e0c2a7110a0c1456e42a793fe0734442426999ca339c5dd859d19ce338c5dd847b013208340328447078233c402f8bb91726128416889e904d22cfc1c589be84d3133c26b854f098e27a446e855d04d230644b889bf05fe0a3431a86810c2a0a9c073842484d309a444244258aba11ec50284cf09ae153c23884c7183225c44df8585051a0e2c31a8a650cf210942b285f099f32d1c59c83d9144d33c65dd8ce70b3a27fa5ddcce7133a264c459855f09ca33c45dd8933060e25f44a6898888632c942c0861d0d6a10c46424bbb99c6339c5dd877f0efa133c26b854f098e306267bc28d060e0a925ddc8b3177233c44c9847b10d607345768447041a01941e1828717762ba2679ccf3116533d652d8427160909a61438269039a2b62679c1cd15d912c64df81798b3a25f20bbc5470a9a153c2a5854102f205dc362406588f6019403184b0873f11ec23e839e99e311ec4c984a3132d33be4e2845713b908de23f8237185d339e67388da99db07344414ce799c61f6c673896f0fba133c26b854f098e11ec16c80990962019460c8ce31772339c4b78ce5133627f44418287039a2b641aa833915c1339e6728ce699d70a342af8213039a163c30382a499cf339c674c4a1013100865608a23154e02cc085802099cf236c4fe855f1336339c50384eb137a25344f34ce78606281a672c2d719c501f6071807c99c7151c2a0857899c311f456a81fb1759337e4c4859d13cd316e0958c5a8f5b16743d64571895a12bc036450b8a1615c424f479f8a0e132c1f885248f3b12ac650476b8f3e1e7400f47698ed21dac03642c986620b22350c41f0d4128a61928a2887430ef41d04cdd851a156c62848ef883a23ba1e2c47307890f7627883dc99b71adc0e085ec840f13b42ab861c83a7081c0e94cd982561d8266bc32b0e05335603d801e98af315c26e8a00877f107c0908452873f0efc1cf4ae789ee2b9a669c65112250fee28383fa992708d405a823286e30ccc1b84c4d88b625aa114c4c104512e062138b808d2b0e2c34a496b90b616ca4b4c569033d259e20e838b0859257e23083fc837b15940de495788b21b324a6c6350d3a18724a1c41d192524b61c586350a36307a430c96b182625a4496859d12ce25ac2b58957129a14444a18af90b561ae433781c10ab2257c275861d05fa0c3c6268860845308a41ef4cd18d462d644334bed819a0a1a59ac3c316690b562318c48859303e416a82c8955f01c40194a6982be02b45348aaf17d9333e18b8ca296af)) (q (ReplayFast.packedGroup 6 0x2a9a019c021148603342fa809b15e605fc01b8117004a11fc1018ae503d601ec09e8aa700ee0514560810b02b21ab42e4803280f711fc1018ae50042082404d8af3019a17d42e884cf09b22c6c1518629044e31e403d8aa701b203b4085810515822a141b7849704c5008606685d100762ee457280c11582042c010802b00f230dc06a815116360a1e15180ec8043009404d8af3019a17d45dc8ae503d6045c01b80c114460d5458d836d050e089c0a08020850f030c1048251050e0d4c00640c1819a17d404d8af315ca0304511835782922c6c1aac2310c5103060a280bf01822c6a0bfcb3b08fe02f405880b701762c145218a231582051410180bf16362b94060c2270c51026e08b8b3b013602f40588b05049e290a04dc09b036a0b14542810505822cac1b380250d5a16d430585db07520d54582409b836a0b0459582c5150a11fc06085db0b9605fc582824f148605b4557809b14460f841f2820316722b941cf81f3168905fe0f8810197722b92060c1b505822cac1628a850556133c26c83a90181033626784d90bae03340da82c505820ea41558a85165603065f4825f02de05840b38b4315822a9c060817f074d03365798101150a04140668025006e0a9c2d783e906ae0dfc59d4357817a02ec5828ac104120d5a1bfc101150a0dfc1de83a7874e2cfa1bfc101150a151c2a7854b08f6150459f837f074f10ec59c42a7874e151c2a7854b08f6150459f83ad054d045e2248b3a820310cc5958101160a082408b83e906d60b82080c4331656045c1f484cf09b2099412e8183020111261da8b3e86ab02f41aa851f04e110ce18e8547099e1654006443181ae02621f4caf307d2102e0878b3e87d30fa4066c47f009207ac0f681ef15ca2c145a282370406033451143e9855617f45dc8c0715c90b0e161815f02ca2b041e0c137154d0ea6104847b08fe079c12682c5049e0aac5958a85148605b45f44367806e00d457982c51509033658d82090bca020c26384031582046c1b780cd177208e4572828704620a8c3788b0e86af046c1b782e085b70b4467142c384a2290a15ac14516350ace045822701090a9e1bf8b3883fb098c0fe825e84ff02b405c8a3c84d30b5c0da4205840a055c0ac8a3484b729f406f8a5a848700ec01f826284770c8c18f880a83fb11ec23f81fd03cd081653a8165147107761098c5083a708040f3414b909e25c42cb88dc801b0034671406b899e13641b6814a80d301a403582e0836b11ec23f81fe81472eb4529408186ba0d7c55a400d8132003410680a300ce02041704181937a16744df417d8aba2eea0bbccdf13d1040e67a8b0c810311ec006847f041a079c26784d90102040c0a5c36704b504e652d88ad153d040e04081d708f6028c22383c3172613642638241020604e457f8b2115ba147c4fe8ced11b504e6153884f15d22b6428f8a068207017c063c4d90a9e33c2040c0a31726019410680671142075c5e4847b088e1a141e183a7001a11fc0f382d109b2153c1b5836f06da0bcc063808115ae2bc413a82a6818b248c449830711c902062a784d905e6003423d808112322474491889311ca13942ab828d060e0312040c47b020627ec4ff88d503ba139c2ad80808207040c2af855711b9040e272810303ba0202081c47b140a23641458a7f04ea2202040c0370a9e1364179834b0272040c5a38b4b01022b1209cc8dd12e209d41e041038a9e1364179810304ea213a081cb17056610c2063c00d08f6280c4fe892111b61a34503896f0abe0c1c27580c588622c72051c47b001a11fc10681e70942131c28b80a301ae031c06282df050a2c3a063c00d099e135c23d803d0076010436487450f9e1f641ff87a5073228245a38af5148a2d2c54483b503ba02c42198c2b056a1b042ab859e818b028c06b84ad0a2e11ec006847f041a079c2a38541018a2bec57b80c709862ac4355847d14b207ec5798427115a26242058a9d06be0f64578813d1431031e57b803100561e3457983d914310316006820d02ee04e423f80a304ee074c063847b001a08340f384cf09b2098c0a580c509420b442a3854102fa040c1ab88f313261df443582b7056615742b88413116629e452782a3094d05f6250898910ee278448683e91195052e01b80a301ae11f45308ae116622cb4012810f03d60ed40a58abd017607ec026864d0891052e59880a3095a08342a38541040a130c32687b0818f11ec006847f041a079c06280a301ae12b42a384cf09ae1504128814b08de100408d84c3018e0e7c3d188a10fae1e341cc8cf8829700340a5820d02ef046c170414b841a00340a5805b05c1052e09c80a301ae094423f827703a611ec006820d03ce03142a385410ae2104c0be834902ee054467d884f02962ae20bec5470a9a153c2a5854102fa303c362417d89b2153c09f815105f1052e0c0817702a228fc5408a69154504e605184ad041a09fc610410399c2294a051c4cf098e14ac20b84d912fe028c16f8b0e8147083400682e108fa12b426783910a9a0834263852b082e13644bf8c2108f6003423f81e704b609742bf839f0a2e151c2a7854100b6040c209811b03ae2ecc09c80a302960d240be80a11601052e26c854f067e1e1c17c40a389b2133c12e80bf1786133c26c825b06360cfc233826101462b4457e8b110752) (q (ReplayFast.packedGroup 6 0x15b4255857680b30a84216403188e62ada016c4f112b5002602d805900ba017c03d856b1826166400487690db61e9c2e28751005a1eac1c486fd0602084c28886a10f2500b6004805b00be304c02e80590f5a1da2005c121015500262cc802d001200c400540ab96e21132018c5c51596156401887bb0e621d4c1c486ff0cf61eda018c5590ad6144c2ca831d0b8a2b2c28880310da21d643a683890b9a02ac6264031860600c464e86ce80630c0c2ac8078801300b42b585130b2a0c742e2859918261b4c3b687770e8e00241c481210cbe1be2016c5c515961664609800b0ab200b4369876d0e5625a43a3402d8b3a002e0668009801600242cc85c50262016c56580fd005a00c439f875b0f7e04844b480f5171610a45bc40cd8b321b9a058c5310cd901ee3d887250fbe1f3403d81cd09e60c442b0861d0d6e0704547878c80f719dc3ed870900f616743be407b863201ea055c4eb09e61c0204dc4f303b901c603880ab01362aba056c55d0e6902a62f68305042901f6146856109e201f2050c38b17f1022e16b837680fb0c1c5d782ea80f709d463e407998121aec3578aee80ef103c3444049807e00ec26f84d304c5011e2b98510806713b452e402b805e00cc015814714e900ae019814d006601e40158147005e2b3451c80b1159201dc03e402b88fe00cc101802f008e01242a6854f005603940998251020101e60178079156a2b3405780bd14722b24085807c80f300cc2a6854f02660394015807b149610ec03c407b816202bc5858b0d00ee044203cca3d148a01dc5e7402b805611fc23e808a806700bc01980790152028403d8a74815301ec56640a1805e01ec03ec43b158901ee23580a680f300cc03c80b7151a2d1c21d8b5480f3038c513803388f611f46008098805f02cc05680791456282c0178a0f0216037c513402f816601e40198a2b01ae28cc0568a0b049e28640858a27092a00bc01d807d00f500be010847b005e02843e2407b80f202cc01980ad1416093c50c8a2b01ae28cc0858a27092a13642a7847b142201ec50f82f910c20b941288a208143121450b407b815200b403d8079016600cc0568a0b049e286451580d71466042c5138495004211ec11b8a17090a02840c18369108606544c840a1942211ec510815b0142210a054c0b300f2284401980ad1416093c50c8a2b01ae28cc0858a27092a00842a384cf08f602a411b8a17090a0944510815b108606142cd800c8153064c0a94079806602ec054847f0056080c09e810502a22ba401d8079049e2c8457b814501c22aa4066807b04a229ac59682a3069a056c42840e188fe080c57480e114d618a41138090819b02ec09e8a8d006604140a88b211552055c06686630bc609440738b2c819b02ec09e8033020a00ec0158079186e03541278af7008e025415b80cc828b02ec09e847f0066080c5748105049e2bdc0db803b005601e461b80d502a2011c2f985f90ba60564546814501990566590802b00f60a1c535414580920adc5a4413d8066035c04c410b87ea040e23d847d1391035e1e180d681cf0d340cd4033817202ec2a6854f04fe042c585803b00f200ac61b803301e604fc0a680e4806700ec0158079186e096c53e803317362a7c588815d01ce2ccc2e885e50336064c0a8808115fd039e01d802b00f230dc12d80e700420e0c08140cd84a22cb201cc039019a2eca060c0d90bb100860608020822f0834450407b807a01ea088c43b1611042e05c80b31435041e0888107152100e601c803715e9041605d8a4682032af4556824f156206dc06a8a530a9a153c53a80e5056e04f45a48ab90b9e0a1a076c4d904bd038e50780df887628ba06bc47b0a461aa2066c2c50369030604c847d03f502d620d842c814f2a4c053843508722a22053cb4b087e2a42019c03d01c600ca04dc5c7010901be4d8893f0242209a010c02114ca050c560806f02222cfa037c02114ca050c560814d144604ec553814f163601bc5e985f70bca02cc201408b8076123203dc0df186d01de23d847d074101be1138231045e2b940458b04806711fc23e802b19a9008601082db162900962768486804301dc5828021158202e4085802506ca0742012c077004200945608b0506ca00cc09f8a22806702e40198bb915ca07c4135402180ee2c140128021019a17dc067813502662c6c511822f016a0214037807114860fdc0ba8b43014e0fd459c8435167d01de2188020804b008406685f7154e00945118077016a00cc5e84025954e026c010807b17722b94153802503e207cc58280d71689026e01b8367036a2bca03dc40b056a036406685d101da0a8c08040258042009403bc43116090096560810b154e009405c86ad0b9201dc6118a4280ef0094560810b01722a9c015802101ce15342a7847f08fa00ec03c801f01ca2e6c5a1815d06ca065a010c0cd0bea009404d8af3006e05fc0108b0503da01dc560810b1676147c08b86ad0c160d94138407780422c1406685f501362bcc0bf85f700ee051c511407780662f441e0403388fe089c1168b2315c9008606685f501362bcc0bf85f70042290c0198a2300e201dc5608085044e022c1ab8ae480ef00845218033144601c406685f501362bcc0bf8037022e17dc012810b05662b940f586ad0bce06640b18b2b02aa0b0c0ac8a851816) (ReplayFast.packedGroup 6 0x9442a3854b0172081436e86e90dbe022c36b41c38a8e15042bb857900ce0fbc565800c814700841c180a280d715042a385790aee133c263852b041a054411981c304d201aa0e1c5470a8215dc2bc806716fa0c6c53b800c82132b340848a74806b00dc01a8a7a82b707c40f68ad68267070c0ad8133171d056e0b0815b1711070e5de8b9d02ae2ea2064c6ef0191018e0e182f880c3018c030442f885e329a1cec5650ad22472066c5690199078e2ba8cad167a0e740f1451184e614b2287c4730d2903ee2ba80f701f512fe25f845089bf142427b827716fe14ac250840500490bb62ce893285930b2417644db879a30cc35e402d8ab600b226bc55d006512fe2c284be89a7158423844cb8a1209dc62943d996ca0f645e544c38996134c29244a78dea310a24fc79f199911ae1408cbc845f127c2358303061a1fc2114c229045d127e3f98819060e200a114c229060a0c44404442984fa017212ac42904a912661018378892b024c520884a891b15642ab855b1189121e16b853c8783088419486ec81a713cc1e0408f811e034a23ec4730b0a0a346358bf888e30a3417f853680631614018430190ea0c044a8446b90120bfc3fc445384e615da224c4f7187910fe195818c8873073458f4363807601041fe41e383c6007a0c3c18717b20d8c5db40798ab20c8403c4433936610c643d88d100be27b2214c291051a2232205c93910ba255402f889a8807022c40e882307ff13ac0db43c189d60b72129c54318cd092e125825309c10e7e1cf83c0846f160c65840c3818608da0a2c31902890fde2b2849883fb133c0fe43f589da250a1b0c66110d1088e111836087d716743b743e98b3a1d9a1e1c3cb01f90d861e1836087cb15644b443c187822e5a1eac6d50b3a1ba2117c7f90fca0c243f8419d8ab20672102c5410a9e153411740b9840a28da057c0b9015d0f0e1af835b17610e7e28f839e878314745d143bd927e23f44b489b08777144c602400b883e002a1d6c559145907f626c81fc81cb153c2a680e484170c0c44c40bb841602ea123c4c709b2091a1d4cc1505990e9e239847513f50dfe11d8800857f144c12e42298fce0c1c3f640ed857e03b42a9415f82c2057c5bb40e581ca08a2099c167174902f65b58133174102e605c837e815f0dfc05e80ae817700ec05d43a197ee02421cfc51b17310e265b78133177d0dfe5838b0316e50d763f1859d0efd05d62b4817480db06ac0d6806c813f027c069422386ba0d8207bc50f093d01fe111807f04b902be0578b6e800b01041dd806c80031b1c2138001000a03da1b8c569020b107c45d40cf8236033c0824369883e11642264367954230b43e9436589ae133c1ff40d181a2148c1e1841886af106c2b48a5081870a3414888928177030c03640b381662d8c05d8b5e816702dc0598b7a858f00f401f82c6840300fc100806c86ab15742b088d4869b2f845c1842717c50cb615188548183232c43b80c112a5090e26684c50485095644d828b11bd08de472828b114506ce12a83f309c106c60d981b1046e09cc20a8b6c85cb105c20a82030a7a148c1bb42dd90fa21e43bc859908be21bc3f58513083e0f3422d856b180a30ec565831d10be2164090829101ea15a422980b119010b6e541866e80c30184170427186460a2c2c1841f01ea295430b8a6681530a34054426b87161c7c43341e5861a14ea018c28d006103ee0f280fa844b0be4112854f053609c210fc475073218fa07bcbfb07b203da0c5c18d1626062a07dc50d186a0e74052834304c6088c10f826b003e03ec54a42c98a720baa161c33303460dca14fc47305460a7c635848a856b160c64442b3865a0d4a153c56b0af109d627582750cf90a562508194812f008c01483cb09d21ff4143400f89ee003c1398096835315bc16b85790a8614f40d484db0592096c2374287883a325a13fc2a90c0e08d213ac69d004e00a42ab848a818f031c1868303112d031e49283071149002600480c6819700240654273801215c2138c00907a909ae004829484bf00245a8425b80122fca11bc00916cd08ce004857a845f0024362404f8012013a116c00904e508a60048c36842b002460b401f8012007a036c00900d9080e00482dc833b16040ce41fb8b0623ba0fac30719b907762768ca483ab156462641d1896e08a20dec55b14fd06de2ac896a833f15640cf40c9880e03220dac5891235066e1828cea8333156c67b41978aba259a0cac5010379064e2768b5682db0c140b6418589da31a20c1c1eb180d05fe1408313189505ce22e817282eb1614512416d8abe2ed20b1c5830a3105762748c9481c30f64070415982b231ec40c415982b20c0c18787e682b3200c18487e8828b09d41b8413d8a1232dc13e84cd12fd04ce0b1816d172104463518b590c69042e60a84ab16fe0752082c009166903860598bd681930f2427f83ea8183278406085ed01c227a2060c9e113d21ecc526830504260a340e6855f09de1adc35a86af038217543088bff17f208cc6498cf705520bbc1d981f5021a0302054c55f060a084c05484a706a20322080c009007a1a4207ec55910b63192073c41f08a1038e2af8abe81c318cc35a8a4c81bf140c3ce40cd851600c2045c55909e2216c351407b84fa0cbc045405f8716293434e8bf880bb0ca418a837480b7))))) (q (q (q (ReplayFast.packedGroup 6 0x17140c18559034216740ba41a18ad6164c22a808b045e15ac2c984550d4619bc0e0863b125a16742ac892b12d223b20c1c56b0b2611542898c05063a060c0d08975126e163447b41a18b3a107c47489270d9603d42b480b11175060e2ce88108137253c1b88836812b304c00f407d860e14ea02ec559038625a4444401f80ba27dc02e89f5108216744c7801f12ba26cc4ee809500fa245a04ac48711a21284183817d13d901f619288d1060e327200fc05d13ea167400f898e80bb017403e8095109a27a44df81b512e1025604d809480fb01f40c189bf13d20b5c46e853d0ac2128401289fe830701f402e8183034220a44de894109ce075e45e81c38242156414683070c3a03f435784c1158d06860c181a110160b5c3fd853d060e128404c41a189e20f2c2ac82d70a7a1284012896511aa04840e1402587960e2c088802508aa1014344418385ae068203ec05d00fa26fc41489af11fe0f944a0407d80ba01f442689e9030625c20dac99d150e23720c1c92311ba15844b4407d80ba01f404dc177014613c41e5809b12de266c090830301f9026e1768183181901f603e880b1076026c22a8689080a1fec1838a630d6e18ec60f838b108d026e04583070ff501f604d849512de279c090807d11b5026e04d84590369070e18380fc836b1a8c33781c10c7624b4062c08b018a15644b489648137254c4868c4f08b2026a0d0ca8b0181026e14881210a660c1c465405d9536007c04a805d01360354426409b80ba007c04d84591095026e22c809a80bb017400f86a30cda18240d0884d133a248c1cd88dc8367101c0ee89fe83431a8c2d586b914c6060c46d830d1335060e337863b0382167408bc92d132501760bb801f862a19c4480805d025a04bc2a185490aa202bc14c827904f6007c2bb82df04b6045c10a868907020f4c2324181881e0e3a0bac80d124a25a4473417388be11ba0b0c11f06b1056e1818c9c81c30344070415789562dfa0a9c10b19850476165811d040105360908c1080030004224413f8002092a03fc00100fd04ee00081b2827300040da413380022aea08cc0011969044e0008bf482130004270410789e613c4436410391e2107c49880f50ad214c445d40f1864e2432076c59d116503962ce898e81c30dac29e40dd899a135429240d7860e05f2014c4f7043a00a206ac45913ed018e0bf8281062608740318378819f03d40b98b8c8197113c16483cb127d02ee40d898f12ae25f205cc949080e2502059c831080e209a057c5430755029e4b2817d12a5026641480991075028e426884b0137167440d4099908e05f44264095830225f2040c59d12e901ae24f83fc80cb157c23e403983620b9201bc29105e100d62ae83f4805f157c14f402b8ad209c2014c589044900861928174801b11741ab40098aba09aa001c309013500060008003008200f423480a68007000c00085470a8200342bb40038a8e15042bc85470a8215dc106800100120dbc06584ad17da000c0a382388013000c263800109b2050c0048147035e0194122808c801b033c2bc4003829200062a385410af200042a384c708f61504233857716b6035c10684470afe105c0818101014d00062a385410af2000409d806b007200042a385410aee13642a782f91772091c08c81ed08f611fc08980f10056041c06a800303fe2df401a834b001a008401b81a1005e178c1b58663005202ec3428081012a05840ab8aa4812b025404c81eb056e2b8204ccaf508762bea040ca7903d629ea014c0b9031208a2010c021005216bc4ca85f715922a646018a12801b2ae45518a8102ae0202001c4d90a9e0be412382d700060b04006808d86c219844318852801b04cc0404003855600ac26c854f05f2091c2a382cf000600dc006835f06c102060108383157233fc50f887f1545000e01a802b004200a404680b904a2000c5588af101022652046c021005200ac2da85db0bd2025453a4039829a000201bcaad03d62ac2017c021005206844ca85e502b617dc50d8b0b01c22a7a006caa301ba2a02000c09900d600340c181ed005e02cc237815303ae01941af81ed004200a4123803906c209a40e18037132a07ac5758ae914ae000450b406583da00845928b21143e000452f4039899e13642a784c702560024179803b0082014c5c983650a5611941b5833d07dd003604c813f0072003416b836b14da02fc0fe400d80d601942a784d905f2151c051808d015e00f401d8b9301720034358822e815f083426780e5092e301400640a38cc20d84180835f0145019e3a48715060e1dea032c021164a297c4568aa28073075c10684cf098e14ac0338065042a00e403581ed09b20904076834b04d2042409c80bf015d04e60598021005216d44ca8665159a028c56d410982720082076c4cf098e14ac033820d00d60b8426c82410a9a151c2a58541017e03b4084413982b604e458640ed858203b2084c4cf09b20972083c1070211060e0f68021159a2b240c18a5283db00841d783b116a902ce5378bea805f008401780b3159a2b240c1c0011425000e01b8021005216bc2d885f70c02077c0c1800315d22fec50b41c38042286457d8af700022962035c14f08de01ac231800c80d705440a085410a8e15e4035836d08de11542bb82fd09b2153c0e181ed05f631d20f6c20d092e) (ReplayFast.packedGroup 6 0x16e0128ccf022e0094667805a80d332340c6405b803e009402d812b00d201f42338417067e328c62c818d04a61524209845280ff156420e82dd10e20e2c0ee86390c7618cc32886b710ce10b41968a6280fb041c02d812b030211bc22a807d00fe21b44d2830f036d01fe351808b0cde19b417e830f0c76194401a82dc80fb041c4be807d011501a643b8989121a278462c88cb05120b4c0de405b86560c5417a80390a9201a2012c01f008a016c012809f069201fc05984ca813f01fc18c8095099501fe42089dd122e21ec1d6895c804b016c00f8045004a11bc04f83490166103c130807e81671bec089409f882a105c207857d012a080c17e83190e7214f4250848d020e030c06080990c3a075420e86b5139a29244824025803e016c22a84670996009403fc107016601fc4a088ff10da20a44be831f0d2501fe045886500f9009622a827d0a5a12b42508cb709c6132c03f8025063a129c1bb884f017e080c04c81d50116027c4d2402580fe00944a0886d1052048432f40258ab20094062884680ff254c627807e8167254c4c4890d0b1a20ea03fc95310ee1a4c41d405b803e0384237840f00b6142408b84f7062e2b9c13b8c25165e054a02dc01f01c211bc20780b30afa01fc02d84ab0562150c5bf8a3b049a151427180b904c203cc436882912fa269418781d480ff1424022807f028213dc18b82770276054c625407f844214240228a3b0a86152414c857703a6148c290807f0e25050605c826101e60502070c01f08ce03842658117936610c44ee40e188ce007c070805b09560ac42a1852d049a28ea070c01f08ce132c059857d01c2045c0a0c559083a0e9c47f89b9136a21b44be8567061e14bc45e411788aa038400f8467099602cc079c08b09e201f4186830f10a901f6351866f0c7621ac03e899281c3007c23384cb016602e64d784f1121a278443b89890aae0c3c30e86b50c2210e446540b38852007a04ac039081e105c20a80e1093101f61c5868319a101a61ba8373050a0b7c13985770a860374179401f803e1664030c07d13ee01f450380b300d2018403e801f12e226744f489bf0796107446e8561051a0bfc04a834301f63174502811f0aca12fa059c06900c201f400f89e9137e02cc04ac09513a502ce49184610ad225c44918291137e27a420e8711133a23742b084d305a6321c30b82bb023e03cc0c5406980c201f400f89bf09d227a44b8857d066602cc53689d3110a13fc20382130a1e27fa030c07d13ee01f45038a9b003e336403e812b13d226fc1e58c59193e274c20380af017201840348669083222743514095812a1af205cc4e90c6e0f6c1c589fe812b19bc31d81b280fb01f44fa807d003e03944ee89b3066629b4218407d803e02e408b809512de279c4de807d09e20f2c4cd830301fa047c2ac8c8f1916274203ec07d1379025604a84b1012a045c05c801f079605041a1855909ce16744998c410c3a03f4357811f0cd2317457c89808323115423085b3134901f6198819100fa022c22a81a880fb06a422a807c83230bf4317407d92a6232c2ad807c822f2a6c05c4101825610fc18a832b17fa32ba05cc0b90202045c4b789e7137a266c181855909e2022c30e84550d6e11bc31d8405183e0e2c4fe4117820202e400f89bd13ce04ac6518c59193e0bf4057808b00c201a422a841908dd040600f80b9020205dc08b84b082eb1284170853c822f1564273859d1266310430e86b7038218ec08b41018256328c19f8c59193e0bf42a18549015e15dc106806100d204040c6845509ce05dc04581b7134905062ce89888173007c04a89e7066629b44de888311b6017c4fe4095803e15f404a80b3066629b466c855909ce213c30e86b70c7602e40a089a510da0f3427f8213078a26d20a0c4e70ab2187435786690d6e18ec1e586a308aa11bc20283db0716323c4e540b99292250405c81dd12c9025600f8cd9012902ce1998461034e32ec0c8846f028210341618b4d04f2040204ac33314da030200fc01f012a02cc56589151362276c4f98cc90d4a271c2e285130ef20f24203868f180a119c0ba81eb0a7a320c5ae824d073d07ae25084d713d505d641f845d13e624542b489ef001a0e6410f838d0cb502ce00f8acb012a007c059809313b220f4609898b0646056c2e289588167007c04a8c13013617142898c050166167447540b3863a16744948c9d060e22aa04dc59d1305025600f80951596026c4dd89e51092024c22c80f50d4619b432c856b0d4a273c0068c5714020c744848531057a25a44b6409b813605d441386a5106202cc22b85b30cde18ec0ee884482eb026c609856b0d4a05d447e897b13460c8c07a8c9b0cda14c42e283bc82eb1a9422c856b0d4619b42e28513180a0c7408181750343238c543889082eb1164351866d0cde18ec20e856901ea14c445d8947080e07744b1409b9072242c60989870646242c41c856b0d4a270c35e841f0ad203d43368531117617144a84095803e02540ba8acb01261a9404d8559034226844128c9b12d219b449e8659057a003448489b6834315ac2e2859308aa022c0d088070606205a0d0c559012606840dac303061a227a0d0c969125d026e2b589ab106e261422c86cd01ea0c8c336853101360af43bc4175959605d20c1c669193624d4604897282eb)) (q (ReplayFast.packedGroup 6 0x34117803909ee0174292868b115e0a544534077804a016c02c80770ad6137462486a508aa01fc04588b507fe22e203fcc4908aa14141a08045007202440ab809c80ef22f445987fb112611644ab832300fe15a407a808b0cda19cc45182fd061e0d6c1af86090bc221540b882bb043a0582012c05b05aa1ca4012405b80b2016c16a80770f22009203bc2d50ab213c403b808b14c61adc35a863b013e1f3c012c1a50049027e3288455079610741c581970856069461c407785fa025418683110efe264c43580a7025600a422b898080b7016402d80770ad613746248455013e022c18680a7068224aa053c6a30cda194466882a3032d027e62484550ad6137418e86a50ab2027c05d800d099204a409a81d511ea15a40534135896613ac01588fa825325cc1ff897881770d04063407780b2016c03b8829128201f44be830d083a15644da84730cfa00ac35788ff0cd2113408f8a1c80ef016403b80bb14c61adc35a86af03821944334812910ce0a840cb412992ae211a05dc30d053a02cc668899280ef01641e5807705fa02541868311017621ac33784f7043a070431d8717132501de0458a630d6a116432885590b02211c239838b085e244a02dc5590b020c1c146805b00ee02cc03e8a8714c6211c35a8473071610bc669407d88b220a203bc08b00fa234c414405b85c615ac26e8c490d4a0c7422a800c80b301642b586b109ba04a418e85590b02106c03b8977125222ac02d828d193a040c565813480ef01dc44d807f1596223203bc41b063a15642c0830d1596095403b807f026a040c47c41358d6a1abc6428bff164e24440ab885680ef201403b88de825315ac1a084dc80b315642c0841b136623444c784f1061a187435b86b503821944094895d026a27c464289ed0716016443341358ab226cc278861d0d6a23442c082b1185227b402f80cd10f6245c27b831705261a62094c28d00fe32ac48b825713e104761ec8bcc822f309c131409f904e208404f881e820f0bec09a8410820713c4246861c81f31e443da87c302221f3a070c1590dba06dc36f401d90360c94499401984ee086c2c381130ad630741a98c490a0a14ac09d83f1057e079c00e801907ad032e18185b3036e19cc25b8c5518610316656804103c5030e1e08cb7017f0fcc09940b38166206a05cc507080102ce22c898e815f047c65d408f803e00960018acb0049017601c84f7001a031c11e8c47022100360458403001a12dc27586e1127500e633080d3001a0172012c039000600942378417082a013c29e827315360094237853d0a4602bc20a8417081e15bc04a808f131233bc0c3408f8942023c0598223029e047407c82608167264c0be897c811f061c03ec98f011625f2012c455091a00944ee89af119607944c4407b861a082a012c48d08ce01ec54d84cb08aa034c330861d01161abc334807d004901ee23384cb0865016e1838303115500e603d8002804b20a4083814b0116075c4a0400d8ab2022c30e81830d5d000e02d801f000602cc624835308ce003425582b1049a14b2006cc4908ce15ac3588283182602e4006890b130e23244ef808f1071003605c8353063a312422a856b0b8a132c05f8039001a1ffc47e81a111e1003620e800d004900e6310866d01961a8c037400d8cb200340814025904e1fe43f685690049003601c88bf001a235a05fc4cb011902e641f8915131a276c46789c713de0e6c30d800c8167103c0b9409d85fa198427b8277022604ec1d48cc280ef0c34191839b02b6185c49c85a914c50176114840280b7007c001856b0d4a3124358845508ce1234609805d00ee016c47488f703ca222a02dc077091a027440f8975116e016c4d4409d80ee171424680910a7501de4c188c313aa20d4483830d073616f433e405d80ee312422a809d0b8a0172053c28b061a067204fc80d08060c343fa405d818e132c20180d300ba075449a409d80ee312422a808b0b8a0246265866080ef141403b88eb11f22234487830d00be05f442b84a10a5101de1a985c5063a132c3308c9d0815000e00188dd000602444268923137e27a44fb801f00ee02743518c9b08aa332c4e9409d909a267449180390cd901de4f489f7083a26fc2be809d0d46326c22a807713a502762b0866f0cda07045618a050a0612ac2358885014227fa048c00313d227dc20e857d003e06044e980910cda1af2048c8dd124603344ff408f8abe00aa02dc473005500e6304839a804b2114404838b00c9000e00f80250302016c0018039011e02444a98989135e271418189e10aae323a048c08f003e0094001803900b606040228b7f0996044c25084af0956119c048831d0ab210740618095013a0e7434b409d814e250204acc4112660c3445140918252331c1eb801d03cd023e00f8025000600e402d89dd122e263c4ae807f863e056a034cbe717ca109c5c24039850232e418c809506f214b40bd82df011e09ca001c05b0182027400f803900b600942ac81070302198418d80c30c3a1adc357863b0cd201f42378405082e000c18e8129012201a408f8c6f18fe2692001c559020e01fc4a0800310d901fe2ac83cb07b601fc1c5800312c9027601c805b13ba245c4c7887b12ba1564148831f000501f622a808b032100e600f8025031e19ac199827d02a20b7c01c809d0a21) (q (ReplayFast.packedGroup 6 0x70431d886707b61a9c0f980b7076e01b403a81d11682019a036c8cb071613b431d86a707960f6c05b81c110ce01341aa87230e4e11cc15a816307ce1024324864711ba17dc035864f0ca219a435a8c650c3a08c45e8406b883a0e2c0cb810f0855013627688cb07160f2c39187270d4604443218cd10cde19b40f983b90c7619441ed86a7032e02dc08785af009a17d4333806702c6192411b84a880cf06e40e881ce80c31074109828d05de18942d5845080af2b2c289877100ab11a400140538aba1c6c2154051843609dc1a180a518bd013e4d6804f0102304c4d7404f935626b44d484730aae26bc35282d50032267c40f83cd116e0d4c18e8c4908aa013c49b84c9056623dc0158974809f0484146830716e2113a00cc04f0032276404d89da8033277400c887300a2013c4c1401993ba2b2c27b8b7f095e12ac00c405180a22b2c483405180a2252c10985850746188c3108609134e275423989dd0b321a9441a89c1145212f40ed85010562275a028c5c513b9013e60989dc80930cec381401f88d20102008c011003d000e0088002808f004403040418022023a014c011005100fe008806c807b00440d8400f8022003a01dc01104e50086008825e802b00440274013845a004601d80a91826014c0098011007a015401f82fd15960b8401080150e821d7439087c105a616643748131024203d45c340159826005401f82fd1596008428580410fa21cf438e84750ab61664372802b0f790106609803f05fa2b2c2ce80218a161dec3ba87490e5a11d403585990daa00843b7403f9596304c0298013002201541708599007e1f0437487410eba1dec05e8721026204841698ba6807f304c00a85990a1600fc02087750daa1d24396847500d60084065404180aa014c17080410b3a1cf2020c03d0b3a1b94320871c807f019c1868046802b00542338c4880770054233807f0fc61f0c024803b00a6014402a8057013e0f84094803f08b2010201fc79107961f7427e84750f6a139c20d85590b02012400a840501161a8c01f869b0cde19d4173822b0eca16e4386409f807600540288057083100ee01d801480ff00541ae87dd007700ec3e1404988da0052020c6eb0092318a01fc41f0b06014402b879108321b341f0866d190a04a201dc41f080a010420780df0f4a1f6422b83cd0732140416d844a802f13b404f4015807e005400b803a80d7156c38a403b86ba1f7200bc015007e1f7400a806b0fc61ed407b87d9002e0ca419787650e8a159c0cf87c2802f00ec00b87a4807706bc01d803d00fe101c3c8406b802a010401d81af00d604ac4af804918c611543f187b50f4a1d943e1872909ce0c1c0db406b80a6014402a80570dd50126029805100aa015c19986ea802f010401d80490a29005601f81410152012c28580130022005400b806b0e9e1dac3cd84fd0b321b643d084e7019206bc1f440c98a1605043cd856508ea11bc22a87970f021e5420f8121181a156463b808b05ce3202035c3bb00d603241a386e4819301ac2cc80c9035e0f52064c50b0dc60e6423784550dbe1af406486d680d702a43bc84550096034c0aa8011002604c4285803d10c21ee409083cd083e113c33686730cb21784067806a81a70eec0298055066a2b2c06581750329032e3de83eb0f8102a61a0804904860462035c50b15961cda025c31d077500fe0258353007e012c01d80410f4a0124666403f809600fc01d806b027a02a43a084cb04b201241218133058e09943ae82d101e502a63bd80a90a12132c024824302661494382875d09420e8c34386228153010406f87d480d7012c1a985810082037c3ec84750a021e4427887c309b6083c096404b8152012c035813d0a1603e416a85810a2e032c3ba87730b421b543b78501032a0fdc27585570d7e136c0f781bb0bf604d41b881de8197032c069855701c20c3c08e8c8f06821d2a08ec3410ea903861a084cb0ded034e1a0875681972b2c18182e305aa312422a831d0996034c070811d0e5e1e140658782823b0f240a68733193a1ea207cc47308ea1f1a054c04b00d604f43bf879109961c343e7830f0aae323c3e1404b8fc61f2c19a877b0e421714282804b00a6014400b805500ae02a425085250eba0e443c484f7017a0e84382831b039a0472054c75d0152132c382406b80d61e84035813b0f021e643ca87970116029c38c406b827600ec020806b094203e40a0c45f06c504ee020803b08aa0ff422a8c490f4904d62e28748825700ec01e81a3065604ac0c4412d807e00ec28482628253010401f87a50fb2143422140f78ada03da079c7210e0a066c3e540bd8e420bfc03340bb89fe0f2420383ec812b02544b882ff133902ae04a88dc808f09b43904025912a22c462088b1008e229c012822f08b602ac44a404791620094117889508b202744438047188102ae04e8acb110d027e20e83cb111d0276090841f05220c941b8858b015502460b58169173901fe1c4815f017901de4fb80d50d45017602e8817063e201a02ec323064a24ba02dc4f10785016626183fa80730a6c0968440804b1664459400d80b2016c0128077001a22f43fd88d5079611644ab80f3011619bc27b82fd012a0874638400d8ade107428284dd18921a94264831d08aa003406386cb0cde18ec01c8405183e22a41c5823c8073) (ReplayFast.packedGroup 6 0x26fc18381c30c3a20a435a8611054a0b440a2897d163e23fc58c85651371001e02186690012085c10c84c1096e011c146855f00a61ecc3d789e9060e014435b86b50382184424582a9054a0e14086800701b603642284007800e2f52029c4730b0610741c58cd10be210dc0294009808e002420e804f00c21abc02d40618012107402784ed07961ebc3d984230842011c14680230abe11cc2c18bff0b5a27a418381f50c3a0bbc35a81250c22066415481f9021a03bc2e785fb0b4616dc24882ad03c10026023828d0abe11cc2c18043001217c2021c0470cf21abc021886700b727a4028c3070205010e4df83070bd50026023828d0062008c2af8bff001226fc18384eb05d2187402186b5055e18440cc40098ac6008c2398583079613b42d6848f00a227a4668843700110146276858308e60f2c2d684fb008e19a414680230942157c183810308a209d435b86b5024604940e0861110ce122c15482a50f66278c1c2810d01de12742e781db037e168a021c9af11fe26fc27581c3105200ce2508b191372128c60d89bd00a22692018c023008e157c23985830066030420e80430f1e1e2c436894109de0734146830504260184032858f192608d40fb803100b6021c07585bf055205b42ff86130c1e048c0e08bff0be2122c59383870b4a16dc15c808080cb175435b8a4d137d00c61098305051a0734277841d0abe1ab42d385bf0bf601940748067046a181430186330c2200c45ff82a505de2c9c09282af0102122c23c83870b45020624981e080cf016c043406584260c1414681cd09de157c0b6827f024a021a030c41d07720ecc029405b860a01cc1e88060808700cc060841d008e0e2c02181cd00be33440048971086e0192021c03301820e2c27683cb0046011c2af87070e16052c02188848067019c0198315008e157c0d7808110ee221402d80a708aa040422c87ee80b713b430e805b0d6e1ad408f863b0ca200d2040c067006606bc18a8047011602044f4408b839a02840c2867f023e18f432a80348103019c019807f835e0102033c047135e21b403f897d062a06bc0338c3f00aa0402033c3150cba26fc188806680ff26fc4368047061607344d7855f149a1ad43088b1f044223fc62d8a1d023e019e03e83668067011c2af803310ee26244f481cd0622293435a86af0c2219a458f890d0442287462d811f06d220ea019c047006621ac02f899c8067008c02380330e0e1c2c4428063871613b41e5855f061a010e30e805b0d6e1ad40e0863b0ca2219c1ef8c1f00d6072c03983b7016e2aca019c0470abe017c0e680a106160614340811f0c2a2c7c50e89228047010c01184e5008e157c01986790d5e17b443689bf0c3a12c418381af0b722502019c043008e008c031894100660f344d283c7135e10742af84730b06019c036cb6111fd019e28b8293067204e44cc84f880c700cc1e689a5135e1074272855f08e6160c14685f1137e070c41485650ad226e407d88fe806726bc0198941137e19a4632811f0ec205e2019c9af09ca26fc0198307038621b404c859d0d3e25f2026c459077d010e01180470abe11cc2c183cb0086107404b838b0326044431a80ad0cf219fc334865518de065c03980e9009a116421a84370bde17c4146828f0fc232fa026c38b09ca05f421b802e8087008c02389e9006621dc28b8043138a05dc20f83cb09ca160c026895701ce02bc41d404d8abe19b42d580cd0d72243430e87c9060e254a021c41f13d2157c2c18c8f0d7a0c1c336817712a603340784023808e157c01189e7009e13b44f4803300862624186861d0d6e070424481c5009e2624186861d0d6e18ec4f3887704ee086c648808307ba10142654043806621dc27b8043060e254c66b80c2808700cc43b831909ee13b42af861d0d6e070424481c50491008e01189bd008e26fc019886d0086250400684f7035e0a040bf80630afe071408f89a509122d6463f4043808e26fc019886d09d60c1c0e18099001a0c640c7403399b62932011c0470c6a19fc32a819701d2064c33c866918de01cc1c5841d0abe01ac31986b5022202b41e58033076a02dc01184ed08e6160c021806d149a1f8402686490bbe019a036c6350cfe19540cb80e9032619e43348c6f00e610742af806b015a0f2c01983b5016e008c5e885bf0b76170c35685dd0c62102463987e101ae049a021c0470c6a19fc32a819701d2064c33c866918de01cc1c5841d022202b41e5855f00660ed405b802309da11cc2c18043009a177c0368bd10b7e170c318840918e60f9c1f181270b5a17bc10b85a480db160c239841d07960e2c27681930222011c2af80330c6a19e433f80ad076a19543348c6f00e6065c0748043009a1b0c31986b5149a167a033c66918de0f2c2c1806c809b02dc011864b0b82102404283e707c616b42f78211000d011e2398583117a1c9c39188cb07960e2c2768355083a013402381930c6a02b401980b70cf219fc1da86690caa31bc0cb806b00e6036464c85cf0ba6177432585c10b6a02140f4822703920764033840900db31cc1f38127042616b2033c22703d2145c1338011035e2fb45e383951789011e45e804d00ce145c22c87fb034a011a033c8bd1196013422a88db00ce2304207806c80cf019c33786bc80db2374344800c80cf232c276838b0796)))) (q (q (ReplayFast.packedGroup 6 0x3c16c8049023606b401d8005002a008400e81a5003603fc024811b035a00ec16c8021098614b400281a5007a119413081370292004a00ec3a50725004e022805304a204fc27b8033173e2dd40b28baa801f012408d81ad007600f41f7846d0a590016024811b035a00ec2078005003e0162002c0490d4a06940028001907621040008846800b012401e811b035a00ec207852d01ba003c0d2801d0a7e2b4c162801307f200cc07f8297020e0c6c10480050d4a0144011834d001a035200ec6a5003a008e0118018803b00a4024811b035a00ec207852d0412001400f801c80670bf41f789f9011900760198049081e046c0d6803b01ba130c29686a5034a00f402880b9026e05241278251005a014c17b8069003a0d3c47940338092103c08d81ad0076130c296800f0d4a069401e84550166035401980b9061e04dc0a48251005900a6024811b035a00ec207852d0412001406e84c3001e1a940d2803d00a2007c09b81490172093c128805305ee056441d834d01660dfc01440538ade15dc2a182ce8027045c00940518286012601a8417082a00540014047807e00d2021c53d007312b4257803e806b007c23740338fde116443d401f80aa2b2c00f802e806314143b88acb00a900a60148bdc805f27fc00389f6805b00b45cf8bab02ce2f7a016c091175205bc5c4401d84760072014cb8117b5009e27f89d28047001c4f04017812a02aa004c8db01da2372003c031000e00044a98009002e012441d40178002013c003895313d2011c0188009064e262418682070d5e19a44ab4009800200c40038953008e008c0278017121a0a2c4f484ed0796157c4c4830d05a6081c35b86b50c7618441528b4f038a0f7c0bb8083043a13dc2524001806200240238001083a00a41e5821d062e009c64d8c6f023e11041498033109a06940014027871619bc013863b18e2057427b8a06805300c40048039062e087400083cb083a008c250804700520a4c220811f025e31bc337802718e2274c27b80c5084a281a014c029008e1074000855f0716008c0188009005a10b4074828709da0f2c00384a108e6160c017803313a61f84491850d051615b424d839716c203342b486790c6e19b431688670d4e31bc03b837b038e01cc65f4033806200240008047083a009c637811f088215242a188e1004500be0238001083a008c0188009094228140138c6f023e09bc2204029883a0004023855f0716008c0188009005a10b418b821d09da0f2c2398583094600a40178033038231c443384f70542281c0fd86b5040d00ce2af84730d6e18b4081828b124500a601184a30062002418b8001083a011c30c8567004e24144908c6f023e00a2016c317043a0e2c27683cb083a089c250855f08e6160c329864f038218ec638866910ce1a9c1ed84c509ee31bc0e281cb010601cc05b811f047e0214220870f0b7e0a242a482930c5617c4126849d005a128c2b38920805b13b41e5838b07b60edc502892d095100260188001071613b400382270046011c3af876312e2018c49983190012194c0e0863b10ce1a9c0e28083125a19144b740098002011c20e8031000e25c40138c6f023e008c3af82270ec6018c49983190716157c216802d0c7218ec31986b70012219a016c1af0069009e1c5855f0cde19b42d581c10ca21ae4433842d00130a8c0814001800e00c401180471282002424284810abe26fc00085ab0d721874186897d002f06bc2dc4001937e00e410e85890942157c00b897d061a187435a8611163e23fc1498049088220a408f812f193603f44d283c7018a00044dc84a31379005e10e85890942157c239832719ae23fc414828b1936269400b89b9094626f41408cc10001005e2b48c610cae20a420e850d00fa03d42228397194100260038941083a00c401180470abe11cc2c180090c9e194435a8027002e26fa013c4eb137d002620e855f08e6160c4df84eb0012122c33c86330d6a005e30e830d12fa0c9c0364009937e13ac18b841d0abe10b4074842b043a16243c5878f044e128423981c705460a8430e86b503f6158c00b83c7079a0f4400489a50b76000404489bd094626e4286849b06fa2da40a38040802f26fc275861d0d5e19a435a841d08e6160c217844a80130f3c1e885a2800f008c023855f000e120c00486af002e26fc183861c802f0024357864f0c6e008c0038485008e072c2418027051a00c4113855f079601444f4841d0d4e065c035842b07b602dc15183b90fc216bc2fb8bd1010a01d462240098046001c2428047038e120c0138031044e19a400483cb002e1ecc01989e9060e014401686cb0d6e048c09284210c7616941ed83df0b7e02dc0424033802e1ecc02380230062001c00483cb0cd212140e38483004e0a34113855f08e6160c20f89e90be2014421e84510d6e11dc09181250c7616941ed83df0b7e02dc5e84017808e008c018800700120f2c3348485038e120c013828d044e157c2398583083a1a8c63785f10246049421e843708ee005c21586530ca218ec35a86a700a202dc5e887e119510026146855f08e6160c4d7841d0be2121424189bf060e070c30e88290d6a19442158009098215a401988fe80130a342c183070c3a1ad4334842f17e1001e023828d0062008c250855f08e6160c00484b70086001c4d7841d0be2) (ReplayFast.packedGroup 5 0x4a02ec4cb0025016e0858012807700ec00940598226004a02acc490025014e255801280a313dc009403d895e004a019c4ad002500ae13b80128043103c009401d882e004a00cc7c90079004e0288155003a0064009802b00660082009c5c50025000e6598002805700ac4a74051805620dc2cc89e6803300ac00c403380562b2c4f3402b802600ac2e2895900560eec019841b02aa00742ac8335068a262c0498051119900ae00e803302aa15640158969159d00ae2e2802b07760cd4497402b8d4a007401980530ab217140048155128a0754259889f00562b3a029c00900f10146190839b0ad211c430b404b8242070c183828d096e12d4177862718c900ce0258051002a028c2e28807003a002456580328097012c19b80128097012c2e2884a8097007440387f7060e014c025809280a71bcc425404b803a3274025884a803b281c00e8acb123d0076503801d0b32212200ec2ab02aa281c352856b139e024c42489f307760c741e685c50b0603d42b4896d003a02c40264041834a0102028c1a50021000e6518149000500e600d80390082010e4268acb0b8a1ffc40488390836304c00a80431092209c27486a50ef2014441f8455080e1af434d866f0ce6134462a80bb074601c2021c83f189220e44228455104e010c0884051906601444188c13002a00243b8882b08aa100c4164051877620c42828591105e16743a18014801301442e2830d0696002400688ca80a301442ce81b480a30d2c006807a804b009445540338126212441b8033193901164a0893f182624ec2ab84eb0d4a24d449c86bd0b561ae4063861c80532344014804510f627dc5bf84ad095e012601f8040808b27dc4c780510d6e1ad435785d50c222ffc022895d00a627b2022c98f13ee0c3402886b50c2201240228916809327e418b88d1131e21ec028804913d9014e0e6830d04262c9c0cc83510b1d01464fb84f3061a156c30e40498d6e070400c80a11365011614582d301c627b2021c4a1003500f60d78002806701740494031800e264a016c1af0d66000a014c9f5004703944fb40218126116404e401d85220c9420f84f4802b20344088815071620642ac87f300be1fa400a821b0a1213dc02284df078e042200ac80d102220541c58819014600543bc400f801e00d200dc0050a790056408855908be204c4078af90cde19b42d581c10ca21ae405a881509d6122c33e82a30fe5004e4fa800713f9003e02180058062001402481a50001001600782570092046c0d6803b001e0b6401080dd0a5a15bc2bb8543002a00140d2803d003a006c07f8013049a132c01981070636007c09b802c8027)) (q (ReplayFast.packedGroup 4 0x640088000803304840268627006d003602b800b004e27dc27e8a05097225c407d80010242013400c832f0019006602b800b09fa281401380fb0032000200ac057005d002e0058011834a0042005c057002a002c1a481af00210056000800b00ae25c4004832f002a267200cc057133a25c4004801593ee0f2c026867318aa14d446e400b8002015c4b8800913ee0f2c090804d001a2674190800a801b015c3398c5512e2237400a888502962852005c00900ae27dc1e58971009a19cc62a866f024213a40058213110a00341758017002b06bc536400d851a2372005c73b0569002600489bf07760cd400489bf0b8a01142cc806f00020eec18e89b112f60054148841f08b215a4082861f0aaa185c01282a6801300241a5859d001a013a004c00900820002004c0190012304c45e80451366012c027400992fa00640228009114a0a344bb83bb063a11640054019803217144be402585a22582009c02b062e162402c82cd13f20874009805b00c1005600a859d159600042e288e3122a1a9448183cd009a19cc62a85351121005600f80548013002418380248027014402f805c8003004c609800080270054021859d0072004a016c02d002501866628012800b0014009400f801e004a00dc01b0025017e05f80128023145c008400d801a) (q (ReplayFast.packedGroup 3 0x401680010046000c0038005001600f401f800d0012007c0c3400981a200d2003c001007a001a001c0230006000400b8025002a128400880530cfa04540134003805200542ad8023004a000c0098311191e0022011c0010042002c01e8046800f000400580488003000401180070056000603f8000801b015c006402980ae00a2003c057000d005e02b80168057015c4ff402780ae265a012c0571301008e02b89f68033015c459401380ae21aa008c0571325000e00180010025002e019801a8003002c2ce8001001616742e2802e801b274c22b80288017015c01880228003015c4b8800b097612e44fb800d1246) (ReplayFast.packedGroup 1 0x3000200b2001c0030002006c002801d00750016000800e800700040d58003006a0084002801b000e034400f800d030d000e00c80010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19253 : (runProg 6 (evenMask 217) (s19253,get4 s19253 0) p19253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h43 h63 h64 h78 h87 h90 h108 h110 h112 h114 h124
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u107 := (R u43 Z2189 43)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19253 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4965 u63 63),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z5864 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2027,Z3505⟩,⟨⟨Z225,(R Z5186 u63 63),Z225,Z225⟩,⟨Z1223,Z6194,Z1223,Z1223⟩,Z2572,Z3783⟩,⟨⟨(R Z544 u107 107),Z5460,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1502,Z6456,Z1502,Z1502⟩,(R u53 Z2818 53),(R Z4166 u114 114)⟩,⟨⟨Z747,(R Z5607 u63 63),Z747,Z747⟩,⟨Z1706,Z7128,Z1706,Z1706⟩,(R u57 (R u53 Z3110 53) 57),(R Z4472 u102 102)⟩⟩,⟨⟨⟨Z35,(R (R Z4994 u102 102) u109 109),Z35,Z35⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5994,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,(R u57 Z2100 57),Z3593⟩,⟨⟨(R u87 Z321 87),(R (R Z5338 u90 90) u126 126),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1296,Z6248,Z1296,Z1296⟩,Z2666,Z3839⟩,⟨⟨Z615,(R Z5505 u63 63),Z615,Z615⟩,⟨Z1556,Z6546,Z1556,Z1556⟩,Z2897,(R (R Z4308 u90 90) u126 126)⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z5659 u102 102),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1815 u107 107),Z7259,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u64 (R (R (R Z3289 u48 48) u60 60) u63 63) 64),(R Z4548 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5035 u63 63) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,Z6064,Z1124,Z1124⟩,(R u43 Z2210 43),Z3684⟩,⟨⟨(R u68 Z365 68),(R (R Z5372 u63 63) u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1372,Z6318,Z1372,Z1372⟩,(R u53 Z2735 53),Z3889⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z5531 u63 63) u102 102),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u87 Z1594 87),(R Z6612 u108 108),(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u121 Z2932 121),(R Z4364 u126 126)⟩,⟨⟨(R u65 Z840 65),(R (R Z5709 u106 106) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),Z7491,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3376,(R (R Z4644 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5110,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1180 87),Z6134,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u112 Z2436 112),Z3726⟩,⟨⟨(R u65 Z418 65),Z5427,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1441 u90 90),Z6366,(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R u117 Z2752 117),(R Z4098 u114 114)⟩,⟨⟨Z711,(R Z5573 u114 114),Z711,Z711⟩,⟨(R u64 Z1624 64),Z6734,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u57 Z2956 57),(R Z4418 u63 63)⟩,⟨⟨(R Z942 u23 23),(R (R (R Z5778 u63 63) u106 106) u114 114),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1977,Z7745,Z1977,Z1977⟩,Z3467,(R (R Z4731 u63 63) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4977 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z5927,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2055 u48 48),Z3546⟩,⟨⟨(R Z253 u14 14),(R (R Z5315 u90 90) u102 102),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1235,Z6206,Z1235,Z1235⟩,Z2582,Z3791⟩,⟨⟨(R u4 Z555 4),(R Z5469 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,Z6466,Z1509,Z1509⟩,(R u117 (R u87 Z2836 87) 117),(R Z4186 u63 63)⟩,⟨⟨Z752,(R (R Z5616 u63 63) u106 106),Z752,Z752⟩,⟨Z1726,Z7178,Z1726,Z1726⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4508 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5001 u63 63) u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,Z6004,Z1082,Z1082⟩,Z2156,Z3613⟩,⟨⟨Z334,(R (R Z5342 u90 90) u106 106),Z334,Z334⟩,⟨Z1313,Z6270,Z1313,Z1313⟩,(R Z2691 u60 60),Z3861⟩,⟨⟨(R u78 Z627 78),(R Z5513 u109 109),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u87 Z1581 87),Z6562,(R u87 Z1581 87),(R u87 Z1581 87)⟩,Z2908,(R (R Z4312 u63 63) u90 90)⟩,⟨⟨(R u112 Z794 112),(R (R (R Z5666 u102 102) u106 106) u114 114),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u4 Z1822 4),Z7353,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3331,(R (R Z4560 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5052 u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,Z6080,Z1128,Z1128⟩,(R (R Z2268 u48 48) u60 60),Z3691⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5380 u90 90) u106 106) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1390,Z6326,Z1390,Z1390⟩,(R u117 Z2739 117),(R Z3970 u63 63)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z5541 u63 63),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1602,Z6632,Z1602,Z1602⟩,(R u121 Z2938 121),Z4372⟩,⟨⟨Z877,(R (R Z5731 u63 63) u109 109),Z877,Z877⟩,⟨(R u53 Z1874 53),Z7512,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3385,(R (R Z4686 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5125 u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1197,Z6144,Z1197,Z1197⟩,(R u112 (R u110 Z2484 110) 112),Z3733⟩,⟨⟨Z450,(R Z5433 u106 106),Z450,Z450⟩,⟨Z1469,Z6378,Z1469,Z1469⟩,(R u53 Z2756 53),(R Z4116 u126 126)⟩,⟨⟨Z718,(R Z5579 u126 126),Z718,Z718⟩,⟨Z1634,Z6840,Z1634,Z1634⟩,(R u57 (R u43 Z3015 43) 57),(R Z4430 u106 106)⟩,⟨⟨Z970,(R (R (R Z5788 u63 63) u106 106) u126 126),Z970,Z970⟩,⟨Z1995,Z7801,Z1995,Z1995⟩,Z3472,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4981 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1030 53),Z5966,(R u53 Z1030 53),(R u53 Z1030 53)⟩,(R u112 Z2065 112),Z3566⟩,⟨⟨(R Z277 u102 102),(R (R Z5325 u90 90) u126 126),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u57 Z1248 57),(R Z6214 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2620,Z3803⟩,⟨⟨(R u4 Z564 4),(R Z5483 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1518,Z6482,Z1518,Z1518⟩,(R u117 Z2846 117),(R Z4260 u90 90)⟩,⟨⟨Z756,(R Z5638 u114 114),Z756,Z756⟩,⟨(R (R Z1762 u106 106) u114 114),Z7196,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,Z3257,(R (R Z4512 u63 63) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5010 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z6018,Z1093,Z1093⟩,(R u43 Z2191 43),Z3629⟩,⟨⟨(R u4 Z341 4),(R (R Z5350 u90 90) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,Z6298,Z1349,Z1349⟩,(R Z2715 u114 114),Z3874⟩,⟨⟨(R Z651 u109 109),(R Z5519 u126 126),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1585,(R Z6582 u108 108),Z1585,Z1585⟩,(R u57 Z2914 57),(R Z4338 u109 109)⟩,⟨⟨(R u112 Z803 112),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u4 Z1833 4),Z7423,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3352,(R (R Z4586 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5075 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1163 87),Z6104,(R u87 Z1163 87),(R u87 Z1163 87)⟩,(R Z2320 u46 46),Z3710⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5396 u63 63) u90 90) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,Z6338,Z1394,Z1394⟩,(R u117 Z2743 117),Z4066⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z5549 u106 106) u126 126),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1611,Z6644,Z1611,Z1611⟩,(R u121 Z2944 121),(R Z4382 u106 106)⟩,⟨⟨Z887,(R Z5749 u63 63),Z887,Z887⟩,⟨(R u53 Z1891 53),Z7539,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z3413,Z4696⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5147 u63 63),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1207 u23 23),Z6162,(R Z1207 u23 23),(R Z1207 u23 23)⟩,Z2507,Z3739⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5441 u126 126),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1473,Z6410,Z1473,Z1473⟩,(R u53 Z2761 53),(R Z4128 u90 90)⟩,⟨⟨Z728,(R (R Z5586 u63 63) u126 126),Z728,Z728⟩,⟨Z1653,Z6951,Z1653,Z1653⟩,(R u121 Z3036 121),(R Z4446 u114 114)⟩,⟨⟨(R u4 Z982 4),(R (R Z5831 u63 63) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2005,Z3483,(R Z4938 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4989 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),Z5978,(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R Z2079 u102 102),Z3575⟩,⟨⟨(R Z304 u23 23),(R (R Z5330 u90 90) u106 106),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u121 Z1279 121),Z6234,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2639,Z3830⟩,⟨⟨(R u68 Z586 68),(R (R Z5498 u63 63) u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1540 78),Z6536,(R u78 Z1540 78),(R u78 Z1540 78)⟩,Z2865,(R Z4272 u90 90)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5648 u126 126),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u43 Z1782 43),Z7236,(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R Z3261 u128 128),(R Z4532 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5019 u106 106) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z6042,Z1114,Z1114⟩,(R u43 Z2196 43),Z3674⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5357 u90 90) u102 102) u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1359,Z6310,Z1359,Z1359⟩,(R u53 Z2728 53),Z3878⟩,⟨⟨(R u78 Z683 78),(R (R Z5524 u102 102) u109 109),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u87 Z1590 87),Z6602,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u57 Z2928 57),Z4353⟩,⟨⟨(R u1 Z817 1),(R (R Z5701 u63 63) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1838 4),Z7434,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3359,(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5096 u114 114),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1176 87),Z6118,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u43 Z2414 43),Z3719⟩,⟨⟨(R u1 Z392 1),(R (R Z5411 u63 63) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 Z1429 124),Z6354,(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u117 Z2748 117),Z4080⟩,⟨⟨Z707,(R Z5562 u109 109),Z707,Z707⟩,⟨Z1618,Z6664,Z1618,Z1618⟩,(R u57 Z2952 57),Z4406⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z5764 u106 106) u109 109),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1937,Z7640,Z1937,Z1937⟩,Z3425,(R Z4708 u63 63)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5166 u109 109) u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1213 87),Z6178,(R u87 Z1213 87),(R u87 Z1213 87)⟩,(R u57 (R u53 Z2525 53) 57),Z3775⟩,⟨⟨Z525,(R (R Z5446 u102 102) u109 109),Z525,Z525⟩,⟨Z1498,Z6428,Z1498,Z1498⟩,(R (R (R Z2805 u102 102) u114 114) u126 126),Z4138⟩,⟨⟨Z737,(R (R Z5592 u102 102) u114 114),Z737,Z737⟩,⟨(R Z1658 u128 128),Z7037,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z4462 u126 126)⟩,⟨⟨(R u4 Z990 4),(R (R Z5855 u114 114) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2021,Z3493,(R (R Z4950 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4966,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R Z5865 u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2028,Z3527⟩,⟨⟨Z228,(R Z5189 u63 63),Z228,Z228⟩,⟨Z1224,Z6196,Z1224,Z1224⟩,Z2573,Z3784⟩,⟨⟨Z546,(R Z5462 u126 126),Z546,Z546⟩,⟨Z1504,Z6460,Z1504,Z1504⟩,(R u117 Z2833 117),(R Z4182 u126 126)⟩,⟨⟨Z748,(R (R Z5609 u106 106) u109 109),Z748,Z748⟩,⟨Z1712,Z7134,Z1712,Z1712⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4476 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4996 u102 102) u114 114),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5998,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,(R u57 Z2102 57),Z3594⟩,⟨⟨Z322,(R (R Z5339 u63 63) u90 90),Z322,Z322⟩,⟨Z1305,Z6254,Z1305,Z1305⟩,Z2667,Z3840⟩,⟨⟨Z618,(R (R Z5508 u63 63) u126 126),Z618,Z618⟩,⟨Z1559,Z6548,Z1559,Z1559⟩,Z2904,(R (R Z4309 u63 63) u90 90)⟩,⟨⟨(R u78 Z787 78),(R (R Z5661 u102 102) u126 126),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1816 u107 107),Z7281,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3317,(R Z4550 u63 63)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5042 u114 114),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1125,Z6070,Z1125,Z1125⟩,(R u43 Z2212 43),Z3686⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1373,Z6320,Z1373,Z1373⟩,(R u53 Z2736 53),Z3890⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z5537,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u87 Z1596 87),Z6618,(R u87 Z1596 87),(R u87 Z1596 87)⟩,(R u121 Z2934 121),(R Z4366 u63 63)⟩,⟨⟨(R u65 Z845 65),(R (R Z5715 u106 106) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),Z7493,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3380,(R (R Z4648 u63 63) u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5113 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1181 87),Z6136,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u112 Z2437 112),Z3727⟩,⟨⟨(R u65 Z424 65),(R Z5429 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z6368,Z1447,Z1447⟩,Z2753,Z4104⟩,⟨⟨Z713,(R (R Z5575 u114 114) u126 126),Z713,Z713⟩,⟨(R u64 Z1625 64),Z6742,(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2999,(R Z4419 u63 63)⟩,⟨⟨Z958,(R (R Z5782 u63 63) u106 106),Z958,Z958⟩,⟨Z1982,(R Z7760 u108 108),Z1982,Z1982⟩,Z3469,(R (R Z4732 u63 63) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4978 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),Z5954,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2056 u48 48),Z3547⟩,⟨⟨(R Z254 u14 14),(R (R Z5317 u90 90) u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1239 57),Z6208,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2585,Z3795⟩,⟨⟨(R u4 Z557 4),(R (R Z5471 u106 106) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1511,Z6470,Z1511,Z1511⟩,(R u117 Z2843 117),(R Z4187 u63 63)⟩,⟨⟨Z753,(R Z5628 u109 109),Z753,Z753⟩,⟨Z1729,Z7180,Z1729,Z1729⟩,(R u64 Z3171 64),(R (R Z4509 u63 63) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5002 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1084,Z6006,Z1084,Z1084⟩,(R Z2157 u46 46),Z3620⟩,⟨⟨(R u4 Z335 4),(R (R Z5344 u90 90) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1341,Z6286,Z1341,Z1341⟩,(R u124 Z2697 124),Z3866⟩,⟨⟨(R u78 Z628 78),(R Z5515 u114 114),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1582,Z6570,Z1582,Z1582⟩,(R Z2909 u128 128),Z4318⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z5668 u102 102) u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u4 Z1825 4),Z7359,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3337,(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5053 u63 63),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u87 Z1157 87),(R Z6082 u108 108),(R u87 Z1157 87),(R u87 Z1157 87)⟩,(R Z2316 u46 46),Z3692⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5381 u63 63) u90 90) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1391,Z6328,Z1391,Z1391⟩,(R u117 Z2740 117),Z4050⟩,⟨⟨(R u78 Z695 78),(R (R Z5543 u106 106) u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1606,(R Z6634 u108 108),Z1606,Z1606⟩,(R u121 Z2939 121),(R Z4376 u102 102)⟩,⟨⟨Z879,(R (R Z5742 u63 63) u114 114),Z879,Z879⟩,⟨(R u53 Z1879 53),Z7523,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3386,(R (R Z4688 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5126 u63 63),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1203 u23 23),Z6146,(R Z1203 u23 23),(R Z1203 u23 23)⟩,(R u112 Z2489 112),Z3735⟩,⟨⟨Z456,(R Z5435 u109 109),Z456,Z456⟩,⟨Z1470,(R Z6382 u108 108),Z1470,Z1470⟩,(R u53 Z2758 53),(R Z4118 u63 63)⟩,⟨⟨Z721,(R Z5580 u63 63),Z721,Z721⟩,⟨Z1637,Z6911,Z1637,Z1637⟩,(R u124 (R u121 Z3026 121) 124),(R Z4432 u106 106)⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5826 u109 109) u114 114) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1998,Z7806,Z1998,Z1998⟩,Z3473,(R Z4915 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4983 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z5970,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2066,Z3568⟩,⟨⟨Z290,(R (R Z5326 u63 63) u90 90),Z290,Z290⟩,⟨(R u121 Z1274 121),Z6222,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2622,Z3806⟩,⟨⟨(R u68 Z574 68),(R Z5484 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1528,Z6484,Z1528,Z1528⟩,(R u117 (R u87 Z2847 87) 117),(R Z4262 u90 90)⟩,⟨⟨Z758,(R (R Z5642 u63 63) u114 114),Z758,Z758⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),Z7204,(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,(R Z3258 u128 128),(R Z4514 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5011 u63 63),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,Z6022,Z1098,Z1098⟩,(R u43 Z2193 43),Z3641⟩,⟨⟨(R u4 Z345 4),(R (R Z5351 u63 63) u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1352,Z6300,Z1352,Z1352⟩,(R u53 Z2722 53),Z3875⟩,⟨⟨(R u78 Z680 78),(R Z5520 u63 63),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u87 Z1587 87),(R Z6584 u108 108),(R u87 Z1587 87),(R u87 Z1587 87)⟩,(R u57 Z2917 57),(R Z4340 u109 109)⟩,⟨⟨(R u112 Z804 112),(R (R (R Z5686 u63 63) u102 102) u109 109),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u4 Z1834 4),Z7424,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z3353,(R (R Z4587 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5086 u90 90) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1164 87),Z6110,(R u87 Z1164 87),(R u87 Z1164 87)⟩,Z2321,Z3712⟩,⟨⟨Z384,(R (R Z5404 u90 90) u114 114),Z384,Z384⟩,⟨Z1395,Z6340,Z1395,Z1395⟩,(R u117 Z2744 117),Z4070⟩,⟨⟨(R u78 Z699 78),(R (R Z5550 u63 63) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u64 Z1613 64),Z6646,(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R u121 Z2945 121),(R Z4390 u109 109)⟩,⟨⟨(R Z911 u90 90),(R (R Z5752 u63 63) u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u117 Z1909 117),Z7544,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3417,(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5149 u106 106) u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1208,Z6170,Z1208,Z1208⟩,(R u57 (R u53 Z2512 53) 57),Z3741⟩,⟨⟨Z493,(R Z5442 u63 63),Z493,Z493⟩,⟨Z1495,Z6418,Z1495,Z1495⟩,(R u53 Z2762 53),Z4130⟩,⟨⟨Z731,(R Z5587 u102 102),Z731,Z731⟩,⟨(R Z1655 u128 128),Z6976,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z3038 121),(R Z4448 u114 114)⟩,⟨⟨(R u4 Z986 4),(R (R Z5833 u109 109) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2007,Z3488,(R Z4939 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4990 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5982,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,(R u57 (R u43 Z2086 43) 57),Z3579⟩,⟨⟨(R Z306 u23 23),(R (R Z5332 u90 90) u109 109),(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u121 Z1280 121),Z6236,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2660,Z3833⟩,⟨⟨(R u68 Z589 68),Z5499,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1548 u90 90) u126 126),Z6538,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,(R u64 Z2876 64),(R (R Z4282 u90 90) u109 109)⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R Z5649 u63 63),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1788,Z7238,Z1788,Z1788⟩,Z3263,Z4536⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5020 u63 63) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,Z6044,Z1116,Z1116⟩,(R u43 Z2198 43),Z3675⟩,⟨⟨(R u4 Z352 4),(R (R Z5359 u90 90) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1364,Z6312,Z1364,Z1364⟩,(R u53 Z2729 53),Z3879⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z5526 u102 102) u114 114),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1591,Z6606,Z1591,Z1591⟩,(R u57 Z2929 57),Z4355⟩,⟨⟨(R u1 Z823 1),(R (R Z5703 u102 102) u126 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1848 68),Z7441,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3372,(R Z4634 u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5102,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1177 87),Z6122,(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2416,Z3721⟩,⟨⟨(R u1 Z396 1),(R (R Z5414 u63 63) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u124 Z1430 124),Z6356,(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u117 Z2749 117),(R Z4082 u106 106)⟩,⟨⟨Z708,(R (R Z5564 u109 109) u126 126),Z708,Z708⟩,⟨(R u64 Z1619 64),(R Z6678 u108 108),(R u64 Z1619 64),(R u64 Z1619 64)⟩,(R u57 Z2953 57),(R Z4414 u126 126)⟩,⟨⟨Z917,(R (R (R Z5766 u106 106) u109 109) u126 126),Z917,Z917⟩,⟨(R Z1945 u46 46),Z7733,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3427,(R Z4718 u63 63)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5171 u63 63) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1216 87),Z6182,(R u87 Z1216 87),(R u87 Z1216 87)⟩,(R u121 (R u117 Z2544 117) 121),Z3778⟩,⟨⟨Z531,(R (R Z5448 u102 102) u114 114),Z531,Z531⟩,⟨Z1499,(R Z6430 u108 108),Z1499,Z1499⟩,Z2806,Z4140⟩,⟨⟨Z739,(R (R Z5596 u102 102) u126 126),Z739,Z739⟩,⟨Z1680,Z7076,Z1680,Z1680⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z4464 u126 126)⟩,⟨⟨(R u68 Z999 68),(R (R Z5856 u63 63) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2024,Z3498,(R (R Z4951 u63 63) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4971 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),(R (R Z5868 u63 63) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2030,Z3530⟩,⟨⟨(R Z249 u14 14),(R (R Z5192 u63 63) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1228,Z6202,Z1228,Z1228⟩,Z2576,Z3786⟩,⟨⟨(R u4 Z548 4),(R Z5463 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1505,Z6462,Z1505,Z1505⟩,(R u117 Z2834 117),(R Z4184 u126 126)⟩,⟨⟨Z749,(R Z5613 u106 106),Z749,Z749⟩,⟨Z1718,Z7142,Z1718,Z1718⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4484 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4998 u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z6000,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2140,Z3595⟩,⟨⟨(R u87 Z327 87),(R (R Z5340 u90 90) u102 102),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1310,Z6258,Z1310,Z1310⟩,Z2669,Z3841⟩,⟨⟨Z619,(R Z5509 u102 102),Z619,Z619⟩,⟨Z1565,(R Z6550 u108 108),Z1565,Z1565⟩,(R Z2906 u128 128),(R (R Z4310 u63 63) u90 90)⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R (R Z5662 u63 63) u102 102),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R Z1817 u107 107),Z7297,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3321,(R Z4552 u63 63)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z5045 u114 114) u126 126),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1126,Z6074,Z1126,Z1126⟩,(R u43 Z2215 43),Z3689⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1375,Z6322,Z1375,Z1375⟩,(R u117 Z2737 117),Z3891⟩,⟨⟨(R u78 Z692 78),Z5538,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u87 Z1597 87),Z6622,(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u121 Z2935 121),(R Z4368 u63 63)⟩,⟨⟨Z864,(R (R Z5716 u63 63) u106 106),Z864,Z864⟩,⟨(R Z1865 u108 108),Z7504,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3382,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5114 u63 63),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,Z6138,Z1182,Z1182⟩,(R (R Z2453 u107 107) u109 109),Z3729⟩,⟨⟨Z436,(R Z5430 u63 63),Z436,Z436⟩,⟨Z1450,Z6370,Z1450,Z1450⟩,(R u53 Z2754 53),Z4108⟩,⟨⟨Z716,(R (R Z5576 u63 63) u114 114),Z716,Z716⟩,⟨(R u64 Z1626 64),Z6796,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u57 (R u43 Z3013 43) 57),(R Z4420 u63 63)⟩,⟨⟨(R u87 Z961 87),(R (R Z5784 u106 106) u126 126),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1984,Z7773,Z1984,Z1984⟩,Z3470,(R Z4905 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4979 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),Z5958,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u112 Z2061 112),Z3550⟩,⟨⟨(R u78 Z262 78),(R (R Z5319 u90 90) u109 109),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1242 57),Z6210,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2613,Z3800⟩,⟨⟨(R u4 Z560 4),(R (R Z5472 u63 63) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1513,(R Z6474 u108 108),Z1513,Z1513⟩,(R u117 Z2844 117),(R Z4188 u63 63)⟩,⟨⟨Z754,(R (R Z5630 u109 109) u126 126),Z754,Z754⟩,⟨Z1734,Z7182,Z1734,Z1734⟩,(R u64 Z3173 64),(R (R Z4510 u63 63) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5004 u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,Z6008,Z1088,Z1088⟩,(R Z2161 u46 46),Z3621⟩,⟨⟨(R u4 Z339 4),(R (R Z5346 u90 90) u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1346,Z6294,Z1346,Z1346⟩,(R u124 Z2709 124),Z3868⟩,⟨⟨(R u78 Z631 78),Z5516,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1583,Z6578,Z1583,Z1583⟩,(R Z2910 u128 128),Z4320⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R (R Z5670 u102 102) u106 106) u126 126),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u4 Z1827 4),Z7401,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3341,(R (R Z4582 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5056 u63 63) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1160 87),(R Z6084 u108 108),(R u87 Z1160 87),(R u87 Z1160 87)⟩,(R Z2318 u46 46),Z3696⟩,⟨⟨(R u68 Z377 68),(R (R Z5393 u90 90) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1392,(R Z6330 u108 108),Z1392,Z1392⟩,(R u117 Z2741 117),(R Z4058 u90 90)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5546 u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1609,(R Z6636 u108 108),Z1609,Z1609⟩,(R u121 Z2942 121),Z4378⟩,⟨⟨Z882,(R Z5746 u63 63),Z882,Z882⟩,⟨(R u53 Z1885 53),Z7525,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3390,(R (R Z4690 u63 63) u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5137 u63 63) u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1204 u23 23),Z6148,(R Z1204 u23 23),(R Z1204 u23 23)⟩,(R u112 (R u110 Z2495 110) 112),Z3737⟩,⟨⟨(R Z461 u14 14),(R Z5437 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1471,Z6394,Z1471,Z1471⟩,(R u53 Z2759 53),(R Z4120 u63 63)⟩,⟨⟨Z722,(R Z5582 u126 126),Z722,Z722⟩,⟨Z1643,Z6934,Z1643,Z1643⟩,(R u124 (R u121 Z3027 121) 124),(R Z4438 u109 109)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5827 u63 63) u109 109) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2001,(R Z7810 u108 108),Z2001,Z2001⟩,Z3477,(R Z4919 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4985 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1033 53),Z5972,(R u53 Z1033 53),(R u53 Z1033 53)⟩,(R u112 Z2073 112),Z3570⟩,⟨⟨(R Z302 u23 23),(R Z5327 u90 90),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u121 Z1276 121),Z6224,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2623,Z3808⟩,⟨⟨(R u68 Z577 68),(R (R Z5486 u109 109) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1529 78),Z6502,(R u78 Z1529 78),(R u78 Z1529 78)⟩,(R u117 (R u87 Z2848 87) 117),(R Z4264 u90 90)⟩,⟨⟨Z766,(R Z5645 u126 126),Z766,Z766⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),Z7205,(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩,(R Z3259 u128 128),(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5013 u106 106) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z6034,Z1101,Z1101⟩,(R u43 Z2194 43),Z3642⟩,⟨⟨(R u4 Z346 4),(R (R Z5352 u90 90) u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1355,Z6302,Z1355,Z1355⟩,(R u53 Z2724 53),Z3876⟩,⟨⟨(R u78 Z681 78),(R Z5521 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u87 Z1588 87),Z6592,(R u87 Z1588 87),(R u87 Z1588 87)⟩,(R u57 Z2918 57),(R Z4346 u114 114)⟩,⟨⟨Z811,(R (R (R Z5697 u63 63) u102 102) u114 114),Z811,Z811⟩,⟨(R u4 Z1836 4),Z7428,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3355,(R (R Z4588 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5087 u63 63) u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1169 87),Z6112,(R u87 Z1169 87),(R u87 Z1169 87)⟩,Z2401,Z3713⟩,⟨⟨Z387,(R (R (R Z5407 u63 63) u90 90) u114 114),Z387,Z387⟩,⟨Z1426,Z6342,Z1426,Z1426⟩,(R u117 Z2745 117),Z4072⟩,⟨⟨Z705,(R (R Z5560 u109 109) u114 114),Z705,Z705⟩,⟨(R u64 Z1615 64),(R Z6654 u108 108),(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z2946,(R Z4392 u109 109)⟩,⟨⟨(R Z913 u114 114),(R (R (R Z5762 u106 106) u109 109) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u117 Z1913 117),(R Z7559 u108 108),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z3422,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z5155 u106 106) u126 126),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1210 87),Z6174,(R u87 Z1210 87),(R u87 Z1210 87)⟩,(R u57 (R u53 Z2518 53) 57),Z3756⟩,⟨⟨(R u43 Z512 43),(R Z5443 u102 102),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1496,Z6422,Z1496,Z1496⟩,(R u53 Z2763 53),Z4134⟩,⟨⟨Z733,(R (R Z5588 u102 102) u106 106),Z733,Z733⟩,⟨(R Z1656 u128 128),Z6998,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 Z3040 121),Z4452⟩,⟨⟨(R u4 Z987 4),(R (R Z5834 u63 63) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2010,Z3489,(R (R Z4940 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4991 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z5984,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u57 Z2089 57),Z3589⟩,⟨⟨(R u87 Z315 87),(R (R Z5334 u90 90) u114 114),(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1293,Z6242,Z1293,Z1293⟩,Z2661,Z3835⟩,⟨⟨(R Z595 u108 108),(R Z5502 u63 63),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1553,Z6542,Z1553,Z1553⟩,(R u64 Z2877 64),(R Z4300 u90 90)⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5652 u63 63) u126 126),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1803,Z7248,Z1803,Z1803⟩,(R u64 Z3279 64),Z4538⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5032 u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,Z6054,Z1119,Z1119⟩,(R u43 Z2206 43),Z3677⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5362 u63 63) u90 90) u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1367,Z6314,Z1367,Z1367⟩,(R u53 Z2731 53),Z3881⟩,⟨⟨(R u78 Z686 78),(R Z5528 u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1592,Z6608,Z1592,Z1592⟩,(R u121 Z2930 121),Z4356⟩,⟨⟨(R u1 Z825 1),(R (R Z5704 u63 63) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1851 68),Z7444,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3373,(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5107 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1178 87),Z6124,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u43 Z2419 43),Z3722⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5417 u63 63) u90 90) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u124 Z1438 124),Z6362,(R u124 Z1438 124),(R u124 Z1438 124)⟩,(R u117 Z2750 117),(R Z4084 u106 106)⟩,⟨⟨Z709,(R (R Z5565 u63 63) u109 109),Z709,Z709⟩,⟨(R u64 Z1621 64),(R Z6680 u108 108),(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R u57 Z2954 57),(R Z4416 u126 126)⟩,⟨⟨Z926,(R (R (R Z5767 u63 63) u106 106) u109 109),Z926,Z926⟩,⟨(R Z1948 u46 46),(R Z7736 u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3441,(R Z4720 u63 63)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5182 u63 63) u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1217 87),Z6186,(R u87 Z1217 87),(R u87 Z1217 87)⟩,(R u121 (R u117 Z2550 117) 121),Z3780⟩,⟨⟨Z540,(R (R Z5452 u102 102) u126 126),Z540,Z540⟩,⟨Z1500,Z6438,Z1500,Z1500⟩,(R u53 Z2807 53),(R Z4150 u106 106)⟩,⟨⟨Z745,(R (R Z5597 u63 63) u102 102),Z745,Z745⟩,⟨(R u65 Z1689 65),Z7087,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z4466 u63 63)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5859 u63 63) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2025,Z3500,Z4962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4975,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R (R Z5871 u63 63) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2033,Z3531⟩,⟨⟨(R Z250 u14 14),(R Z5314 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1234,Z6204,Z1234,Z1234⟩,Z2581,Z3789⟩,⟨⟨(R u4 Z551 4),(R (R Z5465 u106 106) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1507,Z6464,Z1507,Z1507⟩,(R u117 Z2835 117),(R Z4185 u63 63)⟩,⟨⟨Z751,(R (R Z5615 u106 106) u126 126),Z751,Z751⟩,⟨Z1720,Z7177,Z1720,Z1720⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4506 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5000 u102 102) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z6002,Z1076,Z1076⟩,Z2151,Z3596⟩,⟨⟨Z329,(R Z5341 u90 90),Z329,Z329⟩,⟨Z1311,Z6262,Z1311,Z1311⟩,Z2670,Z3854⟩,⟨⟨(R Z620 u14 14),(R Z5511 u106 106),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1580,(R Z6552 u108 108),Z1580,Z1580⟩,(R Z2907 u128 128),(R (R Z4311 u63 63) u90 90)⟩,⟨⟨(R u112 Z793 112),(R (R (R Z5664 u102 102) u106 106) u109 109),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1818,Z7343,Z1818,Z1818⟩,Z3323,(R (R Z4558 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5046 u63 63) u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1127,Z6078,Z1127,Z1127⟩,(R u43 Z2246 43),Z3690⟩,⟨⟨(R u68 Z371 68),(R (R Z5378 u90 90) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1388,Z6324,Z1388,Z1388⟩,(R u117 Z2738 117),(R Z3967 u126 126)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5540 u126 126),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u87 Z1599 87),Z6630,(R u87 Z1599 87),(R u87 Z1599 87)⟩,(R u121 Z2936 121),Z4370⟩,⟨⟨Z873,(R (R Z5730 u109 109) u126 126),Z873,Z873⟩,⟨Z1871,Z7510,Z1871,Z1871⟩,Z3384,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5115 u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1195,Z6140,Z1195,Z1195⟩,(R u112 (R u110 Z2482 110) 112),Z3732⟩,⟨⟨Z440,(R Z5431 u102 102),Z440,Z440⟩,⟨Z1452,Z6372,Z1452,Z1452⟩,(R u53 Z2755 53),(R Z4114 u126 126)⟩,⟨⟨Z717,Z5577,Z717,Z717⟩,⟨Z1633,Z6798,Z1633,Z1633⟩,(R u57 Z3014 57),Z4428⟩,⟨⟨Z967,(R (R Z5785 u63 63) u106 106),Z967,Z967⟩,⟨Z1985,(R Z7788 u108 108),Z1985,Z1985⟩,Z3471,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4980,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5962,Z1023,Z1023⟩,(R u112 Z2064 112),Z3563⟩,⟨⟨(R u78 Z268 78),(R Z5323 u90 90),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1244 57),Z6212,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2618,Z3801⟩,⟨⟨(R u4 Z561 4),(R (R Z5482 u109 109) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1515,(R Z6476 u108 108),Z1515,Z1515⟩,(R u117 (R u87 Z2845 87) 117),(R Z4258 u90 90)⟩,⟨⟨Z755,(R (R Z5631 u63 63) u109 109),Z755,Z755⟩,⟨(R (R Z1761 u102 102) u114 114),Z7192,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R Z3183 u46 46),(R (R Z4511 u63 63) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5008,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R Z6010 u108 108),Z1090,Z1090⟩,(R u43 Z2190 43),Z3627⟩,⟨⟨(R u4 Z340 4),(R Z5347 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1348,Z6296,Z1348,Z1348⟩,(R u124 Z2710 124),Z3873⟩,⟨⟨(R u78 Z633 78),Z5517,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u87 Z1584 87),Z6580,(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R Z2911 u128 128),(R Z4324 u102 102)⟩,⟨⟨(R u112 (R u78 Z800 78) 112),(R (R (R Z5671 u63 63) u102 102) u106 106),(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨(R u4 Z1831 4),Z7403,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3351,(R (R Z4585 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5074 u90 90),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u87 Z1161 87),Z6102,(R u87 Z1161 87),(R u87 Z1161 87)⟩,(R Z2319 u46 46),Z3707⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5395 u90 90) u109 109) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1393,(R Z6332 u108 108),Z1393,Z1393⟩,(R u117 Z2742 117),Z4062⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z5547 u106 106),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u64 Z1610 64),Z6642,(R u64 Z1610 64),(R u64 Z1610 64)⟩,(R u121 Z2943 121),Z4380⟩,⟨⟨Z885,(R Z5748 u126 126),Z885,Z885⟩,⟨(R u53 Z1888 53),Z7531,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z3412,(R (R Z4692 u63 63) u114 114)⟩⟩,⟨⟨⟨Z175,(R Z5142 u114 114),Z175,Z175⟩,⟨(R Z1205 u23 23),(R Z6150 u108 108),(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R (R u112 (R Z2505 u108 108) 112) u128 128),Z3738⟩,⟨⟨(R Z462 u14 14),Z5439,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1472,Z6404,Z1472,Z1472⟩,(R u53 Z2760 53),(R Z4126 u90 90)⟩,⟨⟨Z724,(R Z5583 u63 63),Z724,Z724⟩,⟨Z1649,Z6940,Z1649,Z1649⟩,(R u124 (R u121 Z3029 121) 124),(R Z4440 u109 109)⟩,⟨⟨(R u4 Z980 4),(R (R Z5830 u109 109) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2003,Z3481,(R Z4920 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4987,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1041 53),Z5974,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u112 Z2076 112),Z3574⟩,⟨⟨Z303,(R (R Z5328 u90 90) u102 102),Z303,Z303⟩,⟨(R u121 Z1277 121),Z6226,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2634,Z3823⟩,⟨⟨(R u68 Z580 68),(R (R Z5487 u63 63) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1534 78),Z6534,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2859,(R Z4270 u90 90)⟩,⟨⟨(R Z779 u14 14),(R Z5646 u63 63),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1765,Z7232,Z1765,Z1765⟩,(R Z3260 u128 128),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5017 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,Z6038,Z1113,Z1113⟩,(R u43 Z2195 43),Z3671⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5353 u90 90) u102 102) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1358,Z6304,Z1358,Z1358⟩,(R u53 Z2725 53),Z3877⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5522 u102 102) u106 106),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1589,Z6594,Z1589,Z1589⟩,(R u57 Z2927 57),Z4352⟩,⟨⟨(R u1 Z814 1),(R Z5698 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),Z7431,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3357,(R (R Z4626 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5094 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1172 87),Z6114,(R u87 Z1172 87),(R u87 Z1172 87)⟩,(R u43 Z2412 43),Z3718⟩,⟨⟨(R u1 Z389 1),(R (R Z5410 u90 90) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 Z1427 124),Z6350,(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R u117 Z2747 117),(R Z4076 u102 102)⟩,⟨⟨Z706,(R Z5561 u109 109),Z706,Z706⟩,⟨(R u64 Z1616 64),(R Z6656 u108 108),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u57 Z2951 57),(R Z4400 u114 114)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5763 u106 106) u109 109),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R (R Z1919 u102 102) u109 109),Z7633,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3424,(R Z4706 u63 63)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5156 u63 63) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1212 87),Z6176,(R u87 Z1212 87),(R u87 Z1212 87)⟩,(R u57 (R u53 Z2524 53) 57),Z3763⟩,⟨⟨Z514,(R (R Z5444 u102 102) u106 106),Z514,Z514⟩,⟨Z1497,Z6426,Z1497,Z1497⟩,(R u117 Z2783 117),Z4136⟩,⟨⟨Z734,(R (R Z5590 u102 102) u109 109),Z734,Z734⟩,⟨(R Z1657 u128 128),Z7003,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128),Z4454⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5837 u63 63) u109 109) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2012,Z3491,(R Z4948 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4992 u102 102) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5990,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,(R u57 (R u43 Z2095 43) 57),Z3591⟩,⟨⟨(R u87 Z317 87),(R Z5336 u90 90),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1294,Z6246,Z1294,Z1294⟩,Z2665,Z3837⟩,⟨⟨Z599,(R Z5504 u126 126),Z599,Z599⟩,⟨Z1554,Z6544,Z1554,Z1554⟩,(R u64 Z2879 64),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R Z783 u48 48),(R (R Z5653 u102 102) u106 106),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1814,Z7254,Z1814,Z1814⟩,(R u64 (R (R (R Z3285 u48 48) u60 60) u63 63) 64),Z4540⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5034 u109 109) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,Z6062,Z1123,Z1123⟩,(R u43 Z2207 43),Z3682⟩,⟨⟨(R u68 Z361 68),(R (R Z5371 u90 90) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1369,Z6316,Z1369,Z1369⟩,(R u53 Z2732 53),Z3887⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5530 u102 102) u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u87 Z1593 87),(R Z6610 u108 108),(R u87 Z1593 87),(R u87 Z1593 87)⟩,(R u121 Z2931 121),(R Z4362 u126 126)⟩,⟨⟨Z833,(R (R (R Z5707 u63 63) u102 102) u126 126),Z833,Z833⟩,⟨(R u68 Z1854 68),Z7455,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3375,(R (R Z4642 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5109 u114 114),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1179 87),Z6130,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u112 Z2435 112),Z3724⟩,⟨⟨(R u65 Z415 65),(R Z5423 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 Z1439 124),Z6364,(R u124 Z1439 124),(R u124 Z1439 124)⟩,(R u117 Z2751 117),(R Z4092 u109 109)⟩,⟨⟨Z710,(R Z5572 u114 114),Z710,Z710⟩,⟨(R u64 Z1622 64),Z6733,(R u64 Z1622 64),(R u64 Z1622 64)⟩,(R u57 Z2955 57),(R Z4417 u63 63)⟩,⟨⟨(R Z938 u23 23),(R (R (R Z5777 u106 106) u114 114) u126 126),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1949 u46 46),Z7738,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3446,(R (R Z4730 u63 63) u126 126)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5185 u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1218 87),Z6188,(R u87 Z1218 87),(R u87 Z1218 87)⟩,(R u121 (R u117 Z2551 117) 121),Z3782⟩,⟨⟨(R Z541 u107 107),(R (R Z5453 u63 63) u102 102),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1501,Z6454,Z1501,Z1501⟩,(R u53 Z2809 53),(R Z4158 u109 109)⟩,⟨⟨Z746,(R Z5606 u126 126),Z746,Z746⟩,⟨(R u65 Z1700 65),Z7093,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3105,(R Z4468 u63 63)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5862 u63 63) u114 114) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2026,Z3501,(R Z4964 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19253 ok19253)
