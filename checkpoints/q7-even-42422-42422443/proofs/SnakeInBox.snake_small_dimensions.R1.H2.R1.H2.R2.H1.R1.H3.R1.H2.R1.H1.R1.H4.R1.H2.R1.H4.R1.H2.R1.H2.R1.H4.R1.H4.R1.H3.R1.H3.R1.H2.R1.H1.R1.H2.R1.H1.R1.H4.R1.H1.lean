import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s43662 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544902529086) (lf 936836689732173856) (lf 90117)) (node (lf 34636831121435) (lf 100063611633671) (lf 34636831121435) (lf 34636831121435)) (node (lf 9076653869361651925142) (lf 119858981978166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 137999447474208) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 1253511) (lf 3326245) (lf 972880879913992252) (lf 1253511)) (node (lf 99517413531813) (lf 116556286296071) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911309487) (lf 119861129461846) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 972880880249536572) (lf 1859683) (lf 1859683))) (node (node (lf 3288604689) (lf 3211609) (lf 3288604689) (lf 3288604689)) (node (lf 6862972516324592599178) (lf 9298077834343338311710) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 1135023662652391508) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 666610816484802574) (lf 614443) (lf 614443))) (node (node (lf 1677910037) (lf 3506559) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 8486322024702932336686) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1044959917650018318) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 7969840197942238478356) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335429) (lf 3416479) (lf 7969840206738331500580) (lf 1335429)) (node (lf 52231030431767) (lf 14362402902) (lf 52231030431767) (lf 52231030431767)) (node (lf 101717040857240) (lf 9371927874227233570870) (lf 101717040857240) (lf 101717040857240)) (node (lf 1794139) (lf 140752723410980) (lf 1794139) (lf 1794139))) (node (node (lf 1812045835) (lf 3309873) (lf 1044953867785846872) (lf 1812045835)) (node (lf 96218610196643) (lf 1035947770123173978) (lf 96218610196643) (lf 96218610196643)) (node (lf 4765294659) (lf 16912449632) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 1044959920871243838) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (node (lf 103915728511117) (lf 95669054717996) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 8486529214475047567450) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 7674566188674247294990) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877013) (lf 810742494416699399) (lf 14563877013) (lf 14563877013)) (node (lf 33538930286613) (lf 981880382721572910) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369429) (lf 124804502634516) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549845) (lf 8560009908611962896406) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 303109) (lf 3211535) (lf 8560136018197622521894) (lf 303109)) (node (lf 855771900802154638) (lf 1106040) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9224227824150620029082) (lf 139650460008506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389353557) (lf 1022425978875985968) (lf 8389353557) (lf 8389353557))) (node (node (lf 9887797121270128132100) (lf 3391803) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825541159) (lf 125353252028516) (lf 3825541159) (lf 3825541159)) (node (lf 117111747289283) (lf 8486457149184428113996) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 138002668699728) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 83418980840614172431630340) (lf 3309929) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34637770711055) (lf 119858310889516) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 1022401787203895308) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709713) (lf 1153025967741452302) (lf 15906709713) (lf 15906709713))) (node (node (lf 14698143899) (lf 11677319175) (lf 14698143899) (lf 14698143899)) (node (lf 103915996881045) (lf 125356405981236) (lf 103915996881045) (lf 103915996881045)) (node (lf 972894631594852500) (lf 124804636852246) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783975) (lf 1153040261929697302) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 204807) (lf 3326231) (lf 7969840217733447778360) (lf 204807)) (node (lf 11476967587) (lf 112159112495180) (lf 11476967587) (lf 11476967587)) (node (lf 16980091067) (lf 117661435084876) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451359) (lf 1022431476971077688) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 96217938927759) (lf 3211591) (lf 96217938927759) (lf 96217938927759)) (node (lf 15637815465) (lf 819742000042917918) (lf 15637815465) (lf 15637815465)) (node (lf 14430052551) (lf 8412679184486756958292) (lf 14430052551) (lf 14430052551)) (node (lf 15638257865) (lf 1153006176397639692) (lf 15638257865) (lf 15638257865))) (node (node (lf 84023517546404981246148614) (lf 3424633) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855780147877691534) (lf 8486457131592242069548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13960265870) (lf 1022398488803180558) (lf 13960265870) (lf 13960265870)) (node (lf 974899) (lf 6789122476433113088020) (lf 974899) (lf 974899))) (node (node (lf 10403094669) (lf 98964972765236) (lf 10403094669) (lf 10403094669)) (node (lf 93696104730988573316399126) (lf 9371900851529957670964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 1022435873004388378) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 6789140497428692369440) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 90119) (lf 141304358953151) (lf 1044923081460269088) (lf 90119)) (node (lf 52229017165847) (lf 12483354682) (lf 52229017165847) (lf 52229017165847)) (node (lf 1515577) (lf 12214796342) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 1022413883442593828) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 1253509) (lf 3260711) (lf 891817186132803646) (lf 1253509)) (node (lf 6641602578041397330052) (lf 981902375437156438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866543) (lf 14362280022) (lf 140200551866543) (lf 140200551866543)) (node (lf 811043) (lf 1044938474623098940) (lf 811043) (lf 811043))) (node (node (lf 10805715087) (lf 3342681) (lf 10805715087) (lf 10805715087)) (node (lf 33538393350157) (lf 8043744273325080887326) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399367) (lf 9371927891819419615318) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 6493929531958414721038) (lf 1941707) (lf 1941707))) (node (node (lf 2214797333) (lf 117656670355463) (lf 2214797333) (lf 2214797333)) (node (lf 12148170915) (lf 9371783754641110941742) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 1022401787740766228) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 1153025968144105492) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1335431) (lf 3211529) (lf 1153025969217847332) (lf 1335431)) (node (lf 105014166282395) (lf 786437) (lf 105014166282395) (lf 105014166282395)) (node (lf 1531963) (lf 1026920778652483638) (lf 1531963) (lf 1531963)) (node (lf 6107521051) (lf 1022424878693253158) (lf 6107521051) (lf 6107521051))) (node (node (lf 11476770955) (lf 3473717) (lf 11476770955) (lf 11476770955)) (node (lf 100617059360931) (lf 1144034161180262490) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161600707) (lf 138553766936676) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 1130517868833275972) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403094675) (lf 3375461) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 8043591158634331406380) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794251) (lf 1144034160576233562) (lf 1794251) (lf 1794251)) (node (lf 1941709) (lf 1153009475066789902) (lf 1941709) (lf 1941709))) (node (node (lf 7969822190145161576596) (lf 11543830572) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93091568025198314593337364) (lf 7822239241346715402292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385237) (lf 1022405086409916438) (lf 5973385237) (lf 5973385237)) (node (lf 16443416757) (lf 792716004097916950) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1351813) (lf 3326223) (lf 1153025970023153712) (lf 1351813)) (node (lf 53328528793617) (lf 17046741118) (lf 53328528793617) (lf 53328528793617)) (node (lf 1548349) (lf 963872581281824826) (lf 1548349) (lf 1548349)) (node (lf 8389402701) (lf 1044959919931719728) (lf 8389402701) (lf 8389402701))) (node (node (lf 112711552835723) (lf 3522875) (lf 112711552835723) (lf 112711552835723)) (node (lf 7046766629) (lf 1144040758115811430) (lf 7046766629) (lf 7046766629)) (node (lf 125908377247941) (lf 8412697194487219961932) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076843046387410583718) (lf 124809066037336) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12147925139) (lf 3457387) (lf 12147925139) (lf 12147925139)) (node (lf 105015240155307) (lf 11543707692) (lf 105015240155307) (lf 105015240155307)) (node (lf 936861435992506508) (lf 1022413881831981068) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248886961) (lf 972855591146553358) (lf 17248886961) (lf 17248886961))) (node (node (lf 14698111115) (lf 1035923580867362862) (lf 14698111115) (lf 14698111115)) (node (lf 9002857885867424759956) (lf 139650057355316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070629994644) (lf 1022405086678351898) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577781943) (lf 720660609083113498) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 204805) (lf 3277083) (lf 855785090578890808) (lf 204805)) (node (lf 12013887651) (lf 1144026464464650316) (lf 12013887651) (lf 12013887651)) (node (lf 16980091053) (lf 126457528238156) (lf 16980091053) (lf 16980091053)) (node (lf 12913288357932668993566) (lf 101161714303032) (lf 12913288357932668993566) (lf 12913288357932668993566))) (node (node (lf 10671480971) (lf 3342663) (lf 10671480971) (lf 10671480971)) (node (lf 3154485291) (lf 112160789856286) (lf 3154485291) (lf 3154485291)) (node (lf 15503777987) (lf 981901273442500692) (lf 15503777987) (lf 15503777987)) (node (lf 1049465172316979368) (lf 6789140486433576091660) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 1369121227842879504) (lf 963864886311043116) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632368042000) (lf 1022407284896333838) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 111830139851395718072385586) (lf 6493992585651732906004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894357) (lf 1144013270325116980) (lf 12684894357) (lf 12684894357)) (node (lf 105015777091735) (lf 1035926877187604532) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1022408385615937568) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056411) (lf 7969786161343779700768) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 286731) (lf 140204511772862) (lf 6789194542823244169252) (lf 286731)) (node (lf 17044242358287) (lf 102263507648570) (lf 17044242358287) (lf 17044242358287)) (node (lf 11511025036863824265240) (lf 954863183003811894) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441764553) (lf 1022421580024102948) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1384593) (lf 3391789) (lf 1153040264614051902) (lf 1384593)) (node (lf 8412526040113757855876) (lf 1026938371845161046) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551833759) (lf 125358956118106) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859747) (lf 140754334220348) (lf 1859747) (lf 1859747))) (node (node (lf 11879456909) (lf 3490139) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 8412697169198452523038) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 1026938370838528086) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 675618015739559950) (lf 2056395) (lf 2056395))) (node (node (lf 5972959257) (lf 981871589245796382) (lf 5972959257) (lf 5972959257)) (node (lf 12282388627) (lf 119858445107246) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 1022413882368851988) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 5903651740395191353366) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597579) (lf 3326217) (lf 1153040262869221412) (lf 1597579)) (node (lf 87421577519247) (lf 15301910628) (lf 87421577519247) (lf 87421577519247)) (node (lf 94905178124558541550600218) (lf 116560715481146) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 137453652033690) (lf 1022435873809694758) (lf 137453652033690) (lf 137453652033690))) (node (node (lf 13624270987) (lf 3473719) (lf 13624270987) (lf 13624270987)) (node (lf 6715398561535624495238) (lf 126452897726560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 55530505183301) (lf 139653412798566) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 140752723673156) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013723795) (lf 3539301) (lf 12013723795) (lf 12013723795)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1144052852273938528) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1153012773601722382) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738707979) (lf 94566926254124) (lf 50031738707979) (lf 50031738707979)) (node (lf 101716973740197) (lf 102266661453876) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 1022418280549646358) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 7010609507207108591638) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 188423) (lf 3277077) (lf 7969930285327948841008) (lf 188423)) (node (lf 1297089471455674384) (lf 963882479503720524) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 68723570810925) (lf 9298140900131284402234) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034775) (lf 140754334122032) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7527046280383705464964) (lf 3547567) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11342766245) (lf 94568603549726) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172895966150788) (lf 9371927886321861476428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 127558583386206) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14295441557) (lf 3391859) (lf 14295441557) (lf 14295441557)) (node (lf 105015240155279) (lf 8043699245025388494892) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027648652) (lf 1022421578413490188) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140753327947952) (lf 1153049057485979662) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 102815008776331) (lf 12080685108) (lf 102815008776331) (lf 102815008776331)) (node (lf 1499191) (lf 9298077846437966217268) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 1022418280818081818) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 1153024869035114522) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 335889) (lf 3277089) (lf 140749837156408) (lf 335889)) (node (lf 88253503491431971867082756) (lf 116557158809684) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148511) (lf 117661971955796) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018385) (lf 140752723574840) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1187857) (lf 3260753) (lf 1187857) (lf 1187857)) (node (lf 11611234467) (lf 10603986974) (lf 11611234467) (lf 11611234467)) (node (lf 1646665) (lf 9298140914424935563348) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 1153018271025725452) (lf 893003) (lf 893003))) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702701) (lf 1135001672419639340) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632368042000) (lf 846754801915494414) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007251) (lf 6789149498030877360148) (lf 2007251) (lf 2007251))) (node (node (lf 87971266199692) (lf 918834388467810358) (lf 87971266199692) (lf 87971266199692)) (node (lf 135802102669463) (lf 1144013269855305780) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068054) (lf 1022420480244023328) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224653501) (lf 7674692299359418548256) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 548899) (lf 3195139) (lf 7674674287159932289060) (lf 548899)) (node (lf 52228882915343) (lf 13691297868) (lf 52228882915343) (lf 52228882915343)) (node (lf 101717107974313) (lf 963870383869182006) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311374647448) (lf 1130517866685792292) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 1646761) (lf 3457327) (lf 972885277960503364) (lf 1646761)) (node (lf 88859811084653856798556166) (lf 119855693693018) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019321196298398) (lf 139652607492186) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 107598678076773038304280612) (lf 972881979761164350) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14027202705) (lf 3342685) (lf 14027202705) (lf 14027202705)) (node (lf 103915460059277) (lf 1134993975838244894) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638143177) (lf 1035947767908532314) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 7010456380421731205134) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393367) (lf 1144001175697211422) (lf 12416393367) (lf 12416393367)) (node (lf 1482805) (lf 11677925422) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 1022424877485293588) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 6493974572352735019030) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 7158066364012550996100) (lf 3260685) (lf 7231952430489609371686) (lf 7158066364012550996100)) (node (lf 7010483411371519295630) (lf 15436144742) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 105016045559963) (lf 125356808634426) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305365) (lf 1022418282294476848) (lf 6510305365) (lf 6510305365))) (node (node (lf 1155085) (lf 3277113) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 139646903238752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 7896161338824648720460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 140752723689542) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 837764095133827116) (lf 1433647) (lf 1433647)) (node (lf 5436448781) (lf 124807724097604) (lf 5436448781) (lf 5436448781)) (node (lf 8523735143) (lf 1153018271159943182) (lf 8523735143) (lf 8523735143))) (node (node (lf 10404369013426501148682) (lf 819750793317302277) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 103916265447573) (lf 116560312827956) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 1022425977131155478) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 855766398881218582) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1237127) (lf 3211543) (lf 140749300285488) (lf 1237127)) (node (lf 10805829777) (lf 112156629106695) (lf 10805829777) (lf 10805829777)) (node (lf 12685107381) (lf 1144016568389992506) (lf 12685107381) (lf 12685107381)) (node (lf 53332690001951) (lf 1022421581366280248) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 9961448974183116652550) (lf 3260741) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879653541) (lf 98966650126366) (lf 11879653541) (lf 11879653541)) (node (lf 12027736542807803314182) (lf 1144026463994642508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282128667113555558440) (lf 5903597691702104670220) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (node (lf 855780697969082534) (lf 7896161321232462676012) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 13624729743) (lf 1022435872064864268) (lf 13624729743) (lf 13624729743)) (node (lf 974965) (lf 675621314274443284) (lf 974965) (lf 974965))) (node (node (lf 8043618172539877081226) (lf 954862085975212084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 31339772698647) (lf 8412670159695316156468) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907479) (lf 1022424877887946778) (lf 65427317907479) (lf 65427317907479)) (node (lf 13872496543862660726840) (lf 855768597904474138) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 598057) (lf 3195173) (lf 1153029269363392572) (lf 598057)) (node (lf 99517145063587) (lf 1026937269984591879) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705567) (lf 126458065109076) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288929) (lf 891816086956720188) (lf 6510288929) (lf 6510288929))) (node (node (lf 5435957263) (lf 3408215) (lf 5435957263) (lf 5435957263)) (node (lf 12550791339) (lf 138549069316126) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 1144030862041153620) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 1153035863212032012) (lf 909387) (lf 909387))) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879686289) (lf 9371756733043346669614) (lf 11879686289) (lf 11879686289)) (node (lf 1712273) (lf 1022425976594284558) (lf 1712273) (lf 1712273)) (node (lf 2023635) (lf 7969822183543728963604) (lf 2023635) (lf 2023635))) (node (node (lf 103364831641740) (lf 100064484393014) (lf 103364831641740) (lf 103364831641740)) (node (lf 135802505322647) (lf 9371783759039157452854) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1022431475360464928) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 7969849211738563002400) (lf 1153060609606910140) (lf 1153060609606910140)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902398014) (lf 1153035864554209312) (lf 155653)) (node (lf 52229017165851) (lf 12482723845) (lf 52229017165851) (lf 52229017165851)) (node (lf 9076626847213796245654) (lf 12214599734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 1044959918857977888) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1384583) (lf 3162407) (lf 1153040264479834172) (lf 1384583)) (node (lf 125905692598437) (lf 1135023662652096519) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911309471) (lf 14362083414) (lf 105015911309471) (lf 105015911309471)) (node (lf 827491) (lf 1022435875286089788) (lf 827491) (lf 827491))) (node (node (lf 5436088337) (lf 3227993) (lf 5436088337) (lf 5436088337)) (node (lf 1417261) (lf 8043735266125826129950) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 1144030862041350228) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 1153002877996924942) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797335) (lf 3539327) (lf 2214797335) (lf 2214797335)) (node (lf 3959873587) (lf 102266258800686) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 140752723230734) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 846758100114833428) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597573) (lf 3514795) (lf 846766896207855652) (lf 1597573)) (node (lf 52231030431759) (lf 14630821978) (lf 52231030431759) (lf 52231030431759)) (node (lf 833265998702641304) (lf 1026920777310273590) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376087635) (lf 1022413883576811558) (lf 6376087635) (lf 6376087635))) (node (node (lf 1812062219) (lf 3375413) (lf 140751984640088) (lf 1812062219)) (node (lf 100616656707747) (lf 119855693889626) (lf 100616656707747) (lf 100616656707747)) (node (lf 13356277955) (lf 17046683744) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 140754334236734) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5570207763) (lf 3342687) (lf 5570207763) (lf 5570207763)) (node (lf 130304812916909) (lf 98967589650476) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698520779) (lf 9298185953719744233562) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 7969714093854136991758) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416458905) (lf 810742499986800684) (lf 12416458905) (lf 12416458905)) (node (lf 31339638464533) (lf 1035923578652721198) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933445) (lf 1044959918052671508) (lf 5704933445) (lf 5704933445)) (node (lf 16980549813) (lf 1153009475603660822) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 565253) (lf 3244303) (lf 1153024869840420902) (lf 565253)) (node (lf 855771350710796430) (lf 16912523388) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150619963546) (lf 9298077849736501100602) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389353549) (lf 1022431476434206768) (lf 8389353549) (lf 8389353549))) (node (node (lf 9887797121270329483268) (lf 3440955) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7046766631) (lf 125352379449351) (lf 7046766631) (lf 7046766631)) (node (lf 125907840311491) (lf 954875279242330188) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108013067185963206) (lf 1044959922079203408) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 10182981059645284720644) (lf 3342697) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 91277957943850287122169894) (lf 11543511084) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 1022405085738827788) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919761) (lf 1153029266276384782) (lf 17248919761) (lf 17248919761))) (node (node (lf 12550627475) (lf 954858787440328750) (lf 12550627475) (lf 12550627475)) (node (lf 134702322458773) (lf 126455917625396) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070630109332) (lf 1044959918186889238) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783959) (lf 1044917583902130198) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335879) (lf 3162395) (lf 846777891324133432) (lf 335879)) (node (lf 12013838499) (lf 112159246712908) (lf 12013838499) (lf 12013838499)) (node (lf 12685058221) (lf 119860458373196) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418591) (lf 1130517868027969592) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 10671497359) (lf 3227975) (lf 10671497359) (lf 10671497359)) (node (lf 15637881001) (lf 8412535039611866890270) (lf 15637881001) (lf 15637881001)) (node (lf 15503794375) (lf 8486466160781729382484) (lf 15503794375) (lf 15503794375)) (node (lf 15638257833) (lf 6493974566855176880140) (lf 15638257833) (lf 15638257833))) (node (node (lf 84023517546408279848181766) (lf 3449251) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1450033) (lf 954857687056285740) (lf 1450033) (lf 1450033)) (node (lf 13557612686) (lf 1022399588314824718) (lf 13557612686) (lf 13557612686)) (node (lf 811091) (lf 6936696429023057936404) (lf 811091) (lf 811091))) (node (node (lf 12684845205) (lf 1026919680013271092) (lf 12684845205) (lf 12684845205)) (node (lf 105015777091763) (lf 963869284357554228) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415303) (lf 124804905287706) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007675) (lf 6936714450018637217824) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 155655) (lf 140754603163894) (lf 140748226543648) (lf 155655)) (node (lf 34636831121423) (lf 918836587491065914) (lf 34636831121423) (lf 34636831121423)) (node (lf 66524279136309) (lf 138550679928886) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048106303450790821912) (lf 1022418281489170468) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 1384581) (lf 3309863) (lf 7969930293024530235454) (lf 1384581)) (node (lf 8412490009117514285188) (lf 117656670437462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866527) (lf 138552827412566) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876195) (lf 1044959920737026108) (lf 1876195) (lf 1876195))) (node (node (lf 11879456911) (lf 3359067) (lf 11879456911) (lf 11879456911)) (node (lf 33538124849165) (lf 963857188119035934) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270279) (lf 1135024762163822678) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 7010438366023221690382) (lf 1941675) (lf 1941675))) (node (node (lf 3825410069) (lf 8926461959) (lf 3825410069) (lf 3825410069)) (node (lf 12148170899) (lf 112161863598126) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 1022405086275698708) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 972858889681436692) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597575) (lf 3227913) (lf 1153030367264423972) (lf 1597575)) (node (lf 88521357582479) (lf 1089632) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638710399003) (lf 9298194941127789690934) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825607806998102042) (lf 1022425978204897318) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 13624254603) (lf 3522869) (lf 13624254603) (lf 13624254603)) (node (lf 127005338427555) (lf 125353251864672) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161633475) (lf 139653278580836) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 1022435875822960708) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12013707411) (lf 3391845) (lf 12013707411) (lf 12013707411)) (node (lf 130304812884109) (lf 810742497369554988) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663115) (lf 9372081016405773746266) (lf 1663115) (lf 1663115)) (node (lf 1941677) (lf 738668410522861582) (lf 1941677) (lf 1941677))) (node (node (lf 1269787) (lf 918828890909671468) (lf 1269787) (lf 1269787)) (node (lf 93091568007182266614972436) (lf 8486322028001467220020) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972254741) (lf 1022407285433204758) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 1153018271696814102) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1613957) (lf 3178773) (lf 7674728336952530599984) (lf 1613957)) (node (lf 1297054836638023696) (lf 17046683655) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 33539064504365) (lf 8412679170193105797178) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389304397) (lf 140749300326448) (lf 8389304397) (lf 8389304397))) (node (node (lf 11611021453) (lf 3244349) (lf 11611021453) (lf 11611021453)) (node (lf 3825606697) (lf 138547391594616) (lf 3825606697) (lf 3825606697)) (node (lf 7822338331541218279556) (lf 8486484170782192386124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108012517094375590) (lf 1044959922616074328) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14295408787) (lf 3285391) (lf 14295408787) (lf 14295408787)) (node (lf 97318524510351) (lf 138550008840236) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 1022418279878557708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638077617) (lf 1153040261392826382) (lf 15638077617) (lf 15638077617))) (node (node (lf 14698373275) (lf 95666438078510) (lf 14698373275) (lf 14698373275)) (node (lf 9002839869819446395028) (lf 7822338320538517733428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1022407285701640218) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1153011674895384602) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 335877) (lf 3178785) (lf 1153025970560024632) (lf 335877)) (node (lf 8338730055520019054755) (lf 963886877550231636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 13691191372) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510338137) (lf 124806918553656) (lf 6510338137) (lf 6510338137))) (node (node (lf 11745222795) (lf 3178833) (lf 11745222795) (lf 11745222795)) (node (lf 3959791659) (lf 116558836432926) (lf 3959791659) (lf 3959791659)) (node (lf 127008023044291) (lf 8412697198885266473044) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 738667311011233804) (lf 909421) (lf 909421))) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (node (lf 1369121227842846736) (lf 981879283209945132) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1513254010118275088) (lf 1022408384407977998) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023669) (lf 7674584206371291693076) (lf 2023669) (lf 2023669))) (node (node (lf 12684894349) (lf 837769595174993974) (lf 12684894349) (lf 12684894349)) (node (lf 135802505339063) (lf 1135006070466150452) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 1022413883174158368) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 792721501656055840) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548875) (lf 17249067261) (lf 7231916400593078714404) (lf 548875)) (node (lf 34636696870935) (lf 1026922978548154426) (lf 34636696870935) (lf 34636696870935)) (node (lf 94300641405253634983526424) (lf 8412670160794827784246) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441764505) (lf 1022424878559035428) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1646737) (lf 3440941) (lf 1044939574134685758) (lf 1646737)) (node (lf 1368103) (lf 1035945570965700694) (lf 1368103) (lf 1368103)) (node (lf 140200551768223) (lf 126458467762266) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876069) (lf 1022424880303865918) (lf 1876069) (lf 1876069))) (node (node (lf 14026940557) (lf 3539291) (lf 14026940557) (lf 14026940557)) (node (lf 103915728511147) (lf 9298140884738121613342) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012101) (lf 9371972927815693402198) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 8559964868217642598414) (lf 2056363) (lf 2056363))) (node (node (lf 5973155865) (lf 86870344859678) (lf 5973155865) (lf 5973155865)) (node (lf 12550824099) (lf 11677728814) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 1022418280415428628) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 7010456384819777716246) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1335443) (lf 3178765) (lf 6936768496512700645414) (lf 1335443)) (node (lf 105014032031895) (lf 15301927012) (lf 105014032031895) (lf 105014032031895)) (node (lf 94905178115550791936065562) (lf 117660227125306) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 137453651968154) (lf 124805710594086) (lf 137453651968154) (lf 137453651968154))) (node (node (lf 11476885643) (lf 3178809) (lf 11476885643) (lf 11476885643)) (node (lf 8486285992611741450374) (lf 8053850119) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 16912449656) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1022435875957178438) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3408231) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486540) (lf 819749698234925100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 1035953266674679908) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 6936768483318561112078) (lf 16980484301) (lf 16980484301))) (node (node (lf 10404224882845061103626) (lf 1026915281966759980) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101716973740181) (lf 7822257255745224917044) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 846759199962005526) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 1153024868766679062) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 319495) (lf 3293461) (lf 1153035865627951152) (lf 319495)) (node (lf 10625756950164884619280) (lf 981896877879017548) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1423205656064114732) (lf 9371927876426256826426) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 69825498701915) (lf 846777891659677752) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1171471) (lf 3178821) (lf 1171471) (lf 1171471)) (node (lf 11879653543) (lf 774706003769131038) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172896167501956) (lf 1026932871938179148) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500754985) (lf 17181728862) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136316053) (lf 3424627) (lf 117110136316053) (lf 117110136316053)) (node (lf 96218744414351) (lf 918828888426643500) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415751) (lf 1022424876948422668) (lf 14027415751) (lf 14027415751)) (node (lf 129757943038128) (lf 5903633724897170210836) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 120407194820747) (lf 12080021511) (lf 120407194820747) (lf 120407194820747)) (node (lf 31339772796951) (lf 7896161325630509187124) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 846761398985261082) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 7305766421785276301338) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 598033) (lf 3293473) (lf 855787289602146364) (lf 598033)) (node (lf 88255274378863047984037892) (lf 116554675683335) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 119860995244116) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 855787289937690684) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1140973581) (lf 3342673) (lf 1140973581) (lf 1140973581)) (node (lf 12550774955) (lf 125354929586206) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 1026937269984690260) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 1153024868095590412) (lf 892971) (lf 892971))) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702697) (lf 6715425586424339398702) (lf 11879702697) (lf 11879702697)) (node (lf 1712333) (lf 1022420479036063758) (lf 1712333) (lf 1712333)) (node (lf 2007219) (lf 1153018271562596372) (lf 2007219) (lf 2007219))) (node (node (lf 103364831690900) (lf 918834388602028086) (lf 103364831690900) (lf 103364831690900)) (node (lf 105015642841239) (lf 102266795671606) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076770979996205891734) (lf 1022421579755667488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975724) (lf 7969840204539308245024) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260675) (lf 7969822192339821985828) (lf 77978150488493595035746308)) (node (lf 52231030431771) (lf 13691314252) (lf 52231030431771) (lf 52231030431771)) (node (lf 101717107974297) (lf 981884780768084022) (lf 101717107974297) (lf 101717107974297)) (node (lf 977398781112287384) (lf 1022435873675477028) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 7379454317793767374980) (lf 3178801) (lf 972891875030270032) (lf 7379454317793767374980)) (node (lf 88859811120682653817520134) (lf 119855827910746) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019321196232862) (lf 15301640288) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076771388835266596) (lf 1022435875420307518) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1204243) (lf 3162463) (lf 1204243) (lf 1204243)) (node (lf 103915728511141) (lf 1144001175227203614) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 119854821277786) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 693632414249074702) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877015) (lf 1144001175831429150) (lf 14563877015) (lf 14563877015)) (node (lf 31339638579237) (lf 138550143057966) (lf 31339638579237) (lf 31339638579237)) (node (lf 8043744303020015894674) (lf 1022425976996937748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564533) (lf 7010483406417541988374) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1089541) (lf 3293453) (lf 8560118003799113007142) (lf 1089541)) (node (lf 720663361889681550) (lf 983045) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105015911276715) (lf 126456320278586) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510305357) (lf 846773493613166640) (lf 6510305357) (lf 6510305357))) (node (node (lf 9887652990688889487364) (lf 3309881) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1384489) (lf 139647037456480) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 8043735291414593568844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 1022435876628267088) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 34637904994343) (lf 112161729380396) (lf 34637904994343) (lf 34637904994343)) (node (lf 7315497029) (lf 1022395190134030348) (lf 7315497029) (lf 7315497029)) (node (lf 7449927727) (lf 1153022669206519822) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671579283) (lf 819750798753185838) (lf 10671579283) (lf 10671579283)) (node (lf 101716973625493) (lf 117659824472116) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 1022431474689376278) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798679) (lf 8560145016600784257046) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1368199) (lf 3227927) (lf 1153049059767681072) (lf 1368199)) (node (lf 88521290481808) (lf 112159246516300) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100906021045) (lf 8486529196882861523002) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701855) (lf 882806688678707256) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 9961448981879765196806) (lf 3293509) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12416524453) (lf 810734800788160542) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 9298185946023162839116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 6493893502061884063756) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (node (lf 792729753094504590) (lf 8043735273822407524396) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 13960298694) (lf 124803965763596) (lf 13960298694) (lf 13960298694)) (node (lf 958515) (lf 7010456383720266088468) (lf 958515) (lf 958515))) (node (node (lf 10805797013) (lf 954862082686615559) (lf 10805797013) (lf 10805797013)) (node (lf 34638307581975) (lf 8486457135990288580660) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1022425977399590938) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496542763149099064) (lf 1153025968546758682) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 79791760605869320014184452) (lf 3227941) (lf 1153030368875036732) (lf 79791760605869320014184452)) (node (lf 99517413499043) (lf 1026937272333533268) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216672815) (lf 14228062292) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510223393) (lf 1022425979681292348) (lf 6510223393) (lf 6510223393))) (node (node (lf 2214731789) (lf 3424599) (lf 2214731789) (lf 2214731789)) (node (lf 11745452171) (lf 139648580960286) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 8486529211176512684116) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 972854491634925580) (lf 909355) (lf 909355))) (node (node (lf 7896026205551489900678) (lf 3408255) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 797232803100295312) (lf 100067235512366) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432137) (lf 1022431474152505358) (lf 14027432137) (lf 14027432137)) (node (lf 2023603) (lf 1153022669609173012) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 1026920779524898870) (lf 1302559) (lf 1302559)) (node (lf 135801968320663) (lf 112162400469046) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1130517866417356832) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703804) (lf 855771896439357472) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 286725) (lf 14093884496544365527102) (lf 972865486751203360) (lf 286725)) (node (lf 18144022421519) (lf 12483338298) (lf 18144022421519) (lf 18144022421519)) (node (lf 9076653869361651826838) (lf 125356540198966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 140752723378208) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 1646727) (lf 3211559) (lf 140750105591868) (lf 1646727)) (node (lf 125906229469349) (lf 1135023663390621780) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551866551) (lf 125358687682646) (lf 140200551866551) (lf 140200551866551)) (node (lf 843875) (lf 103360737558588) (lf 843875) (lf 843875))) (node (node (lf 5436219409) (lf 3277145) (lf 5436219409) (lf 5436219409)) (node (lf 33538393350181) (lf 954849988864278558) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047159881) (lf 981902372954128470) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 5682272792713718054926) (lf 1941731) (lf 1941731))) (node (node (lf 3825410071) (lf 95666437472263) (lf 3825410071) (lf 3825410071)) (node (lf 12282405043) (lf 8043618181331607306286) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 140754333843470) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 1153024868632461332) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1138823) (lf 3383707) (lf 1153024869706203172) (lf 1138823)) (node (lf 88521357615255) (lf 14630469639) (lf 88521357615255) (lf 88521357615255)) (node (lf 101717040758936) (lf 1144014369366736950) (lf 101717040758936) (lf 101717040758936)) (node (lf 6376087579) (lf 1022418281623388198) (lf 6376087579) (lf 6376087579))) (node (node (lf 9597722763) (lf 3391797) (lf 9597722763) (lf 9597722763)) (node (lf 100617059377319) (lf 1135026961925505114) (lf 100617059377319) (lf 100617059377319)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 1022425980218163268) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812127763) (lf 3490145) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577741) (lf 7527082324569524437036) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 9298194960918998990938) (lf 13758980235) (lf 13758980235)) (node (lf 1941733) (lf 720654012013346830) (lf 1941733) (lf 1941733))) (node (node (lf 14563942553) (lf 837764097616855084) (lf 14563942553) (lf 14563942553)) (node (lf 33538661720085) (lf 1144009971320225838) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 140754333892628) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 1153011674626949142) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1155205) (lf 3260687) (lf 1153022671488221232) (lf 1155205)) (node (lf 1318945) (lf 16912539772) (lf 1318945) (lf 1318945)) (node (lf 9224218816401005428890) (lf 954865382027067450) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510256205) (lf 1022435874480783408) (lf 6510256205) (lf 6510256205))) (node (node (lf 11610988683) (lf 3473723) (lf 11610988683) (lf 11610988683)) (node (lf 3288670245) (lf 126451891093511) (lf 3288670245) (lf 3288670245)) (node (lf 125908377182403) (lf 9298113888429124780108) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108013067185963174) (lf 1130531063778312272) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 10268876947) (lf 3359083) (lf 10268876947) (lf 10268876947)) (node (lf 91277957943849737030778894) (lf 125355869110316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323533) (lf 1022407284762116108) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906513073) (lf 1153030365788028942) (lf 15906513073) (lf 15906513073))) (node (node (lf 14698111123) (lf 963865986829303854) (lf 14698111123) (lf 14698111123)) (node (lf 6936804533563976614036) (lf 12080578612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 140752723296278) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 140747555454998) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 598023) (lf 3195163) (lf 1153024871048380472) (lf 598023)) (node (lf 11476983971) (lf 1135019265209892940) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 13690994764) (lf 139100905971885) (lf 139100905971885)) (node (lf 12913153249393756520478) (lf 972878681226281016) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 11745239183) (lf 3260743) (lf 11745239183) (lf 11745239183)) (node (lf 8560118009301034123428) (lf 102265185058846) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023060679) (lf 963886876543598676) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 720652912501719052) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517546408279781031942) (lf 3473785) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11215841098488869093392) (lf 9298113870836938735660) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 1022401787338113038) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 7969714097152671875092) (lf 811059) (lf 811059))) (node (node (lf 12684845197) (lf 1026919677798285319) (lf 12684845197) (lf 12684845197)) (node (lf 101717107957911) (lf 981883681256456244) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1044959918455324698) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 1153011675298037792) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 548871) (lf 1153061709118619838) (lf 6789149506826970382372) (lf 548871)) (node (lf 52229017165839) (lf 954865384510095418) (lf 52229017165839) (lf 52229017165839)) (node (lf 66524279119913) (lf 139650191573046) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297584074776) (lf 846766896543399972) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 1646725) (lf 3326247) (lf 936853182406590526) (lf 1646725)) (node (lf 8412526037914533249156) (lf 117654187327495) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015642808479) (lf 139652339056726) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892579) (lf 140750105632828) (lf 1892579) (lf 1892579))) (node (node (lf 14026940559) (lf 3391835) (lf 14026940559) (lf 14026940559)) (node (lf 90673421238059478307651620) (lf 9371909846634584522782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 1144031961552781398) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 7305586271203111387150) (lf 1859787) (lf 1859787))) (node (node (lf 5972893717) (lf 10604290078) (lf 5972893717) (lf 5972893717)) (node (lf 12550856883) (lf 116559910174766) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 1022407285298987028) (lf 14295916739) (lf 14295916739)) (node (lf 8389599349) (lf 1153040261795479572) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1204363) (lf 3260681) (lf 1153035864822644772) (lf 1204363)) (node (lf 105014166282391) (lf 786439) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550665770) (lf 9372080996614564446262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 120410684874907) (lf 1022431475763118118) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 10403045515) (lf 3408183) (lf 10403045515) (lf 10403045515)) (node (lf 127005875298467) (lf 125353386082400) (lf 127005875298467) (lf 127005875298467)) (node (lf 8338874188302428700867) (lf 15436021862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8707908163813707907236) (lf 124807723860036) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14161191059) (lf 3424613) (lf 14161191059) (lf 14161191059)) (node (lf 6936768500368374268044) (lf 8412526040109193527340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504387) (lf 1035953265466703968) (lf 14698504387) (lf 14698504387)) (node (lf 16980484325) (lf 1153011674090078222) (lf 16980484325) (lf 16980484325))) (node (node (lf 50031738740763) (lf 954857687928700972) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025196665124454420) (lf 819754096281436212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704818709) (lf 1022408384944848918) (lf 5704818709) (lf 5704818709)) (node (lf 8523817079) (lf 6936804516513626652694) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1105927) (lf 3195157) (lf 1153029268558086192) (lf 1105927)) (node (lf 10625756950164884619280) (lf 17046757502) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 68723570860085) (lf 9371909862027747311674) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567305452923551820) (lf 140752723509296) (lf 1567305452923551820) (lf 1567305452923551820))) (node (node (lf 13758505101) (lf 3277117) (lf 13758505101) (lf 13758505101)) (node (lf 7046832169) (lf 139646433427463) (lf 7046832169) (lf 7046832169)) (node (lf 8412634141899923931268) (lf 981896877006602316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 140751984681048) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015240155303) (lf 139649520484396) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062963875027697804) (lf 846753702403866636) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17248690353) (lf 1044913185855619086) (lf 17248690353) (lf 17248690353))) (node (node (lf 102815008776339) (lf 1144009971790233646) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002857884217955877012) (lf 8043699249423435006004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587159) (lf 1022408385213284378) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295481) (lf 1153018271965249562) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 598021) (lf 3211553) (lf 7969876246530466807864) (lf 598021)) (node (lf 1351717) (lf 981901275925528660) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 138552156323916) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 1044959920468590648) (lf 6510338129) (lf 6510338129))) (node (node (lf 11745353871) (lf 3211601) (lf 11745353871) (lf 11745353871)) (node (lf 3959808043) (lf 117658348077086) (lf 3959808043) (lf 3959808043)) (node (lf 15503909063) (lf 8486484175180238897236) (lf 15503909063) (lf 15503909063)) (node (lf 893027) (lf 1153011673955860492) (lf 893027) (lf 893027))) (node (node (lf 100615985488019) (lf 3375485) (lf 100615985488019) (lf 100615985488019)) (node (lf 1369121227708629008) (lf 8486484153190006341676) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1513262256791060496) (lf 1022413881966198798) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2056437) (lf 7969732111551181389844) (lf 2056437) (lf 2056437))) (node (node (lf 12684796045) (lf 12214902838) (lf 12684796045) (lf 12684796045)) (node (lf 101717107859607) (lf 8486529193584326639668) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068102) (lf 1022418281220735008) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 1153018272367902752) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286739) (lf 17249059068) (lf 1153018272636338212) (lf 286739)) (node (lf 52228882915351) (lf 102262634921991) (lf 52228882915351) (lf 52228882915351)) (node (lf 11511308765289750265880) (lf 8486457137089800208438) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311374647496) (lf 1022425978070679588) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 1384601) (lf 3457325) (lf 140750239809598) (lf 1384601)) (node (lf 56628540203047) (lf 117655797940229) (lf 56628540203047) (lf 56628540203047)) (node (lf 860289795624386718) (lf 14630715482) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731139018789) (lf 1022431477373730878) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879587985) (lf 3195229) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 9371927861033094037534) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 1135024762164019286) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 1153003977508569102) (lf 1663147) (lf 1663147))) (node (node (lf 10268893333) (lf 86870479077406) (lf 10268893333) (lf 10268893333)) (node (lf 12550824083) (lf 125356003328046) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 846758100450377748) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 693636812295585814) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597587) (lf 3195149) (lf 1153018272770555942) (lf 1597587)) (node (lf 105014032031887) (lf 15435874309) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124557991190806554) (lf 119859250413626) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020317460381850) (lf 1044959919260631078) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 13624369291) (lf 3211577) (lf 13624369291) (lf 13624369291)) (node (lf 8486322021408760414342) (lf 138547391594592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 17046683768) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 124807858077766) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013756563) (lf 3424615) (lf 12013756563) (lf 12013756563)) (node (lf 8707709974640019669132) (lf 102266124582956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448837) (lf 9298194966416557129828) (lf 5436448837) (lf 5436448837)) (node (lf 16980484269) (lf 7674638246268285353998) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404368998033136959498) (lf 94566053412871) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 99517816152213) (lf 837768493180338228) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1022420479572934678) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800679) (lf 7674701301061115166742) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 581639) (lf 3326229) (lf 972874282844225584) (lf 581639)) (node (lf 1297089471455625232) (lf 981896878013235276) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1423205656064065580) (lf 1026922976333529146) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332690034719) (lf 1022420481854636088) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 81604190059559036492267526) (lf 3195205) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416524455) (lf 95668115193886) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 1035940071327137868) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 17181925470) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295670933) (lf 3473779) (lf 14295670933) (lf 14295670933)) (node (lf 105015105904783) (lf 918828890037256236) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027415695) (lf 1022425976460066828) (lf 14027415695) (lf 14027415695)) (node (lf 140753327751344) (lf 7010438369321756573716) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 120409073901723) (lf 12080701492) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930791) (lf 8043735278220454035508) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641470487) (lf 1022420479841370138) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872496543863466033208) (lf 7674701303260138422298) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 335897) (lf 3326241) (lf 1153025970828460092) (lf 335897)) (node (lf 88255274414891845003001860) (lf 116557293027412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576082975) (lf 14227865684) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332689952801) (lf 882808887701962812) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2214731791) (lf 3375445) (lf 2214731791) (lf 2214731791)) (node (lf 11611234443) (lf 126454441230366) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 1035944469373648980) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 1153025967607234572) (lf 909411) (lf 909411))) (node (node (lf 6715326495144419672198) (lf 3473789) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702673) (lf 98967723868206) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1022421578547707918) (lf 14027432081) (lf 14027432081)) (node (lf 2056439) (lf 7231952420594004721684) (lf 2056439) (lf 2056439))) (node (node (lf 103364831690892) (lf 954863185486839862) (lf 103364831690892) (lf 103364831690892)) (node (lf 100617327796375) (lf 8043618185729653817398) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270018969750) (lf 1022424878290599968) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445872513900345131196) (lf 846764697184600096) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 1153022670682914852) (lf 1138821)) (node (lf 34636696838159) (lf 14228168788) (lf 34636696838159) (lf 34636696838159)) (node (lf 833265998702641304) (lf 8486484158687564480566) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311374549144) (lf 124805576376356) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 1138699) (lf 3244337) (lf 1153040265822011472) (lf 1138699)) (node (lf 88859811120685952419553286) (lf 1026940570734198874) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1144019320927797406) (lf 15435874400) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 130307766132933) (lf 104460249186366) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1543675923) (lf 3244383) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 8486529181489698734110) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107537483) (lf 1135026961187078234) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 1153006176531857422) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780629) (lf 783720902088310828) (lf 10805780629) (lf 10805780629)) (node (lf 31339638579221) (lf 139649654702126) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 1022431474555158548) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 7969714098252183502870) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 106501) (lf 3326221) (lf 1153022670817132582) (lf 106501)) (node (lf 855771900802187414) (lf 1089656) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 105015911211163) (lf 12483231802) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389402715) (lf 1022420481317765168) (lf 8389402715) (lf 8389402715))) (node (node (lf 9887797105876965343236) (lf 3326265) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 2751782949) (lf 1035953267547095140) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943859833552900) (lf 954875277631717452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135805324288167) (lf 1130522267685158992) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10182836929063844724740) (lf 3228009) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 26941189316623) (lf 116559775957036) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167947789) (lf 1022398488668962828) (lf 5167947789) (lf 5167947789)) (node (lf 8523735087) (lf 1153024868229808142) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671579275) (lf 837765197128482862) (lf 10671579275) (lf 10671579275)) (node (lf 134702591025317) (lf 119858847760436) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1130517865746268182) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798647) (lf 1153025968278323222) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1630343) (lf 3277079) (lf 7010609525898806263864) (lf 1630343)) (node (lf 2617548835) (lf 1035940073407561804) (lf 2617548835) (lf 2617548835)) (node (lf 12685107373) (lf 9298185936127558189114) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 1022424879901212728) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9961448981879698046982) (lf 3342661) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15637749925) (lf 9371756724247253647390) (lf 15637749925) (lf 15637749925)) (node (lf 12027736550504451858438) (lf 9372081008709192351820) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257893) (lf 6051198665889813790732) (lf 15638257893) (lf 15638257893))) (node (node (lf 84022336846697872777953286) (lf 3375481) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855780697969082510) (lf 954857685445673004) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 114362766901390) (lf 1044959917515800588) (lf 114362766901390) (lf 114362766901390)) (node (lf 974947) (lf 693635712783958036) (lf 974947) (lf 974947))) (node (node (lf 10805797005) (lf 954862086109429812) (lf 10805797005) (lf 10805797005)) (node (lf 93696104730989123407855654) (lf 954862085102796852) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1022431474957811738) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1024123) (lf 972862188216320026) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1106053) (lf 3260709) (lf 7969930291925018607676) (lf 1106053)) (node (lf 125905692565667) (lf 1035944471454072916) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216672799) (lf 138552693194836) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287299617) (lf 936852083230507068) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288473613) (lf 3490135) (lf 3288473613) (lf 3288473613)) (node (lf 12550758563) (lf 8043699237328807100446) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 9298185950421209350228) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 5534689832924518449166) (lf 811083) (lf 811083))) (node (node (lf 7896026205551422750854) (lf 3441023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466419) (lf 8043600166933097791534) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 1022435872199081998) (lf 14027432081) (lf 14027432081)) (node (lf 2056419) (lf 7231970434992514236436) (lf 2056419) (lf 2056419))) (node (node (lf 18144022454295) (lf 1035927978779656246) (lf 18144022454295) (lf 18144022454295)) (node (lf 7010591510958326464662) (lf 116560447045686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 1022435873407041568) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 1153025968949411872) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 548869) (lf 115457101795695841518534718) (lf 1153040262600785952) (lf 548869)) (node (lf 34636831121431) (lf 12482723847) (lf 34636831121431) (lf 34636831121431)) (node (lf 9076653868811560468630) (lf 126456051843126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 1022408385884373028) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 1187973) (lf 3227943) (lf 1153049060572987452) (lf 1187973)) (node (lf 125906229502117) (lf 1144030862511161428) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911243935) (lf 126458199326806) (lf 105015911243935) (lf 105015911243935)) (node (lf 811075) (lf 124807186989116) (lf 811075) (lf 811075))) (node (node (lf 9731956877) (lf 3293529) (lf 9731956877) (lf 9731956877)) (node (lf 26941055082509) (lf 9298113863140357341214) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 9298140915524447191126) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 5903633721598635327502) (lf 2056429) (lf 2056429))) (node (node (lf 5972893719) (lf 116557158711303) (lf 5972893719) (lf 5972893719)) (node (lf 12550840499) (lf 837765194645454894) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 1022399588717477908) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 855765299369590804) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204359) (lf 3178761) (lf 855774095462613028) (lf 1204359)) (node (lf 88521357615247) (lf 14630838362) (lf 88521357615247) (lf 88521357615247)) (node (lf 101716906541208) (lf 8486529194683838267446) (lf 101716906541208) (lf 101716906541208)) (node (lf 6107586587) (lf 846767996055027750) (lf 6107586587) (lf 6107586587))) (node (node (lf 10403029131) (lf 3424565) (lf 10403029131) (lf 10403029131)) (node (lf 127005875314855) (lf 1144034161046044762) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161584323) (lf 15301804132) (lf 14161584323) (lf 14161584323)) (node (lf 134705543946405) (lf 1022431477776384068) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 103915460010125) (lf 7822230229749414133804) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663171) (lf 1135026961187274842) (lf 1663171) (lf 1663171)) (node (lf 2072813) (lf 8560009904213916385294) (lf 2072813) (lf 2072813))) (node (node (lf 14564139161) (lf 11543814188) (lf 14564139161) (lf 14564139161)) (node (lf 93091568025198314593337380) (lf 100067638165556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385285) (lf 1022401787874983958) (lf 5973385285) (lf 5973385285)) (node (lf 16443547829) (lf 6936723451720333836310) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1220741) (lf 3293455) (lf 1153024870511509552) (lf 1220741)) (node (lf 53328528793625) (lf 17046683653) (lf 53328528793625) (lf 53328528793625)) (node (lf 9224227823600260169882) (lf 8043744288718243676218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402709) (lf 124806381682736) (lf 8389402709) (lf 8389402709))) (node (node (lf 13758472331) (lf 3506491) (lf 13758472331) (lf 13758472331)) (node (lf 3825541157) (lf 1135033558995271782) (lf 3825541157) (lf 3825541157)) (node (lf 117111747322053) (lf 981896875395989580) (lf 117111747322053) (lf 117111747322053)) (node (lf 1044962122311188646) (lf 118753900347480) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 117108257235091) (lf 3391851) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524510375) (lf 126455380754476) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062963875027697860) (lf 1022408384273760268) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248886993) (lf 1153035863346249742) (lf 17248886993) (lf 17248886993))) (node (node (lf 12550627467) (lf 1026916381478387758) (lf 12550627467) (lf 12550627467)) (node (lf 9002857885867424759972) (lf 138550545711156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 140754333909014) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 7010483408616565243930) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 139269) (lf 3244315) (lf 7969849224932702535736) (lf 139269)) (node (lf 12013854883) (lf 1135019265344110668) (lf 12013854883) (lf 12013854883)) (node (lf 16980091061) (lf 125358016593996) (lf 16980091061) (lf 16980091061)) (node (lf 12913288357932669026334) (lf 1022435875017654328) (lf 12913288357932669026334) (lf 12913288357932669026334))) (node (node (lf 96217938911371) (lf 3293511) (lf 96217938911371) (lf 96217938911371)) (node (lf 1400875) (lf 837756398552432670) (lf 1400875) (lf 1400875)) (node (lf 14430036163) (lf 9298122900026426048596) (lf 14430036163) (lf 14430036163)) (node (lf 15638241449) (lf 6493992581253686394892) (lf 15638241449) (lf 15638241449))) (node (node (lf 100615985504407) (lf 3539321) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215841098488869093392) (lf 8412679162496524402732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513262256791060552) (lf 1022405085873045518) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 679987) (lf 720657310548230164) (lf 679987) (lf 679987))) (node (node (lf 10805747853) (lf 98964099989511) (lf 10805747853) (lf 10805747853)) (node (lf 105015777091751) (lf 8486484157588052852788) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1022407286104293408) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 7674638256163890004000) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 155659) (lf 140754603163838) (lf 1153012775078117412) (lf 155659)) (node (lf 52231030448159) (lf 981886982274367546) (lf 52231030448159) (lf 52231030448159)) (node (lf 66524279119897) (lf 8486421108292781178934) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297449857048) (lf 1022420480512458788) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 1253521) (lf 3375405) (lf 972881979425620030) (lf 1253521)) (node (lf 8412526040113556504708) (lf 1026938371710943318) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833775) (lf 14630518874) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859779) (lf 140752723607612) (lf 1859779) (lf 1859779))) (node (node (lf 10805715085) (lf 3440987) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238057828838834188) (lf 981871586628550686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399365) (lf 8486529212276024311894) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 7969669057857863204878) (lf 1859755) (lf 1859755))) (node (node (lf 3825475609) (lf 10604306462) (lf 3825475609) (lf 3825475609)) (node (lf 12282388643) (lf 117659421818926) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1022408384810631188) (lf 14295916691) (lf 14295916691)) (node (lf 8121131109) (lf 140747421237268) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335435) (lf 3293449) (lf 972867685774458916) (lf 1335435)) (node (lf 105014166282383) (lf 1106016) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550665754) (lf 112162668904506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 137453652033738) (lf 1130517866820010022) (lf 137453652033738) (lf 137453652033738))) (node (node (lf 11476787339) (lf 3424567) (lf 11476787339) (lf 11476787339)) (node (lf 127005875364007) (lf 126452763508832) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 138553901154406) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 1044959921273897028) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 8486313016404165951532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504331) (lf 1135032458745249888) (lf 14698504331) (lf 14698504331)) (node (lf 15906676941) (lf 6936723447322287325198) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738707987) (lf 981879285692973100) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447603) (lf 9297978767246163886132) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974708232082422267924) (lf 1022413882503069718) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147495) (lf 7010591492808599076886) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 122887) (lf 3227925) (lf 1153030368069730352) (lf 122887)) (node (lf 1297089471455674392) (lf 954875280248963148) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 68723570860077) (lf 981886979791339578) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567320846488993868) (lf 140749300523056) (lf 1567320846488993868) (lf 1567320846488993868))) (node (node (lf 13758734477) (lf 3350935) (lf 13758734477) (lf 13758734477)) (node (lf 7046897705) (lf 1144052852743716988) (lf 7046897705) (lf 7046897705)) (node (lf 8412670170696942895236) (lf 9298140910026889052236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 140752723837016) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12147957909) (lf 3359091) (lf 12147957909) (lf 12147957909)) (node (lf 97318524477583) (lf 7822338316140471222316) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062962225558880396) (lf 1022420478901846028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140753327947984) (lf 140747018584078) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 120407194820755) (lf 837768495663366196) (lf 120407194820755) (lf 120407194820755)) (node (lf 9002857885867424645268) (lf 918833286473154612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 1022413882771505178) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 1153022670011826202) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 204817) (lf 3244321) (lf 1153029269094957112) (lf 204817)) (node (lf 55528894341157) (lf 981901276059746388) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576148527) (lf 139651667968076) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338081) (lf 140749837197368) (lf 6510338081) (lf 6510338081))) (node (node (lf 6420178585566483398790) (lf 3244369) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11745468587) (lf 119857371365406) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 981901275053113428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007725) (lf 792710506539778060) (lf 1007725) (lf 1007725))) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526737) (lf 9298140892434703007788) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513262256791027728) (lf 1022418280012775438) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2007267) (lf 1153011674492731412) (lf 2007267) (lf 2007267))) (node (node (lf 846764701211852940) (lf 12214919222) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 135802102669479) (lf 1035926878395613236) (lf 135802102669479) (lf 135802102669479)) (node (lf 972895731106496662) (lf 846764697520144416) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020088513050675347516) (lf 6936804522011184791584) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 6936804524210208047140) (lf 548883)) (node (lf 34636696870927) (lf 1144016568860000314) (lf 34636696870927) (lf 34636696870927)) (node (lf 11511308765289616048152) (lf 8486466144289054965814) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 977398781112287384) (lf 1022431475628900388) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1646745) (lf 3522861) (lf 1153035866970128452) (lf 1646745)) (node (lf 88858040197222780681601030) (lf 1144031962022789206) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019321196298414) (lf 138553095848026) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 107598678076773038304280644) (lf 1130517868430622782) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14027071633) (lf 3244381) (lf 14027071633) (lf 14027071633)) (node (lf 95119232770189) (lf 1026907583170740254) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 1026940568519573594) (lf 15638077641) (lf 15638077641)) (node (lf 1126029664382959786) (lf 5903651735997144842254) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 10805780631) (lf 1026907585385365534) (lf 10805780631) (lf 10805780631)) (node (lf 6863008549520194945170) (lf 126455514972206) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 1022420479438716948) (lf 14698569923) (lf 14698569923)) (node (lf 8389566549) (lf 1153006177068728342) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597603) (lf 3244301) (lf 6936804525309719674918) (lf 1597603)) (node (lf 105014031999119) (lf 15436128358) (lf 105014031999119) (lf 105014031999119)) (node (lf 105016045559979) (lf 12483035194) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020317460381850) (lf 140752723427366) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 7453250302387237781643) (lf 3227961) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8486322024707362447494) (lf 138547525812320) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 97926090784102505085681668) (lf 139654889193596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 1044959921408114758) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161240211) (lf 3457383) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 7822257251347178405932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 138001326563388) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 792711606051405838) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404369013426501148690) (lf 810743599364210734) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916265447589) (lf 112162266251316) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 1022424877619511318) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800663) (lf 7969849206241004863510) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1171591) (lf 3162391) (lf 1153040263674527792) (lf 1171591)) (node (lf 10805829785) (lf 112159112298572) (lf 10805829785) (lf 10805829785)) (node (lf 103916399665325) (lf 1135009369001033786) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701911) (lf 855785090914435128) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 9961376916589078724614) (lf 3227973) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15637749927) (lf 6862999530218191224862) (lf 15637749927) (lf 15637749927)) (node (lf 12027664485213765386246) (lf 1135019264605683788) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500738601) (lf 140753059471464) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7822230218758660702340) (lf 3506547) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015105872015) (lf 9298077842039919706156) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027382927) (lf 1022431474018287628) (lf 14027382927) (lf 14027382927)) (node (lf 140753059315888) (lf 7969669061156398088212) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 120409073868947) (lf 918833288956182580) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930775) (lf 954862083492184116) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 1022421579353014298) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643491687329514818043960) (lf 7969849208440028119066) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 598041) (lf 3178789) (lf 7969876248729490063420) (lf 598041)) (node (lf 95119098552483) (lf 1026937272199315540) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216705583) (lf 125358553464916) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288977) (lf 1022424880169648188) (lf 6510288977) (lf 6510288977))) (node (node (lf 3288473615) (lf 3424597) (lf 3288473615) (lf 3288473615)) (node (lf 11745452195) (lf 10604183582) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 1135023662652194900) (lf 5973286983) (lf 5973286983)) (node (lf 1007727) (lf 1153029266142167052) (lf 1007727) (lf 1007727))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686313) (lf 8412526041208705155118) (lf 11879686313) (lf 11879686313)) (node (lf 1712329) (lf 1022424877082640398) (lf 1712329) (lf 1712329)) (node (lf 2023651) (lf 7674674278363839266836) (lf 2023651) (lf 2023651))) (node (node (lf 103364428988556) (lf 981884783251111990) (lf 103364428988556) (lf 103364428988556)) (node (lf 105015642742935) (lf 837769592691966006) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 1022425977802244128) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606975676) (lf 1153024869437767712) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 7674692301558441803812) (lf 1204357)) (node (lf 52228882882575) (lf 14228185172) (lf 52228882882575) (lf 52228882882575)) (node (lf 101717040857256) (lf 9298140897932261146678) (lf 101717040857256) (lf 101717040857256)) (node (lf 119311240331416) (lf 1044959919126413348) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 1006739467) (lf 3260721) (lf 140751447769168) (lf 1006739467)) (node (lf 88859811120685952352403462) (lf 1026940570868416602) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 983136) (lf 1597507) (lf 1597507)) (node (lf 134705812644037) (lf 124807321206846) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1812111379) (lf 3277151) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577765) (lf 9372080983420424912926) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679563) (lf 1144034160576036954) (lf 1679563) (lf 1679563)) (node (lf 8389501005) (lf 6493974567954688507918) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393365) (lf 810742499852582956) (lf 12416393365) (lf 12416393365)) (node (lf 33538930286629) (lf 8043744282121173909550) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973385299) (lf 1022435872601735188) (lf 5973385299) (lf 5973385299)) (node (lf 16980549861) (lf 720658410059857942) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 172037) (lf 3162383) (lf 7010609516003201613862) (lf 172037)) (node (lf 855771900802187406) (lf 983047) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9224227824150620029098) (lf 138550948364346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107603021) (lf 1022424879364341808) (lf 6107603021) (lf 6107603021))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670247) (lf 1035953267681312868) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115943860034904068) (lf 8412670172889455689804) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608413863) (lf 124808529166416) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182981044251920580612) (lf 3260777) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34637904994319) (lf 117659287601196) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 1022399588180606988) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248919785) (lf 855762000834707470) (lf 17248919785) (lf 17248919785))) (node (node (lf 12550660251) (lf 11678031918) (lf 12550660251) (lf 12550660251)) (node (lf 134702591025301) (lf 12080382004) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098997070630109380) (lf 1022435872735952918) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986667575) (lf 972859989193064470) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 139271) (lf 3293463) (lf 7674692312553558081592) (lf 139271)) (node (lf 11208532131) (lf 1035940073541779532) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 116561923440716) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909938719) (lf 1022425979412856888) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 87420906365067) (lf 3162439) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416589993) (lf 100066161770526) (lf 12416589993) (lf 12416589993)) (node (lf 12027736550504384708614) (lf 8043744303011894837332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608659625) (lf 6493947545257412608012) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 84023517438318590189256710) (lf 3408249) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855780697969049742) (lf 8412670155297269645356) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13960298638) (lf 140752723214348) (lf 13960298638) (lf 13960298638)) (node (lf 974931) (lf 6051252713483388846100) (lf 974931) (lf 974931))) (node (node (lf 12684894363) (lf 981883683739484212) (lf 12684894363) (lf 12684894363)) (node (lf 93696104730989123407855638) (lf 9298113875234985246772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1130517866014703642) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 140747823890458) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1187975) (lf 3309861) (lf 1153035866433257532) (lf 1187975)) (node (lf 125906229436579) (lf 116557159006292) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216607263) (lf 139652204838996) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944728738332016672) (lf 1022431477239513148) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 5435957261) (lf 3178841) (lf 5435957261) (lf 5435957261)) (node (lf 12550758539) (lf 918821191845249054) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 9298194957620464107604) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 5903624714399380570126) (lf 811051) (lf 811051))) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 819750796135940142) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 124804099981326) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7674692292762348781588) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454287) (lf 1035927978913873974) (lf 18144022454287) (lf 18144022454287)) (node (lf 9076653869361651925158) (lf 117659958689846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 124805307940896) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529118) (lf 7969930276531855818784) (lf 14093884496544902529118) (lf 14093884496544902529118)))))))
set_option maxRecDepth 524288 in
private def p43662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26a910c34d0565487e47f885792d2215a8f3c1a323cd25464b889510ed1487690e8b35089a2c8a90ec44f08a22ec2416c82d00f5486e12691f5a3ea216a90cc901109b25ac4264cd98c86336290bc4fd0c1d48568f688289207240c4ad921390de0952907c63d241d4846321863d14b533a6674864b198d483e3218641197933de08e815e99e3328c6478cd78cba320a667cc8f0c8231d2662cccf198a335c31f8cf6998b18e431d8cc4999f3474667864519e120d60cd8174837306e441a520d996e11dc5cd520ba3e232da904c97d115f258c45752078af21d52902c79b2407258c4a9c9530ed148061d388a592e222928ffc95b120547f643591fb92d220fa8fcc24d23ef240c8fac95b10dd47ce0768498a3e330fc2398c0aa3df23b48f6c96b106947ae0b98402a3d306948f3c1150135479602e855ca3c7113c226899ea3c3045c04d4a9f953e2a7404d4aab95562ab404d482d905a04fc4a58850a26301ec8988904a3bb477441551df920647764ad88eea3b7015c1b0487b92b621ea8ecc10d0135475e0d3809aa3ab32a43908b44a3a70dc41ae50ad8fca42b28e3c431238e18aa2e4c2c504e117062e087710b9147463f4852910221de431751b78fd246dc31851cfa36218d438b85990b2e0bd48e6c2f10071472e0df90b988ba42e28e4c3950726455a8e3c8c911a2244a8e2c7e308e6249289ec7e52279470e08a825a91f7258c47d51c18b1618ba8dfc119013546f646888c8916322c449bc94d126d44fe3f18473227d46ee3f1838308e210b24bbc977117e20063ef88010ec210b28dcd0e712d946de3bc8810a36b454c38b51b38f6a1ce43ff51b18e1a1e0c31a51af85be109a8d6c5730ab946ae28f8546a353144c04d51a78a46162c31a515b8fd6467c22290ab07260e548ad51a588c21fac39390aca1bb1fac3fb87f90ee64372431c96910c5468e43891a1a26201ea8cfc7eb0e2a0bf417f90a8a33b21bc45bc95b116d466e28c809a9177248445d51998b0a17728cbc6bf0dd12526394874e8e07252438151958e56464e2948716a2b31f0c40546378fd61e1c1c9839522b218da4b7c5a9211d2086410896ea3230e348a3518f85f21c5a8c6c51f231703b42af5189837e18628b6c5db0ffe45b447d51878fd60be4244843f0ef620428c1c737230546162fc85c2a307033c19948058fbe20128c0c4ed214d45fe3d087f6a1af1fac86b49258f72200a411c823124945f6097817ca2f717ec2ee46198fd60e3424184408c2b185404b8618a2f316342c78038a2ef1fac2458810a2eb1fac0ea90a8a2e7038c1bd517185c20dea2fac7cb02e6101a2f7c5f50ef217ba8b7c73d0fbe1ee423d8800a2db258c4be516b8a56149c01c51698fbe1ed439c88008d771a1435d51678d1a13b43e386caa2cb147c8a75163902620328b0c48f1019251634686910565209641289450e05457e381896d12f22512488c823122145764b8890ca2b714bc8acc52d0071455e29285210071455605a84ab026e00e249ac93512f9454e34786910071454639987f8a29f1cdc885514d8fbe20028a5c68b0f3e1cb4355514981da0be4243835ca28f1f2c0b98400a28b44e44bb51438f0e17da49ac963126945060678334a27f0e0c21647ff8fbe1ffa89ec7a10fe544ee0d384269217242c89cc97912d922664a68898a26f22644a6897ea26b049c0ab5133882a01ec45c9131929620b2897c3910f1204cc200512d80920b4412f828c879f0fa420e43c5878a1dcc1e7512b80b60b4c1a682b0a253062408f813d049e449e42681b992d621b20dbc1b9001e06da892c0fb049504ae096812b0f11448e1c3843ea24305d43e58176a23f0e1420050a78f92429a88ec77b0f0e17b288dc047033e026a88cc6bf0a1a43f288bc25f05160a243d383c8a22b097c14548c1889e2302889c2d305a20cba888cdf709ea37e2887c2650601443628385090a8d442e3f582f30e2d44260d385192205441e28f8716a20b0114194854501a143f602d90fca207016c16a809aa2030b2c20850ff8a461c5a87ec2b5006e13ba87dc05d0a1a026a87cc1db03be0f3287bc1e703d60f3243cc96b10f143ce16890f2a1eb068c12d50f380b6097c15a48df92d2237a878c7e50e5a1e7c3fa50ef8a2e026a876c6ed0de61da421690eb92a6258c46150e98b1643263f490c883a7023c30b41cf839e074c01c50e792f222fa872c7df07061ee421a90c51001438e0b98242a1c303b41ae50df8fbe11dc39e82ed100a431421850bd8d061e6c38e90bca1bb1c2c21f50db82e617c286cc38707991aa634586a8a1af110422187730e161fea86ac85b12b6210a869c7cb0f1143463f485230c69433e0aa81f2a19b06b421a50cb8fd21644864c5290c5d42d63f490b4a18f1a2c26486b0a1831e6439084510fdd42ee291854e91831f7c860882512da42ec460882112f6200c40287590dd61fba85dc42f0eb642ea862c97b218725c446050c18fbe22fc4bb842f0ec2200a85fc381085942f6137869aa17710c437987eea1730bcc22148eb907e25a447550b7871a127285ac5290b2218da4a3c7df0e7a0ba440084218e0625ec4b88946883f108404a841ea1671e3438f87eea1630e0c21950af92f225da856c7a10ff542ae31a8787088942a631a85970b3200e2853c68d055e1b2a852c7c51021) (q (ReplayFast.packedGroup 6 0x471e2ff87d0a2c723ec2ed5161894613ba8a0c6cf0fa144e640b881ea22f17f43e850ed80aa4a62872c03d248143363ee9228a17f1fa48e750b18fc6471a058c05701610dbe1b79286a1571a2c93e50a98fd242a267bc049222d1bbe37790ec92f31fac85549718fc643324b5c47321c925a6342928892c71f2c86d49618fce44e24adc7e722c125663f190be92af014467b49558d0a48ba4a6c05b2441252e16f91e68b9301042e443cf83320f3a4a1c737228124fe3f39162924b1f7c49244318fc610c234bc6830d2d04f601f813c8d6f1a1435b4273808209ca13ac04104e909c60208270897b010c25e44b9808612e225bc043096d12ee02184ba817f00f405f40c1807a030205dc03d017502f601e80bc818700f4061416180a205820afc05102bd0596028816482c701440b1415d80a205720a0c03f0281035602780d481b3013c06c40d7809e035a06ec04f01b9036e02780da8533014c14c429b80a60a6a14bc053052d0a7e029829e828700fc0a144bf808612fa14ec053053904fe01f813e927b1f8c85844d980aa136226dc05509b5135e02a84d689bf015426f44dd80aa1372401c7df10051ae634286b8912325c4448492b92e224aa417c979105d206e4a5881a91b3252c46c48899296222243ec94b10f920e64a58838924f252c49f489f9296227a422c94b108923c64a588f091cb252c47248e392b624f246bc95b11ad221e4ad888690b7256c42d484f92b6213a468c95b11c522ae46888aa912f234444b48fd924e23f2381c94d0e0524b64b18960914f258c45348f792c623da491c9631259233e46789229233233c48c48dd919e23724a0c8cf12852426467890891e7233c47948e9919e23a2490c9211281228649088a091172484445487f924221fa40cc96b103124564b5891491ab25ac46a486592d6219240bc969102d246e4b4891a910725a4441476992b21da24a7c9570ed120c64aa8768905f253c3b4407b906201ea414c82f00f5209e414807a903f209c03d401b903e006a40dc81b0035207640e801a9033206400d48c9919223444c18806921b198423c81ad085e1d9c3ef84310e021d8437d880712f625c4486862a885b1f8c21644358fc610d2217c7e3085d10ce3f18432a1671f7485948078fbe201a315c7e10c551a6634186988d371a0c34d527b8e5649ea41ac059106949ce2b99272a4db1ca493650b98fd642e28e5c7eb2395474e17791d2a2b31f9c8ac512180b244828bfc7e522fd44d60239134a2fb01648be51518fca4542891c7eb224544561689114a2330b5c88c510582264412158c05b05610ace02d82b2856b016c15a42b980b60ae2277c05d09dd20363f3880c901f1f9c407480b8fce202a408c7e7102142963f390a4856f016c15b428b80920a2a319c7e90c6518c63f48630888f1fac223462f8fd218ba31ac7e90c6947063f491c08fef1f943fb426b8d2209aa256c68f09591b2e34686ca82ef01640bb417980b205e20bec05902f905ee02c817a81df015c07740d1808a03420abc04702ad05d602c81748d571a2c35546af8d161aba364c68d0d911b1e34686c68d8b1a3436246c38d1a1b0a144c04905110a460248290851b0124146428f80920a3a266c04b0999132e02584ca89a3012c26844cf8096133a269c04b09a510fe3f5843e88831fac22044438fd6110a222c7eb088943063ee90c08d5b1a2c35646b18d161ac23fdc7e50ff51fe63f287f88feb1f943fa47f38fca1fca89bc7dd226d469e3f491a6a4e3012493852498e5649228d8c7e92361251602d89449ddb0c241828eec902f205c00d529b91de15c294cc4f523b902c607780af01621c5a45fc8bf12f225743e85297a0b6415c3e79044a52b13bc34784a90f114a4e3c4813925194a4638782ff05fa1e24947c5930b2a00e2946c70f0e1a02dc8a9528b83f207cc05380d0a5131ce435c528785de0434089835b21e60cc289bc7e10fc631421a2d13706894a1638e826f06194a0e1c684830be94a06940865b0ca62c4a940cd1d0cc22c6293fc05d0bdd49f6348870f051a0cc293dc379240d49e6295927781d202da93ac1a7083949ce28f855ea4e3020c014828ca4df016402d8406a4db15cc3aa52678d0a1cec3de9266a4d71e54934c2ed24cb11dc9325267852a1ae2932c73d12ef1f744bb5263831644ca930c7950e321fbe3ee87eea4bf0bcc198525d915222564a68894a4b740947c283a320c9496620483c4a4af0bcc19a50bf85da42fa1a1c29306c60d0a89cc485101925de3f7913912ed495632e87fea4a7153c50c52518bbe1e22927c7e305da11bc2165239808a012491c524d808e01241c384590799492e1d3892f925e25344545249808a01241b882ef0661491e49689631125254e4b1857f12a549162809214a1d743ac3b45243857a38d290ad21500f5490603d9215018548e61799238a077021c045837aa01b0124025900d20761a5481c523f808e012c2e3523d8b16171a91dc38d07fd48e622e8334a46f2534497483f809e25a441f80d6a46b1f9c3f58351093548ce572847d17e548c623b8e96a45f1ce435b522d91e2252c438482b92b620ac03d487591e609344678874a3bb15bc8ee807aa4572b5423b8ae4a4531e5438c868307960f2413684490d321fbc913c92d12c625ca912c83f12d221ac89252238332) (ReplayFast.packedGroup 6 0x4e8c8b053bd8fca1f9c40a53bb87d60f9c36253a5824a05729cfc0f701ea3f9a9cdc19f0772109a886c0a301ad2fc608180f91e3d15b642d815c8acf159c039856c96f3147c39485730d1a1a2c5bc87770d1a1a442b987290a3e453c3a982df17e2443402b939901d208dc2ad93b722c24e6a9cbc73d05da25da886c5730e521d4c5f8868d0eee147c2ae910d272d346e2808ec297e34a7c28f8bf10abd340e0cf83cc97e31ddc3be868d0a3e042c1a893a301de4584052854a819315cc28f80c90ab52f867598e310d6a3b2a5bcc2e30dd2144c2a348758b5204fa2b5c8750ad5258e76085d11b791bde16f93a481930174359851f0e5215cc06487530d9a0b8c28686e90d16157c37b87e71026202438b80af06aa24d43d3896322c24a541d886b092c72e240578355126a1e9c02e84d50a3e453c2f893b70f0e16245bc826117c212444b14be18f5e1024212819f079a11245f08bf10fa61e4463e4bf192ca24dc35b873b17352f863d7878d0fa625944af893710421adc37587ee97130fa40cc842496f316442c48c7b1966191c3208d1a8f2f1c843cb87ee92c703bc083854c926b107c2138491011e03ba37bc46d09aa15cc39480c90ea61b3449a851f0d66143417186e90abe1a2c02e914f0812258c1f583e3102a1f943cf939f0e2e1e2494883550afe162424d80e321f6106c5f08cb50d0a1ebc3e9896512be24dc35b86f70e7625445c4838116f12f865f08bf10f3a340a5f0c7910f262f829dcc8cf10c14ede94785f0926b1ed48b4893512a9258e28f855f0d1601748a7841f084a1e9c0478199033e4ecc2738963276b1dec9cec7870be1258e4b187750ef21c5c05783550162125c11a82fd246b04e401c49638be21dfc38b83552522125a064c5730e52147c9ce87490d66147c39485732762157c1a893b50192127491a83eb2745032616f851f0abe4e641a880c9092e0fac4b1877f2745032628f80c8a76b1acc28f93b3a2c2151a064c4830192442a9d8c2df0a3e1f9c404855f06a24e649d191610a960c54052871701de4e5c24893a7812e10928b0c50722c14e8e16f805d0a3e453c27384e1013606642f887710f0e1e0c2c493a3274e133c2a553af925a25f2064c7770ede147c06483510abd4eb638b8349092e442c1bd53ab84ba09c29d4c31d05154e9e38b855f274b0c549cc53a380ba1a2c35587170f1209842af80af251d4e863d0879f099e151a9cfd1610a8d4e76088854ca737033c2a5539986a2042c1bd4b678e321c845b3514f809601142a540c985be017428f8497093a1fac06493970e2e453c21d8437087a0dec94a808726794e5e347878309de157c11b85f081930b7c02e808d0126025c283837b083a152c88582f308ae0e1c064831d22a60f340948444a72b1fac1c690d2a7271dcc222537b871a4dea9c8c19702f54e3e15686caa71b04f49c5c84d10b14e2639e8806a70f229c1d453858f46116c1c387f50e1611129c1c2f926894e0616491a0a6ff1604999537d907221429bdc48105f2111a9bcc7ad10054dde948843ea6eb0abc2035373825e05da9b8c2f308ba10fa4b0c7c512c14dbe1c68788a6db1ea43c4536b8f8e13b4361536984de1e6c34c536788fa24929b2c37f24054d8e23f8802a6bb11fc9ae53618d06480a9afc44d12b14d7639e8804a6b71e8c3fa495b8f8a256a9acc7af24054d5e1c782b2a6ab0bbc199535385de1c5a9a8c0fb01854d3e0d68432a69b09bc1d3534b891220429a4c4b50d354d1e14383cca68b1164891534388b24caa9a0c3872522448a986c15526194cfe8b58716a54b1e9c952533da522111299dc51f25d14ce63d386a8a66f029401c5335850e0f12999c15b0bbb17f42ee5331832a05d2997c2870d554cb63e386c4916322c41ee47bd8d0a1ef4901532b870e1102994c7a902aa1712993c2ff08854c9649687d4a64720bc4b651a3a346092a990c82b10854c7e04c80950c3d45ee2c0917aa63b1c54199531b833605ea15bc2d5056d4c6636686aaa62f069430f93158126096a989c6f50ffd4c463d481550b854c3e2c485c2a61b1ea41e4530b83461092984c38707914ade22e92b69e933efc1028f48a60f065c0ba5305850e1cc43585303811e187a8adc1cb22b54c0629192e2a5ff1cd497ec4690ff54bee2e185c7034a144430e52f98de610d297bc3870f114bd622282f90939435e23090d6a5e70bcc89152f185fa4bbe17f9178a5db09ec19752eb8a4618ba974c4ed0ab54b9e25384caa5cb1f0440552e38e6e033c2a652e18f3a480a96fd2370d2d4b7636684d50d854b6e36692d98bf21f4296bd1450fdd4b56086835ca5a716242df52d185ae0ac2967c19f08394b360979120a59713542ad52c9896e237403d52c78e5a1e7c3f952c592a225ea961c0ad01dd4b06410895ea57f04bc0cc8174a57b069c30e52bb834e187a95cc78f0d9e1f4a95bc2f308894ad622c8444a5670b7c20e52b19052222c14b52af86ba0d7c17b82b4a55b4a244be52ab85f210fa464c4791192243294cc72f25314aa641492a791420daa8e7c71b239d4a9614383c6a547206442052a182c2215c40f529f8a3e156a94ec72f0f4a4a6626486a8a5130e0490152878bfe428a93ec7330fe5490679482071e2948be16c8290a45304bc0ba52218f2218043e851e78b2218ba8e7c4b50d2d))) (q (ReplayFast.packedGroup 6 0x12a41fd93de951b0b5415a4a739e962a3453985fd156553263398f4ea98f01547a2805f00c201940ba817903f6172c2f2824b1e9e3d2c437867323fe182289ac1952269531612f8288a9871e8493e5033868240ca364c2d305c21b225b3c58516cd53061c982fd087d52fe36592d10d8552f635882dd0d5152ee39784c30d6152e639b8334a96f044408c854aa96b043c2a654b382124b0aa4ec7450e2d18de0ea8637293952c62918632a93b0754a4e46378f0e18daa57c485214952b628f857325d15166a2c895ca957204c8ac54a985b60a42a53c0330519529634687c726d9528e4228868a6db16249b654a1a5ae1ffaa4fc19702ed52768cf84468d6f1adc3e884d50bf217b2a4dc4ed26d6525c2fb86cb106a0b5c01982b0a93306640bd46378c6a14bc31b549789da1f1c2f652558f6e4952a4ac8210fdd484e4159212a6df1fac9b753bf85e20bd49df5493a37a260c8a650c78f4a431aa48c1d50c61523e40987f4a91b518c34c548b85b20deaa44c1730bdd521ea3187d0a90b0e2c09583cca907453437d842c8b43229c4969203075216843ea5481871a10faa3fc6dd0e9d51f63818830a8f74ebc8a6547989a64132a3bc2dd052151d628984d2a8e70dfc41754718fce1f14a37c3850f1151b6175842ca8d71f243c4546984be0ac2977c787287e4bbc22254678a4614b42665465850e1cc4197529989924a642e085c70a32162430e54639256257aa30c1a528bf045c12d545d871605241e4545b8b164c42a2cd0af0ffd515e3cc844d0fdd51560ea91a6a8a7072c8d353418b224342997c731265d2d763f5934096b72d74a298b5b0c7a2d92a29c6390c8e2dba5aecb5d16d619045b8545184224ec2a27c341052d51361d18270a89705e4a24c13302621e22a23c4d7288b23a44245443a85a207aa20c19b0bca05da2a8c11d028115262a887090a9115ae081856aa87f0e4c17e8444a87b04f4a1dc4111176214aa1cc4f3094204fca0484b6a3370b8c8cd54378d6a0a62a1ac7310d554a6e081929aa867002405e543183320b541f68422a85f1ad414c84dd11d22232883c4cf09961cbc883542d90ae220c0ae829703f60ce4077542b807a03fc40f469d8d3a150426654298e161c542a6519b805200840d3919aa84f1d0438b54258776055aa11c5190dd21ac4a10c7250dd1507e3d386b0a83b23a4430541b82760e8c2d585c507962f621b3c82911420d9a9f8d3f110ed506625b88dd1079505e04a861ca74f02649d35415811e1872a09c15d002a0a5aa08d409027d503e2c5940d838218c2a05c52323812da63b587790b852d8e249880e96b32d8c30085ff16b12d8e5b185fb16d1502646e8854a80f069430e5405814620faa01c4f91055450e3e58173228617d2a00c7c9055e1b129ffc7090e2a0cba9fec7350a8b1e8c3fd44058a7e151438b43fd880a1dec1fe53fb831a04742e98160a7f31f3c20953f78b6216dc3c453f58a3e15329f9c93710614fc644182989a33041c68c53ef8d46133a09ac1350f114fb608e813ea7d7098c14653e98d420a329f3c07700e601e4138887f10a620ec9f2c13d001e02ea9f1c5cb0c2d4f861f883e50f114f7e1fa8788a7bb21fc41d537da6fa04fa9edc11f027d4f66422891ea7af255c9eac85927a7213409f53d18c4a4eea9e7c00f01794f3613a93cb8536220c43b53c990fe214a9e3c3d904ba0a6a9d8c09f27614f168f68840a787328c6378649196d4f0609e938b02bd4efe1c5803881b3027c06c53b181ae4ec442053bb824a06d40af885b10cd4ec68f680bca75b028405d93a3836a218c41948018f0a1ddc20147658fc61d7438188c512fe20023aec75d0eca4e868a692dfa18a10b28f9c2d9051947763d4815507920f348eac2db051546a608a90f4a29f012c8d451378a0219f408191dc9d8f1a8c2694d29a43a2f1c5a5844b187d346605280d081934ef406449358a3e4b8a37bd1f3092d03262b987290dee1d4c171851f0ab6143406489350dd2151c8b084c92196324c64e863918f12de66578b7919ea18f46764b798c8e190468c49358ae6147c2af872916f21c5c2ad86f70ea6143417186cd00ba13b427486dd0a9a24d42a34b678f6217fc32885da926b02bc1aa810701de08d488d8729229e11b420484af099e18cc49a8815274242b42e18449063210dc2bf917904c2119c5b38d29193632ac5ca8c85187232445e085ff0ca61eb44ac879307023b1c46187df240534a66948b4d1946323464c8bc90bfe1944137902e9a531e3c3d687d312ca257491b90af0d2e1bac8a64b6796ce2f1465a8b991912329c61e83810f361edc3418c55a1d625625b3c7e10fbe34a249ac355015e0b9c2368409102624d4248848b0f5244dc2e1857f0f0e45e413082f1079a11245b38c8b181632cc6508c3f19521ec41c185ff0d061e3c3ea8c4b905e25725b3cb6718461e343ed895f104249848ea87ee96cf2d9c611cc9f0c7a32525b3c78d18462d9c3d885ff0fa631544b2871925bd2d9e5b38c4b0fde489e913869698471e3461185ff16ce1fbc4b9896d125a439c3e987618ec210b2611c78d19061ec43e9895f2186208421692610706308a37bc5730a3e157c2ad8b790e521d2416f810b27324ef438b86f705e2152c9d193ad2256202436293b0a74715cc28f855f0216156c39483eb2776) (q (ReplayFast.packedGroup 6 0x2f62738ced71d9e1f3c7384f458a321ba27a1c0e30abd311e79d8c471bf93cee33d86791d753cc6345869105ba0a32781c0870122044c08c90aa86cf0cf41b34ec98a1e13326c2c37705c61d42624c3d91b51311e33b8df893cf011c4f34acd9c3e368c1d18e6c958b08ac2004ac39c161a5472e4ab3905643f2541c1a701360b7c16d833095030b6c1464a739bda379c1d18d8a942b3ad476485d31b812806171841c93cf04a4053915293cb204c40549db88da20424dac469130f1e7c3fd46c18392071401c469f8f4e4cba272c65d0ca631221f0cc470cae313a1e1c50d232d018e02880631e290e5e898860884cf20a445d910080cb239448240639b0636140298f3100aa3d1427286c113ca512435f83e10786099c0318f4b13120fd415393f70d521abc39894c480c7099c34983e100a63cc4a188f3b1b06361402a8f4509ca1b044f294490d7e3d44359806100ca018c3e786db1282249c45e89050d3e261c0bc83d10829099e1f080531e6250c479d8d831b0a01547a284e50d822794a2486bf1ea20f0c8968f2d13b63d2c53987cf13ce2b0c1d1839f04de3c0c79e89b50b6a11743c483f504ce0e5a4edc0531e620f848968f2d1b06361402a8f4509ca1b044f294490d7e3d441e1898907ea1e249fb85b313b5279602a8f4500a63cc427286bf1ea21b041f083c31b0a360c3b987a5286244b479d8f2d14023d2c9fb85bb13b73d0ca678f0289cb0f841e180531e6201547a280591b0a360c27283fb07ea0fb479d89db0bca4f7c7a587a5225a28547968a011ea1276e79d80531e6201547a291611e862a043d2912d1e5a28547a88a010d2a3d2c4f285bb13b5285616b8a14950301547a291611e76014c7988d85252a0264285850d1e9629cc89694c514f31cc43544a739ea23d0c79686af29ad13960298f3100aa3d146c28d8309ca0ad4019826714e64f7c559817894e701547a280531e62139415a803313123d2c8798f2d07c20f0c3d294311e7628047a88a158a1a1ba2500c7a529ae1f3c7a189e70b7a276e1d18f029313066c2f2817889cb014c79890f31e5a01547a28099012a13947a585e509de00d40bc44e580a63cc416a8f3b05ae3d4404a83e1078616743e789e707460e7c7818f3d024e07a4a638f2887c30f0c0298f3100aa3d140ac8d851b061ea427285e527be3d2c1be83f504ce0e1c4c482b505ae0b548ac8f511e761f3c5008a15159a2b143dc847307c248248b4498980aa3d1427684e587861ea40298f3100aa3d146c28d83147e13940cc819b15663cec7a586bf0f9e3d42272ca3f09ca0f0c3d480531e6201547a280591b0a360c53983fb07ea0fb494a8f3b0d7e3d443e7861d1e95261e1e1859d00c201940cb819b1e523d2ca64860e8d3f0f0c2ce80551e8a018403285cb0bca182c7a544e589ca01547a2850d1ea2142c7a58507012e0f0c3d483990b3a014c798800b00c2018c78185c5028216242c7885302f222ec1e883ed27f23cea272c1550787014c79880551e8a262427283ed1e761a7c3d394cd1e96261c28685071ea20f0c7a149878f4e014c79880551e8a53547a191971ea20f0e3e794d715023cb42d583c31e051a7e02a8f450d3e53347a5469fa26a3c0c0298f3109ca0fb479d898900aa3d144c385ab1e86141c34f498780a63cc44ed83a31e5a44b43508f510f9e2a0234fd1351e06262402a8f4509461a7ca6a44e5931201547a28a790bca3d2c27294d91e06261c7a184a329aa1e9c34fc69f29a23d424c3d4d91e06139402a8f4514f217947a58f4f0b9626240298f310b56261c54189db1e8e534c349912d1e5a0e8ca188f3a9e8f016433986711e523d1c0cb81170136440c1688f3b07463cb2541c5ab0b960034005806100ca0e643d181411506214442a88d9121212dc3248608a9b3139402a8f4514f217947a5898900a63cc489a83c3077e1e9c7968f3b29aa3d0ca6b8f51232f0b5c8cb54d78f9e1a5456154d58946133a272c0551e8a29e42f28f4b1e9e172c0298f3109ca1434284850721e63d447a38f431e5a19c434a85a729a7003403080650c1212eca65c8d9120929e60298f3100aa3d1488c8f5129963d2c53c80970132141c0bc8f43024e3c0c2d58a810f9e109479d4a79a9963d2c02a8f4500a63cc488c8f5114f205e40ca81991e063cec3e785a9150129e64c48035024e3c0ca6887a7099e3d0c2d58a8114f21f3c34a8f3b077a3cb2a68c98900a63cc4a188f3b0f9e2a044f385ab07463d0c79686a7099d532e02a8f450336532aa67c3a30d2a27924c4c0551e8a2624a66c19b0bca532e285861a94e705e401a94490d8213ba4c4c0531e62262416a82d71e76532c7a5498994e63ca44c48f3b00a63cc41f68197084926265398f291e96262408b8f471e9e19c4516498b8a52157a4c4ca731e52065c7a580531e6201547a280591b0a360ca6683f527be533c04d8989131617f44c354cf9e9601547a2850d2997532c7a854cd80a63cc402a8f451b0a360ca6682b50066099c9ef8178a99b3d2c0298f3100aa3d1402c8d851b061afc3608f5128921f3c0bc898b09ca026a9efc5e90bd61e22539cf4b00a63cc402a8f451b0a360c53985e90bd61e241fa826727be0ad416b82d51ea23ceca65c7cf147d4f7e02a84ed1e8929ce7a594c914e543f643782529567025c04a84ef21fa) (ReplayFast.packedGroup 6 0x70c8a955498e52147c93995492c8b042c058564381ea43f2b20c727227958fe8fd885701ae58f6007815ca82b024ca0a563b89064d0a4c3c72d130d58e69b887350ee61feab1bc70b0ff558d64c18804ac670e3495556318d1e1a2c267562f8ee61002b16c78d294125be4b78f86ac5706d4431884aaa070474a815629845218cab13c4fb2b194fb60c093ecac4b06641f48174ac47241430656218996571c252855aac3f47b4adf561d8e4a1aaab0dc69519c158662a180d0ac2f03bc19c942e826f1b142774135826e04d2b0ac5392c23027cb0850c78e5e431ab09c5570bed584607980bcac1f052c30f560d862e1c5ab05c4a12b6d582633696078c4a1992b02c04309f64682b01c24d280b50144355601804e007c0d0851501354fe69fc80bcabff142c04d55fd842e035aafdc8e900f557e629880bcabef04bc0f755f590e20932af9c1fd049957c62ce93e2abdf167430f55ed8ae6133219bc5192bc10cb6196870b066d57ae0b095e9a83a136aaf3c7c90dd157961cc8140abc7217447284d6abc30694aa8546b80660ac4159839128d5182e30593d31201577e35186e8a997532c30455dd89b6483c25d48eb91d615baaedc6bf056957660d38424abaf069cac155d58942135aae9c513099d57462ce93eeab9f14342774a79851229e414655cd834e572e28c861aa65f4cbc12555c9804e007c28791e0ab33566409e55c78946141c26555c58a22185a9ecc0f90cda189406b93d90ccd570e43181b4ab8303fc29b80bcab7f028405e55bd83120824ac855bb8a6a4ff2adcc7c3102156de27a84d6ab6b189458755b3830607f490d815eab630b8c04d55af8b1618d2ad6c1a52b57042412d55a99176217a9d8c0f30a7a4ec2a81c18127aa540aad3c0f32761569616a841cab471c242b155a1844a4dcaacfc09f01e6035aacec7250ea1566ea248176ab332134436824aab2f0684ac0559587e60fe43c4559390da0952ac8c11d2a45563e1189554ab1b12842eb84d6ab17049c11b8176ab130fac1f18788ab0f0b7487d483f907e21aaabfd1ed11aa55fa424c84923f623cc435856900ee0932ac2c7c51019266e2c586309333266c4cc809aab070b8c21355818a2a1872abfc53d096e004c05e540380aa500aabec01f004e026a1dec01d004a026a1d8c3bd07621e22abdc4f50ad14f968f693e4802f005c007853d283202f2abcc53d017955de04780930c3a162430f4933894a133235dc95112661aeaabac3b1051955ce17186e89a5f334c68b86431a5d0efe0ab83b3077e1e22ab8c209215555be08985432ad200c425280d1062e509a876c2c70082063c08190ecaadb06249ed40ab815202ac38b556b807e0954436886f109a20ac005813eaad31a8c2665567841a035a9f7c51327dd55961a080d4a98b0b44a62556390de092aab0c3f72255557e108833d01a95576048809901a200c4265555b84224432416c03f1059556625086b509b1555e11a92c2817f027c29b80beaaab066c9b955538b1217daaa8c045021e026aaa7c5550e2d55369dd81b500de21a441c80bca7fb13cc25084d7096e483e46a88e099d31e343f74cc588ca4ff265dd20f198a33a432386491975483e9078cc4aa97156438b554986961c5aaa3c11f0b5a50e2aa2c5d302bd550e089853f015603429eec0c127ba4eaaaa0c11f074604f2a9fc307017d53fe16094feaa7b19e42d491f7849a47dc304553b8d4244b2a9cc8bb082154de02984f90d6a20a4a9ac88b053554ce04a80990b7a133c01a8156aa63024c04884cf006e0a329c0c041030e01442829380aa5f060c09281fd24360572a96c11f2a5706342d49219827e48643045529825e20d20e9c09303a54c560d29315280d549e15e825d04e954960c0811d042a4f5a003c8e52342001c26b5523849a449c09f5521877e109a877c11921dd547e02184fd2341547605180d4aa371e8c3cf828caa33363c35a8d9aaa2f174c6e15515815a454aa84c70f2a11544e02c805b100148ce9198c41181a54462388afaa46748cc239847915bd543e2398c02aa1b01640979153037a05d2a74c47915b13956a748e0b1caa0e946c9550b81ea35eaa84c33523e60cca97ec7350ede4bf2a83c3a1031604f2a82c1812a0704740ae55018eee1e14117822b080d53fe1ea8410a9fb145430f54e78272454aa71d4e31d5e13ec7615243a9ce490c70f54fb874a4eaaa7cc851027d53de08380a501dd53d60248045066953b638787850d161a443b78333065e279ca7654f381f653c605080baa3e71a2c34891f2a9df041407b8d7aa9db0f2414654eb874a2f62a74d4e91b2e0e7c6c654e987420e8c7074d03883e340c21254e785920b0c70354e58086010470954e38a0613fc75354dfa9be209aa70c0fb0206355a9f2c84d27c9537e426814299cb338c67254dd807e010c6cc54db87762a02a6ccec30cfa3b2aa6bd4d71c920afc71a54d7859a0b0c71154d390ba057aa68cd9b0ba6361aa18c0fb014250c2a67c091011e109a660c0970132109a65fccc319821b3c65f54c982be487c30454c797722f0425a8bb6a86302ec9fcc1b904994cbe435885702b94826345868d05c61ba404b842695031a2c3488a80a32f439c45151318d2a37d2855c18302bd3d4602a80511b71338e345868d19c61b3c6704f4b8eee1e0c2f84f478b5a)))) (q (q (ReplayFast.packedGroup 6 0x243c4899203237a1bfc21a45a18f2216827bcc82b25353dd67bc8f749e4f4024793821f1f415b0617896c0ae671c2438a8334ae630bdc155826aae5f123c852572d819a031c077572b85261b12b92d41f2e4a1aaab94c4a72e4917763d885dcae4f4c1434f97258a26132ab91c03503b14d1e3d39346ae43121c9c150ff8e5243fa9b2c7b326c9560e0cc9582ae3f0254047837aae3b0444068571b83c20cd2b8cc2df06f53c8e7ce821f1e455c5e09796249ef316a42d6906c9eeb3dd42d38f789ecf033c0fc4eff9ea63d9c10f8efea5e7115c97957158122023c212571385f2110ab88c6310c661e1c38a8444ae1f111c38a88112e1b1de431a570b905e24a2252c4a509a15c2616f8424ac6f58dc222570784fe0f1ab82c27f007158ce2409632ae07129426552f5a5ea1102b80c4872db523ce4798568adff1ec42fe87d4adfb1b34b7dc26d0d555be602e84eb00715bde1c6914725060b5415956f5833605da9bac7c926e95af6b5e862e895712ac2cd511da23a5bce41a85f6ade3186c0cd81a707f95bbe0df8442addb1f842c18950add710941e556e9837e5b8ab73c26d0d5d5b96076823ea97b1ac4a5e8288adc70e342418446adc30be42438446adbf1cac3aa43438ea60d0c36252ed85e24bb2b6ec2af0f9250041ff86cd08121f4ab6dc2f92245038e0718560adb3049c0bb56d786e21cac3a8832f0d9a09b4b6956d585ee0aa413556d38e321e5434c56d1ad9a1b0431886330b3214bc01c56cf855a09aab66c5972d9714b431756c98a46033cb63c7370a9d5b16024808b008e022421283c4ad87340c1e354bf806e12a4a5f56c184f609aab5fc7c902e613b497485f7271e16548b556bd8f061c5ab5dc49d092e5ae60df96b7870e4adab5ad6b50f0e18bab5ac6330c5e1dc42cb83c704f61b02b59c7ef237246eab58c72b05e60cba458c29511621b3c933568585de0dc43958359225a0cba9aed2d712da1becb4250b185de1d7e39587168df319840d6880510061bec37c875f21614516860914526b95abe395852922155ab62c892eaa5af4b5c8a656aba8ae46e49af546d8702112ca36569188161ecc3e946bb8d0a1aeaab5c1892ad54cf63f5933ca6ef1fac9bb56638fbe5a42b21c20b2c8554e61639538aadf1454ab7553d832254f2ac8c1832b21182e0c6860aa7bb0af49ee5537858654da1dfc19f077d53b638294ec800f015400355238312548aa1ec5090c2d50be0c5943ca66713e4a1752998f4a4a6289bc191226d1efe3df9332a5231fac948529580ba4a52a49c7b9292552ee23194baac5b1414b3155b3824a56caafec0f92bf94f6605193d8a8d72514a3555f38f5a58b2abfc0fb2afd56f633795bcaabf028caaf44e5830657ca1f0c4e507c151460799450a8470b8ca11475d8dea1d729bfc7bf26fd232633088c8a25300fc8944cf785a233dab49c3832d255a2e393968aacdf13dcb3756618a0a5982b2dc18b2cb559562879654a3c301648f0563988d258e2aa0c18b2a815aa607c910caa7f03f4a9f556781f2559aaacc4ff2ab155160c39544817f03e405f54fb857a53eaa90c19f2a4136163958d84ad4f062409f5437858650daa26c2c728995a9628c9420a6cf196c9b352b98f5e4ae24dac72f136959de0cd9676abbf0b74aef566585ba599234ec5170d39150628785408a8b119c2a253e985ba4fa2b51c1a52b0155d616d9574ab170654ac556a185c649d2ab4c5132ad1576e16b95daad3f1f0c9a553ab857a4eaa781c7051e055a7639689b4aa131c14a845425833e5092a3fc72528fd4e3e3e4938e81b303cc06c53a985b24ea29cfc0f9273d2fc60828bf092d31ed44b449578302255a4aac7b512a92536169894ca8d30b44a344063809e018aa6ac50729a95a6e24890a4ad331f0440853058f4e4c12b4bc733215944560249114ad2b03b41b0549388e6524c89f569385d611cc21654bf8f8252fab48c685084245a2b47c48529011a961c586a4ad1b06ac95b5219831a48628e6c0cf0d16148c85f854f0e2e07140e484c323994d561b89354ad1711a440987f8ad1311a43fc568784b2095c04d5685a1ce10b2a5dc7a7050e250ca5d82f505e200e41c5935b82920f32232c46526b55a0eae386c2ad031bac37993a0acff1f24365567d8a32187a8ebc2df23ad59ee266803101a159e616c8288acef179c0bc48ad92a222b41ee567587ce44aaa65c677299559ce2808105103d59c639987faabbf144caef45bd8b6a16f43c4406580ca1822b37c5cf09ad59b6028818710554ce61449339051559ae16186952cd3097413956678e12157a763c5131d8d5996351828c90eb047c0c68874acc70b3c0c9882aacc3064c3e7860e801b010c46b882b001a12dab2fc10b2585597638a8562837306e4892565b8746050ab2cc1b904a9595e0ff951caba30b743518077109a595c181947705160e6401b95d10285595e8f682dd0d4601dc03984f127ca030c1cc8531051a00dcab4487390fe21cab2ac04b0226150c04d802b0999594e44f8870aca3069430f45df8bbe1852b0cc1132c3143be17090ee816b02d405987168d4b0e2401c45418a821a94266564f806e0a2a41fc83f0499593628f87290e2d075e0eb8038a3c3065c8f054cb89f6169c29a94cb096d4bde3f592f6ac970e241c5916aac934adc8859647838e) (q (ReplayFast.packedGroup 6 0x5f0432e847717265de464e935912fa46ca418c38105d61eb43ef86830e3a09bc4188769246e225445591bd26d24a1418783a7085a1b5c36a80fd081e11dc95446bb8f22123c85287ad0b06232457881730f964a242338bbf070211245178a2b0fbe16743cf97c108ee2e4cbbc8c9d0d0a1aec804876908125e14a678cc112be22ac3e9939d236a436c1d386cd25ce5b9a944c5830f5a1f7c24787910b3a5f5c4c3876b0ee21dcc3d18c9b2f0e2efc341838112a223e44af897b21b6320c2fe865d222e176c8d986cd09aa1b0c64e48c98fbe11e433092ad0892119c48688c9177e230c37a9288a55b1f7cbeb89870f46326c5df8683255a200a9aed0e712514296651848f0f224294236935d3042320c2c087b10fc61c9c409968b30464b1c5a18bbf193651b41c097ccb0471e8c23387f4b04352ac247581f930e326ac01c6dd0ea15d4e3f4872921a14d762428c36891f123c6505163a3ea058a8a2d16312f9123e2479807228a11b49ae838d0902328c5c987ad0e7a45344bd8821272e2efc860980316854e5e5178a2b2ea54d768a2848f303e1e4465187ad26ba11b461b8af1177e1234226838117265a049cb535d8f5a1e4461b935d177d607e8a29807091e328c3d6981f08da30dc57881c1091a2e4c39e914d12f62084325980b18ca2d0c29184632c53033cb1481f4b03f123c651859d303e172c2fe86630c2a2054851581f83f6123c8a28ca30f5a607c4bd88210c9630dc24d8c6530165d245a1581f88da45348b4979f8e7a5e7c641581d8e7a57cac0dc72b0661606615483fea28b4514c03976d15e1605e2ce8615102a604ec0b8c82a28b6054c09980730320e340e5980319064d0c9bd8b430cc62efc8a28b92b0336054c09848f0b3a185461b8815190611e4c0bc5fd212160568659806b027123c65158118e560ccac07c6cf26d1499622782eb0e424992585c65d16154d7623c844d07025a049ae9456af3f2e4c8c08c9c868b034c0768b9308ee1cf417683452299099e1658266891f6024852848f19425e7cc06c64b18c94b763d885fd0b0223ec49685db25ba445ac05c44f0f2d602665098078c82323a991c3812646515ac02c1f303f2029c0ec580383964adab9fc38f2e7d600697e87350fd20bbc8c957ff92fa2492bfec1c121695fee17796d6aff3420c84387cf20c95fdea3a84d32feb143c3a957f38e2a14b429794f500715fc63cf86aaafdf4ee433257ed8f861e22bf5c72710261fcabf4c26d074d5c16b929704afcf143c2ad576984b65da2bf1d7e30ee65f5abf2c1cb2e215f8ebf187712fad5f8e0e584450e2a18d2bf0c049008e0f32befc2fb05ee42a2beed75b11855b660ca96d8acc71ce4b3157db888e5f663bd8810afaf1c9c3fd57d58dba4daa871c48d21c55f4e276936b0e8e1582b41c6dd2d061aa2be8c0ed06bd5f3e3318d04af9b1a0c87557cb8ae61d4abe0c7df2f815f262309188af8f1cf48a64599a362166431a57c58f921b12be1c1cb2961447e246911ea36b05cc3e585f505aa0aa4881911b034646d40de93b6a36b1ccc3f281f10472031c1a9928f027246d235dc73902e61eb43ef87cb228e0ff41be878705261aec26a85f6a907230ca4157c18eba1da490191bd290725f4a4157bfa2d240244bd475d8dfe1d72bdec57d22055eee79e820d1fed5ee684190790b563e12b1dc1bf2c755ede3b885f6af6b0b4c1bd5549aa9249b2bd9d26d06a249cabd8c1cb268520363e1880caf5f16844b957a98e665ea2bd6c48b101d5eae3d1927caf5311843fc57a78396467abd2d0851e7a087c7d957a389160754b8757a18f8645da8dad15723695e7eb9b972daf3a5cb4939574988c65e6a868c52321a246c42ccc5970b325d2438b579d8e5215cc9fa518d8ae646322a5c5730a3e152abcdc37105de460a49ac57312694c66136879f2631414633d9050a71b04740c0938caf331184b195797834a096a955c489255551ce3d99472af2b0e140a7841b07915e4e3d88c4b222d4d4e39a92fd26a55e463cf872d0d615c9602580490d615c16b829724af1f09140f7578d8916472abc5c6cd26d55e262498810af0f18548a3978599824aeabc1c59921a15e0612f8330aeff1ca4291854caefb1f442d38696aef705c42ca8138aef31b74a0053598d0a4d628f5c7cb23d55dde3e59290aeeb213c4775773833246babb8c1bf26855dbe3868788aedb0704ba5576b8b0251f2bb4c045008e07c295ac38725695d9e281882aaecb0754b7157638d9a12bc35457618a0615a2221c487088522264448870aebf1b34a00575d80b60174365487390e609d2badc7b306fe16828f7d1ef0ad15d668b0855aaeaf097c201575584be0acaba9c45922b55d161bf9744aea347f412653f9814203ec9fc538da71a0572ba7c11f0279449e893824cad8323bc46b84b8a8fb1a14b6047bb8f7651f2ba6c88b10395b561c796d4ae9714a4319574985f60bdc01c5375891a4dd2ba3c71d0d2d5d163c888a7125a0ea42d487d4ae87312cb7f57418b221e22b9fc3910071445e3c89116ad7b14a4b6882f72d795bfe3c896fea0131e44804573d8f920abc201573b8e66151288bc7b1222d073ea5896cd039d5ce609d81f6ae6f0704a5857358dfa480ab60c7bb24054a6e149840907fd402634287af2dd93e861c496c092271f04362490f8fc6) (ReplayFast.packedGroup 6 0x30dc1c182e708da0f4c5a1839b092a5e6cc0644a5986e0b9c1cd8ca30932125cba284a508921d742338bbe894b5d142528cd78e4e1fe2252d74519ae323c4c3872719361f945178a2b073616740e090d10a8a42d42cc8c65177e107c30a8c83094a12d420585fd20d95d1665183830f660b9c236879119420f4c5a182ef2e8a326c34587310c82323c8c9c7e923255e0eb4092d6ae8b0e0c23683d316861c64ba2844924c24b5cbadc96d0df6439c89f57458c8258a464756d792ea48dcb6b56298382192c63285232c5143ae01390eaae8721ac127570d8a525c34405572b8e561d42b87c157012a0a32b77c97d1d9a480a128c2510cc623ecbff56e78fba1e44205844d28ae5acc4b986ff2eb54dfe0be917d2f054ab645383a6976b1ca49564b39967243045da52ad809601142a55289adf21b2a8e7c7b308165d12875c08102ad419e16f911aa013139c2564e9d8f8e5caa74cc47b2f8d39962058e579cca5d0a3aec40b08e60e0c3d687e329061d74bad4b5d852a230c45783dc84a3198c9bf40e181220384957424f849e01bc12849718f8e16442fb85ed0d8605a4b3e490f8fba5e1a456c19902f11ef639298028b3f167c901463783825b922eec1c12e1d119629490b087a70bac227980b237210b2173c63705ce1eec1e982e70c6e118486e43d3991e160c3f0839b18061ecc3c8859d121e328c3de84650c2a320c2fe865d1d3224944be88fb125a480c2ee83d32dfd1ef64878ca305ce18dc1cd8c0308fa11ec5788b930e030be423096ee88cb323c31b839b180611944878ca30b061f8417386370736300c3d98a2f14561e44bdf8c9d0f8e2d745df841f0816395c45696ed0526257c36286cd2d2111961bf9009177d0b9e1738c370736300c4b88ca308e616742328615302511964b88ca30e0211946478e9d0c6e1c9c61b839b0f7a300a74ec73d0e722e4c64e80ed09da3a6e294856285cf11946478c370736300c4b88ca308e60e0c3f186370fca1ecc5178a2b0f2216743938e9d0c2a320c2c085fd1d323a6c9018529118625f438b914d05ce1cf421a8b9303565f7a74ec9710e02328c61b839b18061ecc74e8739068a327274ec63712e21c9c61b839b1806328c3dec4730f661e448a6897d125a43ac23983830fc65f0490184490d06607a232c97119463a7432e8c830c6e30dc3808cd70b060e6c60183830fc61ecc3c8872708ca3274a56936b18ca1b3436e8c9b0d065c2c8e7446588e60e0c3f187bd1186419c5df87a308ca1fd45a184492d25419e3f183830f7a230c34287b3081651b44568b4305260a545c982ef2d293a7631b8c3712e21c0466b839b1806328c23983830f661e442ce87271d3a185464185fd30462efc20f840b20cd3a7674e96ed12f6201c31f873918ca52b464e4cd78b060e6c6018ca308e60e0c3d987912f7e32749448cd7068b1f1c276936b0d961d1c14983450ac14a26239838325111c0661b839b180625c465187b30f222bc43808c8f255a198cb73570f8f8e13b4a4b95290bed4ab661b897119460e6c60191c512fa24b431b872708e60e0c3d9879121d64a2694492aca1d718dc1cd8c030f661e442a28bbf0816167c3ea47018cc21c024b8c6371026203a487c8130c6d1c0623883830fc6160c0d6890f0c561c0437e90eb12e118debc58ca1145e28ac3208c8f2e1e18dc578570f99420e6c601970f19461904647978b102a11f49cb8bbf083e102c835578b99425c3c651839b180630dc2399815302d5e1e8609763a8e625b2b87d8092ec630dc408877b03965c3abb1cca1300e0e6cadc8c830bfa167430a8ca110221de4bb1973730195d8e6418c0315e2056c2388fb70a5245f431a490f88e20e0c0d6890e96bb1e8c22d8b5cad1b1e442c09792a743491c942539d8f921b0a9a4c26f26d224bc1d6519788fe45328aed4d50a8d42961c082eb04de10cc8cb83ac91ef11e4a3648f58f924b722d7d36b0565123e2fe85810f2223dc496848f0b5d1bc640989608d7711dc39e82ed2741123ebb19116873723d42c186bb214a1eb42478c3708c20e34b1997c917262bc4330936312f645744c38c9b07361bc438e862b2d1a2d0a1cdd0a50fbe1eb43c88583091e1aec61b97c915e21184b198b930cc24d8c4be863f18ca261c64d868324061c9c3fd876b0a8a2efc496897f246e0e6c64e92dd190624d45a1978b26d10e6e36792b907361a6247ac6bb091e323c61b87bb88c25f8a35dc6bb091e1c9c2a28bbf07021e4485287ad0f76326c34187df273a319425a871b2196320c2c085fd105e24a447a895d269216bc1d196fea73b1c9c2a28bbf07025e14224939caf0b1c9c3fd877125d51eee3938a2f14561f7c3f2969d130e2d0c224846705d62efc1c0939d18ca1c8cbc2847708f22e4c578977903825ff464e859919061a1439c851b0b021eeabc2d7c10b025b9e8658c82a73b28bc515939d08ee11e45c98af103825d4a9ced7c10afe4baa8dac0ed21b7462c38a835c8d77323c35d846d0b0642943d687df0f22436c5df8381236a326c341895112f61eb4bdf8803229a1974bcf51b58702160c85287ad0f2246d4944c4492f8146d64c3848ea1b7123c804d73b119318fc6324831a58e326a35dcc8f091e160c5168a29214a1eb43ef879111922bc4944844908d2119c5a18bbf070220c464d86bb1906))) (q (ReplayFast.packedGroup 6 0xe0c3f1827d16964cd492c863d193555462c28c84a66b4fc4226863d177d2d2e142827d0f1a25f449683df0f660e0c3f18b4b0f52055492c8c91146228cc2c5945b0b8e17e428887d528ce1024b5a52598f1a1c6492c4b4b850a09f49f8844d12fe0f7c3fe842907a22f045de86830e32162cb778b752d0a503424c427da7e211343c6897d125a0f7c3d987a50e625c945a58409266a2754aa88643176e431c26480cf25b209f42a7852522f155461ef87b327e211345a584092aa24cd60aa9334aaa343a45de4cffa16a479c0f0973296971e9439897250f1a25f449687d50fa617e4366869f0d564a7435489d504fa2edc2628643177a162c36085c32df618d2142cb4b050a33fa97cc4a309992d2e650970716960f7c31d8c6d2f164be46544b4b87a2107c142970712fa1ecc1c187e319162f1c2c2865d08161e4c7349202850b0a14b8383830f6611cc4bd8c7d0f225efcb768caf0d065f54654428599425e7c0aa970712f6430c1ef847307062914be68409078a4be46548285050e2d2c175843503561ea40aa85890b8607cc0fb86110c26554297cc3830f6611cc4be897b21860f7c3f186830f1e480c31392f924b15f36b83979f02aa1ea42c487b3230a25f449687d50fb21e3c366863b19524a74636579f8ffa2054b83865307a2107c5e3840b20e15c1e64b979f12fa43a449683df0f660e0c3f18a43148a322c63e87912dfe160412884090816480c57c8bc70d065b44a068ca907121dc4b8357a98bfe339a67fc7fd102a322c67f8c7caf3f432c64b423981da08e2bc9cb570c8a2d92b7dc14b2fe55a063d296fb0b161e941d5c8a7125a5a041d54b518c7a19245a8578b8f4e055426492990b8e17040d38787079149663d481550d0625fc4be9237125a480c2bf93110b8e17e42579258ad931324b645787aca6092a96cc7a5253a132436692d90b7d496634d87d504da4962bc1c52326025b2428784cf094e18baa64c18729911d763d485bf0b86131c3ae575b84be5992a41c6830e36520ab82c793074d5bbea41851b0c5d5a9622793f0a9071f8c39e82ed0e051fde3d187f6a55b1e3c1c1840b04de51b422592ad118525ae3c99690928f14744a3495388e60e0c3f1843512d618bc46186f512a533fe1cd86010f221ecc1c187e30b96195c2c086152dde47125acc5110b8d260e17196a48ebb054c04d45cd895e171a1efc4490b9a4fc43ae83df2e0a2f1a3aec4492eb64fc42e6875d05d65a4ca4991bd0e72260c8e286570cb6194c67f8c9687bf112423983830f66520c49688af114e1aec3ae840b0f265a441d483a707be0f741618b5910a64fb25acc25d16b133fe29491c119fe339c583897189da25c2badc4490b9a4fc4650490d8a0a20aa37cc90d218a1be2ba2c2ef06e20d62b82c46316954fc63d9878d27e52d862e593ba96bf09749f882748b9b119c5af85cd0f262d8267dc0ed06b52d7e2e687930f1e1124b4991bd1306471417594930e72119c5af4ce198ee31e4bea8c7096bf2f045e186dd26d62efc32b8bba8b9b112423983830f66520c49688a72f8215fc2e687a116be102cb4083a896bf2d7c2338b6188d22c8a5afc44905d65a4ca4991bd0e72260c8e28b5f16c22efc3298bbc96c347142e6844907061ecc35d87e519c2195c32d86531722324c5778a2714462d846404ce18b9a11243d9847307065f0435d87e5191e28ac5c98c9d145e161437c8c8315e22d86a5284ed01da592c2b14b5f88921ecc23983832e0a5f025acc88b10fe0a6495c82728b9b112423983830f66520c457974508160f74149892d2d221f542e685ff114e0e9c13686cd0eba1c9cbf88ce108d22d7c5ac92b9265a2d82670c2eb04de524c6708739265a33eaba2c4670eba2ee2b40c7d5027646122e6c4490f6611cc1c197c1290624b445788a70eba102cb4883a90faa0f7c08e85050b9a48623aec75d08921e44b4087b3070611ccbe08583192e5c162bf90c88ebb119c3c8844908e61ecc1c197c10eba160c2c08bbd21962eeab73c4ed0bed4d865de8bc10b064d82b40c7b327e70e0c23996810fde5d6cbc1539785de0d6a9b2c091011e108a18fc311063e1c5a933c68527e6499a128c47d04a120c606385250a990f4e397915707a600e2261c19502f10f4e261854687370e6c60182e7a6ca323c1e982e7106218fcbd48c64a6cb0b9c3dd83d285cf3284c0383d305ce5b9c21c9365194620c4b8653659942601c1e982e72dce10e43d9846d26ca3a644928b93090e2bc485a866319054d96b73844907a625f49cb91cf177d2326179837a90630f4c4188461194260341e982e7194220c421c84370fd6601c87f85230f0618d2418d6e710265b9c4188c8f19461ecc17383d32e0a2bc42438b931d3225f42c187e10f224d9446457058b061f843d982e708da1e4433088030c7e25f46329365ae7659c45df879f26ca1a0c64d56e7b01220c61e98a2f1456456a252c7250f4e5c121e9d6e7089212941e98c3707060b9c236879108d2119c5a18bbf081651b446188a7074e09bc41856e7894a335c1e944a587a6204c2525629ac5251b2836c77910150f4e6508c3707060b9c23683d316861294836844908c62efc8688af109262e4c9af9629a39e230a868c40b0fc65b9c37986ed2fba46ea836cc3707060b9c836980708da0f4cb148b42a0db) (q (ReplayFast.packedGroup 6 0xe0cb9d8e5726fe4c64a5d8c7f1792162490054bb84a2395c5e48cab255a2d329bfc4692f354c661288cb0a403431c96c826d2402257a956c71d0d9e4da4a3192b8a1a332dc837c4492d2e31fa766c8a7125a0e9c98c87d696bb0e0c5ae8e989cdf1de43174e6985760a6272bc40b179133fe1288c6e99c31cd4b444c4b84a232ac9568b4c8f7f15cc2ad45a385ba0f12173cce10f7e160417385a319fe1e443d983830fc60f4420f8c4b176e192c5e34ce18b464b1c3df85810b4633fc3c887b307061f8c1e8841f1cae312c5e086832d1a1b3ca5d47bf99c20b9c3df864b18c11efe6708cff0b460b9c5dd840b07a2167420f8c61191618fc9638c81190a12d4b6684d120dd0b9e2d18cff19c21e442ce87b307061f8c17386150c0218e47668e690b0220bc4a7895d11fa5bfc3df840b177a5cdc56c4e6999fe33847348641177611348688c812e6e2bb2734ce570b4633fc6708bbb19164544963927d08d232143b58b3f255a3996236893e9caf168c67f8ce10f2209443d983830fc60f4420f8c8d17921604625c40b2dfe39bc62545a38b4633fc67087910b3a1ecc1c187e307a2107c72b85810bfa0b9c30a86451cca2eda72bcc610c8a0e6a2d1ccff19c21e442ce87b307061f8c1e8841f05ce185430086391cae5cdc9bf85a30b0239a47328ad89cd31804b1445a38b46338417386471026322a72bccff07a2107c67087910f660e0c3f18bbd1902102c2c08e568b4733fc670879104a21ecc1c187e307a2323420f8bc90b02102cb7f895f218620844a886830dfe1bb46559457196e39a44c384490b4610ccb9b8625193133fe17386470c8a33fcb488c6d2d4b1e8cbf5569185ce191c31c860119c2167430a83d12e76322c64b973726fe2be4b14c65902b63efa67fd69119c2094467f864b2c5210a41e88c8d18de5cdc57d849926fe11c40ad8fbc99ff5a443fb8cfead231e9c40a562984a2544664c86410c7e32dcb9d8c6ea9774b945e153f1869a5ed29e0d7eb26c31dac4f247f788ce1fda3dfc6590f7d4cd63238c6ca6071cb4b9252eb8dba1ab22d1c2510b454b6ea3192208b4754442d152a581264c0a92cc0ed0ac5493e38487fa99c3432c67045a38892168a8e2d1b91d313386670864705cd338667091c52956325a8e6c9211039471631c82e69d330e0c9274cff84a232da670c2e704a225c631c8c988b4709442348467179258a45a643df823a4f021a2c2ed085909f63e396e684a309f43938251238a0d1417385a30f663a64239916907be25c43fc43458b4609f423987b304a23a648b491c507be254c3d087270fea25c46478c9d0cba1984641834515e125c632d86530cae2bbc6498b91190203b4be9495398ea194c63946238e1242b22d1c25108e61ecc8a686fb0c461e442d1462384a24714239916921d231e463a865b0cae2bac4b88c7084fb1ecc1288e9904fa188c4a993f12d4a11343208b4117222ef4ba4864b18c5254e311825112a64712311c27d0f22094423987b3229a1bec2d1427d84fa188c12891c512a65a945a186531681254e6508653192d188e12884730f66453437d86230f1a168a311d0e918f9168eba585290356254a13ec7b304a23a6423991690ffa20542d1878d0f1e32bc5cd827d1951168e3fe881508e61ecc128914d0dea3a648e283df07061f8c67f88c5118648dc901857f0b46188c8648c9717225fec64845a387061ecc2398251238a33fc3f1914d0dea230c90191690d26168c63a865719c1168e3fe881508e61ecc1288e9922d2471487486230b4533fe8a686fb086a06ac312974b192e323c49a8b4b8c92318a2d1cc93172209f61b887bc84a309f43c585a304a11e9e393854484fb09f412887a30b470f7cbeb427d88e625ec861827d07061ecc1ef897d04a21a7c2d1892d05ce18e430087d508162c8c5de82eb086a5f5c0d587710c611a7e39390ac8b472cf4a368bb884fb094466282510e6a0f7c13e878b0ff509f62d1862104fa25f449688af12f611cc3d983830fc61a7c3d393612f7e5bb420596910d060f74b7f86cd190a3a7465247a7925a22bc23987b307061f8c5dc8c7708165a4434192b907ba1b349018c79052616149968c708d3f09441ef89868b4709f44be892d0f66168c6398bbd08161f543008c8e8b47094439a83df0ff60a163b890c884fb094439a83df215909461ef87b3070610a414293f12d4a09f490e85a3167a19043258b4116765ab4b9b8b3f04a22b422d1c78d12fa24b43f1815524b22d142d18b410c862cec264929d25b617022d1c78d12fa24b42c592d90b3f2cec3248b4284fb09f41428b4b0b3e190431e8c748b3f167c6398647191d167e34f97830b3e102434f878d12fe48dc4be83df0f660e0c3f187a718ce317c34187192406168c2c0869b18c209b467f83c48f4f1fa43c683830f6625f44bf87e30e3e192c50f8a1d18ee1a0c901857f0e565bbcb5e8b8c8b3f1a7c3c6897d125a22bc23987b307061f8c1ee87d505263e843d38c6718be1a0c2cf47a78c96287c50e96d08d3f1e344be892d0f661e9c398869f2e4a1b343e98409239a4a943218641143e52ec62f51cd87be4732952c7a70e625c946398a270c9652ec63151cda54a1e1cb6592eb2e4d2d2e13e828527e211344e889d5177219043258bbd176e1fa439b91cd2f0509f614283df0f66) (ReplayFast.packedGroup 6 0x1ea463d8c9f0c8e5af29f9c44f27e55bb6175847908615b9e13e84ed25d24e3c0b8916a8ec3201440186fb0ec15b5e38a855906c15b3e3b8876b0bed5b2e43e88b8ad931dc43b596f30bd934562fd8d14ad7b1e8c6595599823e4a6e0c495988d7325cc4968975126e1ebc3c587730ed61ae494d87d2ad6b191c1cd56b389ce17dab48c729231d5a36579847918715a26a6a855c9217242c31556818a1613ba311c99b2382078c31155fd8f421cccb4b85c703da153aad8d2a905960b343e9555f815a0762a44c2cf2425519628b95b09e9f3d3c1028fc4a8a714a492c544389225612a09c6cd19fd1aae3d286aaa77f1c9428f84c91495464e17b9192a76f099420150db82e61f2c076848d21c6090486d93bf05520a94a0693b7291217c405984e10f0e0d744a58400a81b069404d850b0a2a15829dfc48d228617d4b4a84e705f65cfa86dc0ed022e045486d531989c21582957c7530eae1c9c40a434785a609941a382b0a38b216c4439412a30b027c06a4ecd8a22012c02b810b23ad395e82b8f730b564132625c4af0b812d7628f8a4b8ae6151a4bcc67120bd22c64588cb701c2310423089790d3e31fa4bcc0e1188222c465b8a49149a252464c863919452526bd38978927b206c43481b288870be40df8442921f1ca4b7087852392463a458c0e118821fb465193c30c7a191c64c945318fd1bbe22c81550f524c221d5c57312910e0e257813b0b8d0dbe90a94f284935324001839681c30944070836f0f1a2e741c18249169a1c8422791c50fdd0e0e23782e704a231fc3c683830f66506c5e48e992d56230c38c86ef0e3e24b4655857f25b231ba124c0e104a22e742378a4d14920b9c63f836f0f1a1fb41e88429092e1ecc3d4815508c60eac65588b108120f141e4826d0f0e0924b69923712ca46143e8424998fe292452683ab19561b3c1248cb091630dbc12882e718fe292452683ab19561c6434181550f5203845ce846f0f1a1fb41e88429092e0e0c3f187b3116232c412487d312ca257c91b89510d2e15fc2e6424998fe292452683ab1956118c0aa87a90732292c36686d70daa243c1bb893d2e124c2c0bf8199034e328c40a90910bfe3e247fe8fbd07be0924454493d878a0f24a34877b0d89243e39584c5902a1d421d5c46302aa4c141d59347098a4efa454c11d10590dbe070825107060b9c3d98c7f196e2e743d0920108de585cbeb8e57179211244ac8c4b16ba230c65888a70dba452c136970481c3094421483d101c21fb43c688a9083e395ca0d8bc906de11ac5a68e530e420bac860890f2d6625b42bf8afb21ce503498c893c86df09444548bc901c2506c72b82e718fe1e341c187e30f661cac1b78c8d1d9a1e9495794430b0a3264b648c6f216625cc49696810d9a25aa957c6850dda32c43f786dd12e6557c3554ecd84a20dbc64688a917920384a0d82e718fe1f8c6558ecd0b0a46ee8748c9886df0dc4395825101c2293452482e718fe1fb41e88589237632ac3d288150eaa1d443de86e70dca0dbc04d81510c26170a8ddc25111522f24070941b1cae49844b9892d12d64ae4366936b19613b363c686832ec64982454c25105ce31fc070878d0fda0e0c3f187b31152323476691bb169a1c8417587ef12e625b4873893d03564abc2bf95fca55f20bc9ac8683196232ac36e929d278546eeba487ed278522a612880e10f1a1fb465188151d9a22a45a6872105d65acc57d97fd0c7a3262454c2ef08c65d244548c6f19565b5c8594ecd8fda113c5a69749278522a6177837108c65192070c33904a20e0c17387b307a231fc65b87a124021c9cb0b8ca32fae2d343f98e57179211241758793115203846558c8d0bfe1f54766895f11862294a3691bb074e11b457d826d22961b9c36e874901da4abab14c51d0e05585e233869eabfb16143188c98aaeb452ca6286c4a8871e4c3b489511156257ca21555f914e5fa2a5dc467130d510e1d396fd0fa5506e2268bc8a7b34b0493046f988f21be25afc2bd16bd4dfe38e980ea31f1fac8c750ff8fd243fa9b4c0a32bf94d4e10c93d8a65b03dcaaf524f8e52152a925c7e526a543461c796ce99ff1c749b4426384c655d24bcc461039611143b9924f12f1291e029944292cf1024a0d48938586585a070c25119fe038465b43ab8e62118c0aa9305050e0cd49a384c5018a1a92070c0e12c824342070d0d10b121e8419c82510f660e0c1e887272fae15142248e5724960baca5d83ab0fa6257c5268bc91956430c452946d23760e9c1d4846d15f609b409d97f10d62170c3a486dd0dce184c070914e87571c8c17582510e4e151472b87a12fae112490085890f660e0c366937f1496291c5e48cab2fe209b4a6283ab074e4cb444988ab19620c3418789670da21b4c07e92a90c0e1f52a5dc2eb04a2395c19c87b307064dfc454ca4b148e22a45e4537f84a2328a925c25124022d32837c71d26d209bc9254cff99fe09448378c6ea40311a439a90ac91531c7413783a7115222ac91b889512ce4da4942830f0faa1b5c36a80fd0c0e4aa2837c251196e0b9c12887b307061f8cb9d906f1cae4dfc86887a10b1248045a68bc91956312c175868304de11c41d583a715f6230c45197fd127a20bc98cc6271931480636e929ca1a30b9c1288c7e99ff33fc173825121a232dc17382510f66))))) (q (q (q (ReplayFast.packedGroup 6 0x1c343c1868d308e126cbd38acf13d22b244e68a1702e61f743cc935f070218bc54b88c328fa2a9a534d871098a544c3bb87850ede29a423597a70796078c0a481ed251a6114628986f07fd3a3e169894494d329a481d98711d1e1314a8998770e1e1e1422c9481088e5b8cab0837b27320444946812703e155863c1868b0d1e1dbc04c82e1312244d40f681272db216746ae85cb2f3a133475785bf0a7a51049fe8eb6a903544c3bb87850872591c1ff80872f6929a6a8987830ede4dec0f19647176a012c5678a690b8e192c5434e8f898a1a34348984931260b4c15983711d1e52040ef937aa9031e143b7846b03d20f2a747d84931261a3434882d305660dc4c389561098a61dc38787850ede0f1ca408cb7243a3a2c3a48e8eb1271e14c24877707fe61c4c40c197310162465668bc8b11f573c2ad588d86b6126ac45c091012a096ac3fc09301224532c24c81530915ad6b5a8c7eb0931ddc3c287050eaa045cc3f9849080662260cb9856b0ff1ddc3c2984907fd38f67078e3d060e353ac24c68b0e0a1a343aa87510a2e0b5c37458419c72382c1838d4aa9db0b1c1658e08898b53b48f98f31098953b602495130eee1c343c2868b0e0a1a44a76987105b20a2c1b8894507fe61fc0b99848a9db6224a89868b0d1a1a4426295df2fc60b74a76914d0a321c343c1876f0b7e18d4c2044c58e0a1312c44d87707821e14345876f1956433465b5887859604041b6586bb0d60ffac42c5430999620e346868f0bca13bac40c11530ad61fe3468691129a61c4a8987770f0a1a2c3b791f306364ea41e481272db2562cbff928cb0fb381c34a8e28b0f716e4c285847aa261ddc3c2837106ee0c844a2984707fd61e62e28c7eb0ef1a2c655868d30eb32c43678cb4b0e7591c22258718eee1e14346869108022534400586f846e126a898d1311bcd61b60f381db251961aec2b8402b0d318ec69558478eee1c3c3c287050662619c1b883770806126cc23816d046e4a32c33c70f0e0a0cc41b88377128961961d1942e99b30104163921299a3334431e8cd899a3347c3248cd0a5bf1c3438292deb0a71a443479852b0c71c143b787f2b0c3119c745585f870211341d35859b0b22f22c2ecd910b5638fac2dc7050ede07ac3fd585984de387a726ce211c9a0c1c6af5857845a096ac2ac2d71289614e36091b0b0a31444b18584fac623aba562c7770f0a096c1178ac4b09b194464c584b83c6052c0f6928cb093592424d58478eee1e14346869105660ffcbff849ab08b1ddc3c28351069e0ffa18dc68b0d220c6cc21c2d905156106a888c7eb07f09bc710583d8e1a1e143829648a4bb0e043cd82eb04de4a1492e83a6b0771c343c1868b0e0a1a3c3b7850f0a2215342e184d086df37d46a98dd901f606241b75839801e5a9aa8ac12f2a2959fe276967e99f333e464f58378a2e4532c1ac70b0ea160ce07d98318312092a67cc39b19f160be1cd8c74a4df4644937582d822a5c628ecc51523b160ae1cd8c9eac77414c81683071df14e562c487a127294a0e33c909ca3230224941848323220b54b1d8426b053144cb1056f7ae0e1f52937c4830f960e3493781bf2dc25bdac13c3b90839434eb9f90d2a35b017402b851f235945063d79140b04b1f04bae5173a31645cac10c50b0a2a156ac0fd18b2ff64962ac3c0492b0d605e0a0801504e95bde0b984832dc65f7c17f96f7251e09f2c0ac05900ba17da88ec77b22394a8e95180d6afb31f2c1c78788af475f64bd14a1d943a287c04d483f813e20fac09c5392b4d603e0c393bab01b0f6414d5331824e4cc2affc05d2bfd602e28f854309461572931c7350ff544fe11995288bbb16442ee469b92f6430c4be88a712fe225491b871d05d60e04225879b04de33fc89f830d074e5af41d6869b09fe0b34931547d8b0a51f2c04c18f2425601e22782eb08ee600e39e89768e03121c3805393837e117e39a845f05e64e4c3fd57ff87fe08cc201520fa41e136abf8c6dd2fe15fee28484ee8eb71d6c3f7576f8fd25dbc31a52e18b021edcbe048078f6a201a2c1c58325c15fa629580e90ac54b7e063854ea2bf1a0c38c915f24c14536346868b0dd125de4bb914d0eb64b7a8a6d14d0eb225dabf1c2dd05155f7e1c982fd088d5f761e397d585aa340abe9c7a3079a0f2416d930aaf9b3ecc1028f3cae1b5c3421c880eaf7f029c01c57418fd25d02bd3c7a30092011c1e54f438aea3d0a606c1bf256922c64588c0cadd71e8c0458049008e0224b75579f95ca0b9c56f578b89aa2d9a83bcf810b5a41da3dfc51f0f7d1a5e61f82e7181512ce25986d50d2d5e0e8ac8c808c5716140d6862aa37346e493051c78f62471abbec44f16994d563959354aec7098418046b78f5e1adab99c4012e7a126ab79c72916b95ad63258c6ea32f413434a901498a3042c1a797b4981f192c6074c4588ee11ec5f94c1f98a2094460f4c118e7a465a3d4cc4504a230423d1d6b50f461ea43b897330c7a5bcab99c7a918e94576394851f01da15cc8ae855cad7b0c3c07e830cad6b5af4b5a87a38f461ea463e8285192e18e465057278786100ab92c1832436058ab83c60107355c1638c87ad0d9e46cc4bf897d246e24b4bbe519d831e09548ce8410adff432464b56fba192318ab79d0c918e55bbe1d5979d24da24d40889170ad7b) (q (ReplayFast.packedGroup 6 0x37d4c5c82c104ba0a5c44188b31b6e061420858bf9d4e040c0c78e1304ba53941608053052e220c40f98b329c562e61cc91f31c260e8cc5c58bd8d1a021402e951313fe49dc75286b51d5d27ce753870d0e0a079cc368d530a9a544c29c89f2800b3a9c1608053082622cc45c8883052e001412e91a11c26538c27a804905b243ec75258bb87a20f641ea8db71d26065c1168174b1730e7c6cc81e91ced62de0f58e76b16b08bc8e158ad8e1a1c1444dc5471a311b46c5684090526056440083d90582014c2088415316a384ca72825d07460e7c14b8d991cee220c445889b0da203ec0f68d528da31a2c346882909e20dac75786d10daa309a1b5d27706d638fac56c3d91166215c44198ad002a05741048eacb16b0f6416080530d161a442088415073247cc1478f311c7e0c0c757810106ca227444398ad053a0014368882ab1671d2475858b1a4120c0c05d58af8236376408f81251b3236dc0238059251962b616083d9052d62ae0de9152b14f1a3434883390682629ac54c68d0d220354ab28339314f0ae471458a5992209bc5a058a3831e0404bc38364b14339b470f839f1d15627e07a81011ad961b6023986cb13b28c467f89a6b07f011cc1f589b840a3592c49d893313307f40ff8d62b12f36bc0938d90b12b0f6c6d856b58d1a1a4416982b4a3b75ad402d91da989331246f651db8e1e121c8ed96b58f0a5ad2c49cda90422359ac48c0470d221a3c0568129007161e611b8138b0ef1a3434882d7056961d607a80d530e747ecc37c86b049536b66d68dc30d6a36e2624cc491bd15466a8c8da2b0cf07a42e158618e0a1512c2ed84f1bed346e68d85050a063aea68dcd1b1d95616618390e4b09f37a435a8e02b093170cb18584789fe14147555827833e609ac1fd84b22692a3634686911519292e3868705149560f675286951c2960de70d85ab1b19608e6a98d590b5634f2262c4c52c915e9e3fd8814ad6b5ad4b7056d3a262380ab5ac1cd03a2454ab24c8b119695586c2e8e44aa231c3c3c29872a9b308bc87a535d99fe4d74a3653d98a3249da9cdc2e3306d49de170914ca4131a2c34898429593354c29c8ea6898b131497e868b0d2232d43468cab30ea2b2490497e3169a4e6c65193d924ee2f241378e170cee386a93bc4c519461a2c97e87850d2249daa0dcdeb060a37c29ecc4c515924bf43458cb50d1a32acc3a920919621ebc3c78b4d0bf214643e8914d12ca025491b967d19fe585c5e4539b898a4bf43458691196a1a34655987515924824bf18b4d0e8e4e6cc1f8bc8a73713143829822a4131a3465887af0d1632ac3c784c525fa2d3438e8e49273617e43e88965246e33fc9048698a737131497e868b0d223b2cb838c7f2736387cb0b828ea7374bf45a6868b195609bc904c30530c22f22564c68d0d1632acc3a8cb51592482408a81191c064e6ca6c8ca2a4131a343458cab30ea32d4904939b8bf21a3465887af0d1632ac3c784c525fa2d343c286910fa2328c4b2923719fe2f2493bc4672e764774637864518fd4826564868d0d1632acc3a8ecb24121d3465186771d854826564868d0d1632acc3a8ecb196a131497e8b4d149229343c187050ede1fd43a78e7106360b7c9cd8e1f04de2f2420d809b0a1e5c1cc3c4ac9898a1c143b787490fe5131665b868b0d1a131456482e30e1a1e0c382876f0dd260dca3e85190b7e151cb5a4ac9996e2b2426298770d1632ac5a6920915026162904c68d19621a2c6558ac92a22131420487850d221dbc20c8cb505160f3495c844927b12b2638687850e0a293452496492a22131420498770f0a1a2c346876f195632c45648cb5257225944af923710425b4c930826d08920f32564cc4130ee506c7458ac91bca07949044ac9b0ee3104a0d8e8b1592380c0f59208959361dca888da3023e06ac74584c515022924526830307a20624ab08afb24ee370c564950302ba520432588591aba47b49a8527794922934386870f0d221a3c0b68039018a49daab0c20103fa3a841f48dc2aa235584262951130ee0ee45408e1f0d1632ac5e4826f169a2934023983caac31314a8883b903da4822a88d8770e1e1e1474595112ac2078422296e3996e506c6205561b0ee13145408e1f1d161c3c3829560aa2361dc74584c50e1e1c141dd8cb71c3e5444ab0cd5d066a0c2c5a65511949a011c38787850d221a3c4f384451882113c5a68149018a00e2a3ec68b0d1a0b8ca3e548182220c840f2846b26f65c62a3ec5130dd14826262987707a21ddc38787850e0a2a049048cc128fa0cd4198986705be46bc1b8939b034e06646d18ecb080e370c24d81fb2a0616742d5984ea8fb11ac65b921d1d1548d66688d3098a3350c6f583071bcd273614583b70665131626295130f0a1dbc52489cd0796055463f98532a212b3e16b82b295931e0c38787850e0a1a44347833103da03140f29234939b32dc52484c5139a544c387870515920cc40678c6f30a6190c64c4ac9979232dc3458cab30ee2d3467f8a69924625cc86049cd898a544c38787850d161c143b79871139a0f1c6558cb714922f2472a812722a629a4707826f169a031419a4a699792292438687850e0a506c2288c412c922d3250bcde71bda0e7c6f849cd94d211744e649e98a3245324e6c7850eee29a4262832130ce0ffc236837130e2) (ReplayFast.packedGroup 6 0x5c22958c05705be48548f6868b0d220124540828b27520e641818d5327ca53c40c08dd92a2a36da614d21510f20da47148e131852354c950d2a11cee0c2ca7d52a19aa6485443c83691c5249dc8f681df1bb22b24adf4c2983d662b46148e76a4ef3a9c3458691020a03e407f81031c7e35dc6a98df503d64ea4c568e771c2630a618194fa86d3217c75382d5128a0da408280f91c7e0d3c6bb485f89e24c821b4c369151a0fb46db811d030226e41e8803f18524a821b4c2d5128a0ce454683e71d260fb46db927710be2174450884506d238fc1a78d77043a036a1b4c2d5128a0ce43458691058a384c145830306d1485642c921524ef2a341f683e707a236dc749950504423ab290ac859007e38a4029921524ee36dc0c092b129ca209c9fd98a71d4d4fee71492771b6e0604958803f00a62164a72882701e24854c5993fb1aa603f407d94e6b167238428a85090a2e3aac7528eaf0ba61ad426e58a7820a040ca73ce3f1bea0b7c98553fb808a38a493b8db703024ac401f805310b25394413811d02761ddc3c187850efa1a343b798a71d563d2c94a8ea527f655141ed8e93175a38fc08080f71bea35dc02b80a503ba539ac53ce2924ee36dc0c092b1007e014c42c94e5104e30a40d3811d0302255c0b081fb07b63a4c5d698b91c7d53966db868d0d1e13c4990939b1d5e13e475284ef0aae172c7568d77043e255a990c68b0d1a629a93bd277264238fa93bc70f06c662cc1ad80e503325394749870f06c662cc1ad8237317638a415f8053007e1a2c34698bd1bea062493b58bd83325394749870f06c662cc1ad823704b562ee07898b98202096c6fa58b3a9ca3a4cc5980f101fa040407b8d531bea35dc052822d01dd62ce71482bf29ca3a4c90a8e2900a600fc345868d316649de41384f124ed62ce3878189031a37d4755822d2a52125495a841eb14f55cca7154e59d6211b490a877710225392c30c22b04b5539620f986110294c860cc9709242b38a4442886d0eee1a2c34883d1242a0fa440884c51d624c8475782c329ca1ad475298a7052e097470982db05164bf440a58a79d261ddc40884c51d620664387878506720d0419d847f08ee35dc71f82df02161d34c538447315308c496158a79d4e2b94502822b2bfe37d4623818930d7040c12654e59d261a3414e829b067611dc12e8e3f1876384c8f992f324114c86758870d0d161a343a395730a1a156a958c2bf058638fcc598eaea4ef611cab98eaea42b0f4442c8db7030204740b08c299d5a2ebe2e5868d0d1e17442eb8eab2d023a925d6cbad1aee042c1a895571bb208547564bad843e3ab2599c0530586209a4dcc05300a238a41f68db69003045440083d907aa36dcc448e9290030454002840905261c34382876f100262ccc5e8eaf0f9e3aac0d298b9238607ec5d689b91b6e4e346cc804703d2079c0ed8e770ff654442a791b1166632ec0aa91f296671c3c3c287050ede0f1c19a921d175d26e6116822b1d26629c6bb4801937249dc59982931372200408a8409175b1ddc3c2986a9667384c20487850d161dbc614921506ee2ccc1378bad03d20f1a93bc9b91c26097408a800506720b041bd83033172104cb658270a42b384c20487850ede36641e592149003384c20487850ede06740cb8d990796200490ac3a3175926e616080530d161a449d491f31aa60e6420988b91d6200f43a4874d1d4e538c07f91a0800b3ac493b800502fe063c0c28df51b6e0164093986d0456470a002c7491d5e62ec93b840905261a2c34689b91b6e200490a80f10da237d40ce8c05180e1b3c3a68004a42b62ecc5f82c100a61a2c34889f324124ea41818d53007a209c40f91ed11060a5c00880ba93e7014c90a49b9b17662fc93b80470582014c02c812722a602744dc89f3242b384ca72825d256127ce34586912752354c01e9215316126e614987850eee10244dc83ff24ee065407898c330ae37d24dcc05924ee011c0939153317662fc160829300a61c3c99889f313724c841b08b7aa64302941158d5301f637d24dcd33103f60164023812722a6027416080532642039c11589b9234637d2990ce930526014c3878d7706c262a44dc932093e707ec02c868b0d2208dc11682331aee4a346fa8dd901ea4ea44f958bbb17e49dc02382c100a61c34387868b0d220f441ec83d51b6e3a4c02c81272662454cc5d81fb046e08cc05b8df51aee37649d4818f318627cea8e94e52641001675384090f0a1a2c348876f13e60e64002810301fe37d46a993a903d60f1ac5fc2c11d62631c6db83d90e92631c6db807700e63abca7184f91d4a155c7568d77043e537606d91c5108549de20498c1317e0f646db94dd09e2611c93b8eaea9bb537475858c381ea03ec6bb8d53046e0d4405280f101dd5376c618df508126304c5f83d51d26366470983a30f0a1dbc1e5818b29ba0b04029868b0d1a2dd45e08bc306a235dc07a91a11172105c3a486cf1d5d631ec2387491d5d611e278984709f26316c418ea4b1871024c6098bf07aa3a4c1ec98811b6d63063c2876f06360f248f958bf9b32062c1608e1304ba0e8c14b8883116722cc20849f3858247cc709825d052e220c45998bf1bea62e44f98d99031610424f9d1f3317e37d408a819d04b647ccc5f8df508126304093822b13e563068f98e13317e))) (q (ReplayFast.packedGroup 6 0x62c09d803f0eee1e0c3c2877d0d161a443b783a30742384c73b804931823cc4938828f225a0c9c71f8eaf060638a46a980fd00a653c441b882b2806611c7528557252500161908e5d000a37d409083a103be39da090c32102761c343c187850e0a1a44347876f0242354c3018e1307960da473b95090616268c4cf86c10b8e153c5948b270c7e2c92301c0051bea0484190813b0e1e1a2c38286913182180c14781df0665180e190878502761dbc1e48369800a30a2090c00503ba37d2002c3211cba062c09d8005020203ec07a8e3f1aa635dcc60804503ca015ca8a8e551d5a36dc5d7820907bd00161908e5d08aa062c34586910242092c1b48e93000a0e641d183a11c2639dc024828d24e20a3c896832701220c0c7148d530c0602ec04e809f22a635dc09795571b6e0ce43684603906e20ec450860288ab0b3c16589f2800b0c8472e818b0242092c1b48e9303f6095434686910d0220dc465889d10be11544a68e29000a0ce4b2f8d77041a3ab222ac32102761e143b783cb1c2639740c587831c7e34e44d08d5303ca171c73b830508aa191c59349a1807e0c1c05d93e5134200449f388269a731c3c382833103ca0cba42fc32102761a2c34898c11c7e217c147912d06063c0c714836506720cf49618d7690bf0c8409d98c11cba062c01f87850d161a443b783c910be1044a1788b90016003c08e91a103ca36dcc238d531d5e02ec18197e290bf10e4024870f0d1a0f448798e2907b236dc02c951506b61252340c3211cba062c45b884f0822105c09e814307a2180408e8eab2a5236da090c3211cba34e4340886f10e2227c1e78e130c060e6409046038642397409d98c11c7e0b2c0c5803f0d161a44798828f225a3abc1818e2928060d94752833d0aae35da090c3211cba04ec3408d39079e384cc608e3f059621bc45b886d109a062c01f813d0286105c208800b023a048c09087b30f2220ac6db89510c06611c259c95f0fa10f3e43788b710da21e4426818b007e0b1c1d1965b027a105c208800b002a048c09087b30f2220ac1388275105e1c7449484b286d3083c75643219d620f3c71f83691bea04040c4885f064204ec01f87830d161a343b787471d5e0b3489b8db7308e468448291d51d5617142d4867919ea33cc367860ea3ab0c8489b8db7033204ec3c1876f0a2a171c30f51378642485442693ed0b3a16a475581a729f90da61b4813b0e1a1e0c382876f03be07742a785c70ff618bc65d4c2983be37d24dcc3512aad0f3e1b7832086d330a44dc8df5242a47b46ec83691aa60f3c71f81a3023e0c84426870d027a01bc0c6818129e23aac6db83030a2a620c2b1982d01da470a614d21523da37641b48d53079e30a471f43cf81fa0f3ca784c29937237d41cc81a3235d26e66ec83691aa60c8490a91ed29e60f3c71f836f8e9a3ac21b4cdd9023e217c1909215109a0dbc6fa8189027a0e645408e1313720da416282c913e738fc3a58eae93730c84039939b1d5e611c27c8db729ca3a9442e88450aae556c6bb485f80a626e45468e2886df0dbc71f885f316e047c90a884d027a0e641d28a811c25217e0d183210226011490a8879031a06047558db70a2a440c8f08e2905b6384c0f58e77060a53ea1b7c321008a047c90a884d05be0dbc09e818d03023aac6db851523c10dbe348868b2752384c1d298b686d30c846ec811f242a21346fa8189027a0e645408e13074a39dc1b48e3f0e9a107cc31948086d337d40c48dd9007e0404415884306d235dcb2b833d067e38a474983e715190da601f8df503120404415886f1bb24854426956d0b3a0114190813b0f061e14348868f00ae029401c813903323ab4101824d0ce653f47554321a42a21e409d803f0f061e14348868f10be0da4714805324ee0c8471f82bf13e637d40c48c291d26475419c833d1aee015c89b836f008a041c052803930f203ba1b7d13713e60da471483211c7e0afc029885f007e354c1e7836ea26f0c8471f83691c5200fc029921510f249dc15f89f31bea0624753885f18523a4c8ea833d1aee015c19c884d0d221a3caab80ad0126021c0478039023644dcb5395ef1d55475642f92a898530afc029833b25512eb629c80c293e70c8471f921510f20da4714927723da04ec38687830e0a1dbc4f98d5303ba616c2e38547236232ea4f9c0b9079e2b2406143cf8d161a44181830723aa384a190d21510f20da4714927723da27cc6bb83211aa6027c1e78df501760c0c90492a11c250f3e4f98d770642354c04f921510f20da4714927700a6217c8f6803f031262c470982bd1056210c06b820b1d2607ec5d681ff1b6e5c5c6ec432193e635dc16f921510f20da4714927700a6217c01f868b0d224ea40888e13057a0f3c19081e506f6376419c80a303d637d40c481ff1056210c06a43cf8d221a2c9d48e1313e60b7c1b48e29242a21e4426813b0e1e1e143b78e77079a0e94a7d83031852029c6ec811f027a06240c08df51b6e60b41e7836098531c3438285472e3927ce90a887906d238a493b884d00ae4ac47098c291bea06244f98045014a454c08d889b1cee4fee1d2813c91371c343828321113527ce1b48e29242a21e493b92b110be30a46fa818923da354c4f9830315924d424f9ce13057a042c16f837b27320ce474989f307a20f6c6db93218332) (q (ReplayFast.packedGroup 6 0x144caf64e938a26376272ece3f1cb939de33b952c9bb31c343c1868b0e0a1a3c3b78dd89cbb1c143a74e3f9c260012714c22b2db1384e287868b0d1e57b2400c68d00ae016c6bc8d811ad61ad44004df58eee1e0c12d822b0bed3766b1884cd0b86079c2a64d7788e6131268bc18107bd2dae38e844f24d5285e6cc825a8aeb034c002804b0f061a2c348868f0ede345c5b58df700ba141ca6a84cd0a6235dc59285751a8637fc6db96112b4e087c1118d99106e36a46f988b7310604bc6fe85c3262258940a8984b266254241478ded01360f4450b8193057610425b5c0050d161a3c6bb850f164a58c4266853116d63554ad381fb0b3a045c6ec8db9032e096a6ecd611106e213ca2893ed1bb6076c6cd4b6b8a1e58c4592811701a6012c5b58db780ba1ddc3c187850efa1dbc946814b0b86620c9494b6b80ba2dac6ccc1bb315535de06989d2965b079c5964d53845a589269cc1a5022e07ec12d48a9830222a2423c88b108d345e0698c28998f18942eb93ba985313545d7c70d0ac52dae3c1876f04b6076c0d285c296af0ce419e98551a8d2a361f68a8c965f1e0c345868f0ede134426685110b852cb6386868b0e0a1a3c2a684d1099a0214c1d8b29829661b2592c68b0d1e143cc424a15942a2c942e785d11b712c9675985d71b7d2b260cb95a09543016409786d095071e0c345868f0ede170cae949f3a78a02ea4e9c70d0abd268e28598829343215cba1499fa4f2454a4a6c0fb2b65232e3bb878300b201742f9489d810602148a6485f96ae2d445a946038e1a1c143b7860290032a84558863d158d180e0f381e90a9e1fec65d445580ae4cda20bc85730dd037e0939152800b3ab420b8dd90c4a1c343c1862f000a366434587050d221dbc06f92fd0a8a1fec14781e91c2637d4337860281bf1c3438284550a9e354c75684171bb218943c1862f000a366434586911976055406f828f1c26180c3378df503d239dc1858b5116dd180e68b8be504de2daa06fc76f0f0616fc0028d990296055420b8dd908aa354c38687050a9e3ab4312862f008e1c3c181950903d237d410180fb0cde50c49d68a9b161e331c0c798af22a62b2472e80df0a2a2a0a22acead082e3764312870d0f0618bc0028d9903ce37d43378c8e882f00146cc841703c2354a20bc0051b320d9c6bb8ead03b637d4106866f2b3e47ecba1436b8cde060c126436780ae6242190c68d0d1e5fea090c6092e0e1832002c0050642397409d82cb058e38fcc608e12800b001475383211cba062c0908db7023a0dac6a98417027a21441b3887d020a49dc71f8e2930e25ad220bc3211cba1a2c348839907460e847098e77064e0a3a1b5c1211b6e04740028ea7064239740c5813b0e0a03fc1b3813d07320e8c70998c11e621d4a1b3c11d00a23a9c1908e5d031600fc346868f1096214442b91a109e2538c27a8ea509de172c0b083d107b261dc7144121800a3a9c1908e5d031600fc02c812106d6214420b84551aee013c41391ed06ce384c1d19541027a376408d86030da31a4434780452f7d0d9e0028ea7082e00fc09083211cba062c22a8d77009e209c8f6836b10a20164348868f00920d9c1cc813d0236047c01c8dd9014e180e6a98ac92c210d9e190813b318238fc0278e5d031600fc3458691225a0a3c714830306cd11560028ea7082e0dac428812100b20c8472e818b007e1a2c34884551c7e180c70980492a2a376408f813d07320e848968f31051e39dc7148eaf06060c9c5998d5323da0da2301c36b10a2115471f80051d4e105c0908059064239740c5803f0746550409e8dd900160054a8a8827008a21e46a9830704e1115602c83211cba062c09d98c11c260e8caa0813d1bb2046ca8a82310112597cc228174882f0c8472e818b01e2041407c80ff020638fc6bb8d531bea2004052822b1c520d3c077436b800a3a9c43e836b020a03e493b8e3f1aee38a41b7c2d3069e25121b5c03f000a3a9c09083211cba062c8d080531c52002c1908e5d0d160dac8968e130746274a1b5c13b0f0a1a343b78399079650bc1e890f2824313c428084f5318a3aaa002c3211cba062c09d803f0f0a1a343b78455000a376408f812107320f2c09e98c11096214471f91fb113e0dbc6bb804f01ee4684278942f07a243cc714932d067a36dc1b598471d5d0dbe08680051bb2047c1908e5d031604841cc813d10a622ec09d87850ede0f2c22a868d285e0f448798e2929fe0f647498db706de62246fa436f800a376408f83211cba04841cc813b0f0a1dbc1e5818b027a213443698c10c0504860028dd9023e0c8472e818b024204f4426886d082e37d41b786039c7e040412582031d59105e1908e5d03161c3434686910d1e045c20b88011c525ad416998710566065c12d8173303d105e3018e13000a376408f83211cba062c090813d10a220e471f84171aa61a061838368882f38fc3018e13000a376408f83211cba062c090813d10a622ec428887d08aa1a0420b8305316d105e1908e5d03161a2c3468b2d165e4eac20b8e291d5e44041e898768d03180c387870503d60cba20bc3211cba062c36784168c07045c0028dd9023e0c8472e818b024204f442988bb02761a2c34898c1051a44b471f80951c5244041ec83d51b6e615c7494369814203f405d4121800a37641908e5d08aa) (ReplayFast.packedGroup 6 0x1532541c7830f0a1a2c348876f26220f1cb1880990515291e400870d0f061a2c3b785c32c625354bf348018212069412d8057009661ec38786910d1e089c7558ea50ebb49e401c45759bc237943e78dd08ae308bc40843b9828e05042ba800507721d742b8804b0d162ebc02e850729aa274c50b8b251b6d1d763c1876f012e0694c2445718d161a3c0498eae8773012c382876f165a07a40ed91b103ce143c3fd9631165236dc400414782823814002814707721d1c59644c7824a53221dcc0050aea38140a081471506144c3a48d6d28fa35bc347868b2ba61674266870f0f0a1a343b7987b034a501c6b08ead0dd2577c2e582d71ad20f2c1ad83a304b60ee411682291ac635941e0d5251afd0ee66b58d6f0eee1e146ba83ff06760f545b94147800a144c345868f099a0504025870d0e0a04240a383b9078206942a68eab04b50f060028141028e3a4a1dcc51330f637620a3c7471c0905067028575000a1e0c345868f0ede359c1dc95d3028e1d24a3e81411d62170a0a0c0051c0a15d46b381470772144c8a68ded1bd60b2c6fc81051b16062c01f868f0d16574c2ce8513099a015c025870d0e0a1a4416b82dd1bd2379c5398053078237f42a680a50072046c0a0885110a64684a9c911107b2620c6d443c18bf22a0a0a3c68b0d1e0ee428984cd2ba6015c025870d0e0a1a44c3d8dfd078237e42a68501020e029401c811b024e051c0a68da9229e3cc40c382bb05c60b5c1708de71bda37a46f5804107b209740828a4687831d1c1dcc0570772143c08684c70ae2419cc3d8dfd0d1a155c263836f30ba143cb1883c11bce380c3458ded0f9e3974699826f02aa2fba2b8c3c11bce0ee4263836f1bd20974346855730ba380c6fb84f90a1e58c40868b2500ae012c38687830f0a1dbc2e18ecd14e60f2c5f48dff0c5e07c46cc8be7015a194444944c78a1e58c459283c11bce1e0c3b78c51098e3c0c2e144c7964a1c3c38283c106623144701868d0aae143c086804b0e1a1e0cc3d83671cba372431a8ded033e440cc2e8b6d0c4a37fa1dcc7050ea615c4c3d8dfd1bf2380c33b83b91bda1f3c64f43b98ae2015c3478691009637e41dc80ff1a86029401c81271b5261ec6fe836f02161ddc3c1868d05be446c2838df730ba17cc2e98c8687730f046f3836f1bd20974085857130f637f41b38e031bf2140c164804100ae012c348868f0772350c05280390236049c6d48187148e0f441ec8ded033e5c221dccde900a63724c3d8dfd1c0637e42818de705920104345868f01420ee441391a123da24142638ded2bf213442ce86772cc1131e70185031bce0b246f4805300820ee4414888b0172097438782df2236141c6fb985d2a6e50dc3ae83d10672609ca5c837a877337240508de930f637f40c981871bda36a416f911b0a0e61743ae8531098e44d41cc83b927ba0c2c6f8475d8d1a14e463445719c0637e42818d8b0ae2350c07f8b330eba062c0c68ded1d9a37f23aec3c11bce0dbc6f4825d00a6380c164804100961a2c347882723da213489b8dc92b7e1d749ed52098b3a134289bc36f1bd2042c02b86910d1e02b4a8a80391b52046c52383db137237ca3aec59d0a6213422b8cd8b0e0a15c40c5818d1bda37f476687528ae3015c34786910096029401c811b1b1637e470183c11bce0b243c1868b0ede15c40828deb06de37a412e913706720d448ea9209027a212c44194370eba37da904c3992ee629ca8eacdf31bce0dbc6f4825d023602940838d8b0f061e146d4813907b60794a168df110964fea89bc0570d1e1a4402580a50072041c3c1878501de44dc6cc8138a26f1c34346816f2eb115c689b80570d1e1a4402580a50072046c6c58e031bf2140c1e08de705921a2c2b891d509a115c670183c11bce0b240208df90a0644dc41588ef00ae1a3c348804b014a00e408d8d8b0a6215c4c2891d58b3a20b22b8c5031bfa19dc2b851378f061a2c3b7805500a237dc6d4875d8a0e5354c4185c28783380c38283c10eba44dcc608752a26f380c1e0868b0d220d9c59993a9063607d2599c7050ea51d7670183c10d161a4416d94db05161c349718b2e8783015c02587830d161a3c287810d2c6213341e082db1502026c0d3875c8783155c6fb84f9164a350c01e850f2c62167434586911bda44dc1819209051e44546f583991bd203f41848df10782362c0c58143109a2cca89bcded059e155c6fb84f900aa1a2c347850f099a14c45928d431cba61ec6c598c1031637ac07e90e49cbb1a2c347850f099a14c4b18859d164a350c3c1876f1bfa170c1b38dc90142030441b91ff2cc219ac6ff4e058aea39747024f03b0f6362c345868f099a14c4b18859d1a86012c7818851107221f406180c101fa00446f5944d1d9a37b2781cd8b00ae4fb46d4951503e13ace171911a9d632c94287874b1d62350c6f580fd0d161a3c26685312c621674c3d939b1b1637b40c580c3106e213c0a183991e6229ca758c68b0d220c0cbf18c509d5f1334756c70d0e0a045ca5a4eab8d221a3c02b80a51d5939760028e5d1d56045c0d296a304b6360c3bb87830456584a755c51130f62cbc025870d0e0a3aac2a64ead9d4a00e2755c70d0f061e14348868f1b06015c052803903ba3a9e09c98830ab53a963c187850456089c09c4e5d800a3974749868f0d16)))) (q (q (ReplayFast.packedGroup 6 0x620c2ae4dd5823e07fca914be982820624002814730a216742888d6f1aca35ec6b48d63058e620c6bc805509ea2fa26dcc005028e61442ce814102b236e2450c141031200140a398510b3a016402e8dd5114236e608e95233132626a450c005028e61ec5978531028236e46b18da709ea2282599c111000a2c940a3851100961c345998ecd23ca475a6eac14116e600140a398510b3a35ec6dd82052b212cce0a08b330cf637526ecc4f5234137560a0800516662c9468dc66f1d7d2cce002814730a21674599814103121a4434593a930f639540a1884d10da214c45d8111164a346c038810316e63984052836f049e104471681fb07aa03bc1a88e949a3700140a398510b3a2ccc0a081890d221a2c9d4987b1caa33d60a1884d2b252cce002814730f61a4434593a9165a044459285110282012c6ce867b02062ccc02c819b3106475c04d8d9b1b260aec02a84f530112cce0a08005028e61ec5928d9d020619ec348868b275236346c38b3330e239546c996b5058e363c1ec919c966705040c18005028e61ec5928d9d0cf6044459785310a22012c76691d71ac201741028d9b09ea2cca540c68b0d22535c9d49242939b1c3c34587050d2238244e68a809373042c4dc4cf390d609325f7d61f104d2fa608f882c97cf0b8c8a742b58e1e1a3434882d505660ad488183e702324b525abc2cf05923984a6d8e16914307fc2b540df80b2037a1dcc79b26910d96280856923be18220a3c005028e144c1b28b2519ea45321b2c1470f061a3c002868b2ba64c44798876f0b86052c0a88513099a050438687050a9a2fa43a5857506ca0ee47228e09032219e4450987716ae0af471148a1800a51f44504b578e963914347868b2ba61674025868d30ee2f9c7118f4b1b5e014c8b08b571c81228600285130e0a1a2c34784cd0e1a15343a581410aea574c0a5853100961a44a898039013a596405e43b986ca05040a380050a261c14345868f099a1c342a6874b0aea1e0cae993111e621dbc2e1814b0a620544025869119e60ee402c8039013a02f441d88a11e620db43a383071c410ee6002804b028e144c345868f099a1e0c3b795d30b8605449888f310e0a1c342a68cf306ca05043a5857517d214c42ce868d1e960ee48b08bef0e8e3b3a679c74b29da0b1415f8e0b2f7a381a5f7cf5117de0c1c6d58e150cf22d5a5f7c0c323da21b433c825486cb05040a380050a261c14345868f099a1c342a6874b0aea1e0cae993111e622fa43b785c30b3a1a346ac8d491a8a064433c82c506ca3d2c69f916100a235545abc4f705c90d963a58d491e6235141628141032215d45f4805917de34ecc1f8b571a9e0c1412a965306c92fbe0a081910e9615d42ab8d5500aa13dc9094be78d1e1a4402c80392a1a05d4074928c828f0014709814697af54241474b6d83fa131a2bac10101f635221dcc191030636fa172c5d3072d051e0a080051e76346c67a8b6d0aea2dcc17283b91afa35a40a38bee8773050400285750e1a2f5c0c881831b7e01641dc4bd78282001467a8b6d0aea2dcc68d8f3b0e1a2f9c5eb924300b60ee25ebc00519ea2db45eb804f02823cec9094bd780822cb45f481e11b950b960a0857516e60b940028cf516da346c79d8d811d96387c027819100822f9c6f28cf3049a21ac43791fb10562f5c6e8c33901b533ce0fd82050416370cb8b8ea097df06440208bee877333cc1dc457582823cec2ba8c9e9b6f48746504d758f0a1dbc224935b243915d60a082e5000a015c1dc8f3b0aea60ba699d82b18e915d63c1931119810b960028cf516da0b942ba4cf58132020c1dc4b6d8e1a1e0c34586910d1e0a2c14692e3262213422bac14116e633d468d8f3b000a15d46c08d6f1ad20b3c0209213028f015402681471af115d65b6814116e633d468d8f3b000a1c3434587050d1e013c5f385751a6635d46f08de51b960b3c020839f2342375448281ed2cc215349044d759a36050467a8b7316da3cec5f38d330aea013c0f181e131422fa4a444d33809e39847368dd11c160b240f08041104e352c8f6961499eb06440c78e668aeb2db40a08b731a363cec002870d0d161c143478be70aea07842a684cd19e7141c2ae4bef8592484a5f4c041007a35125f3c14103fe580a5ebc2bb128a490a2bac04f1bca37442ba8dcb059e01048d088b910e2104c12683d103f608149988da696e7040ca854b6d8d161c3400287830ede170cb444b338ad63672596c03f00823632562ccf50d9e33ca541cc9f07362f5a172c00505ca291e386855a90033b2ca8b8eb68ebb3894c4a8e588773012c3c1868b0e0a1a3c3b79631099a170c418814b22a50b9602b814780961ddc3c1868b0e0a1a34347876f0a0e4584a6a84cd0be2170c41880de828300147028141028e0ee41728801148e06740f387050e1a1a2c347875d0a9a3764268809902aa109a3aec04b00ae079c1b3819d02121c3c348868f0a1e58c412d814b0eb90b96599869100ae04244008a47033a07a40f38b2d0d162a0c147804b0d1a1a3c5b696310136052c172803904b62b1407382b896db2ccc38297f496672004523874d1bb207a402b8109033a079c596870500961c3434586910d1e0264287837b0a9a13440a580eb00712cb6025870d0f061c3c34587050d1e0ccc19a950905b24c4404d84d10a1e) (q (ReplayFast.packedGroup 6 0x1a2c9d48d690d2a03c419085091afe017400284af0f061a2c3b790cb0da22a84c418d651afa16fc31285a719d51b466bf8045048a1ddc3c1868b1ac617c410491d730e235bcb5a8d6b07b22b8c11d81bb0da1091e2ab87050186091c0f2876f0ff60014257805713ce1e0c2e3870d0c5e2a8402280a522a6046c1b7874b0d221a2c9d4806f0eee1a342fb88491142361c6d08d8d1b1e366c34a86b50bae343a450c06f00e6001434585ad027e212c42888df11b222846758cfd0c8612fa450c005095e60f4aac987c9093370c70f8ed11b463a2c75b82090bae0e941ef4575800a12bcc1e86b530f9091e061874b048e1d3476b42478d22030c34593a90e96029402b804522a6046c12385570aea03c44508203109122861b780050eee1c3c3c2868d1b9a372c6d38ddb2ab209744e686b511ce20442238dd71876222c2628477286d212634880c30d164ea43a580a500ae01148a9811b048e155c2ba87850ede1ddc3c1976f06de01c40788005095e1c3c34688a1139a20442238849098a03bc19c8a8d30fa1a54c1e95591c221ad44738c3b111611cc14e4a8d8d162c443298b16939b08dc1a880ee91430014345868d1b5636b434a86251a41212607680c3014a015c02291530aae1e143b787770f065dbc122870f102208f422384c502da21243a68eb89093015c02280a522a6046c061836f0d221a2c9d4805f10921d3471b4849800a128434686b52ab230ec47088491c2211dc2398b8090930014021868b0d1a097434a8819036234822bac7850ede1ddc3c1976f01860dbc02f80f1000a010c387868b0d1a38cc70e8de31b823ad4768825d0aea128434a86b52ab22c7469088e1046e206422381b118b515d60fd820101de0d4474f4247848e07f41048de2848f030c0528057008a454c08d836f00de01cc0028557048e38cc71584a10bae159eaf1815e848f1e0c3c281590272046c061806f01e2091c855815d142a0f64b0082df1cd6175c72f4247818601cc42e885711ca21ac1238eb5059319bc1274247800a128426b95590bae1d2c76841418cde18942eb97ef02bd030e0808575313e040c72180c30282082472341418186015c02280a522a6046c723866f049e21ac42b90ab0b96175c1908e408187015c02280a522a6625c6d78aa11b9e391c10180c30282051eab6884d10da093a0a0c057008a02948a998970b5a0012061c66f1c8d001600281411092030c2ba8b250acd030e0a08005028e61ec5968705165e1c342a682470186062442498510b3a1a2c348866f11422fa415d82c9174620dc427814327da0e64769828d0e8e490c5668a8d1b850b2615d82cd059e0b244e68e3891430504002814730f62cb445088590e0a2cbc386854d018614c4c28859d0d1a2ccc68d811d27da081442890ab1072172cb0891611aa9346e00281470a223ad4c418dc097d30504123866f000a051cc3d8b2d11421c14597870d0a9a030c0c4803f00aa209c27c8ed30e8e3b425d1c141000a051cc3d8b2f0a621c14386854d048e2e8c33788490d161a449a883031da21d1cbf18e4c9747357c3a38d5c965b001459282470282272633d8d1a914300140a398510b3a030c0a0884d2ada091cc3d8b2f0a6222849f689c9164a2cb4550867b1b752cb612381410cf637724e4c247028219bc6ad42479c7e091a450d1ed109a60e405e42478e0a21243a98005028e1444345868d0dd2020c12345679092050408181011c85091e0a080c303122124002814730f62cbc298824710de23bc2b38e43056b040412a4247909e1c14002814730f62cbc386854d0282030c0c498510b3a012c2af80a522a6046c09f40c3909200140a3987b165e14c428881411b22040406198831b42361c3378209030615cc6ce8253245a159a061c005028e61ec6cd8a4702822124002814730f636440808b2f0a621a2c3488b251a7a091c6d1939b1b26063c596825510da47b40618303060e5f8c6c64247800a051cc3d8b251a7a00f40a08055109236440808b2f0a621444025870f0d1a0b3427c88a11b26069c15a89c91b1e043435a835b1ac2584419e883710662e8c41591fb048e4612450c4f9109200140a3987b1b220b345928d3d007a050402a8101031e228490949c989f22124002814730f636441668b251a7a050402a8101165e14c4122804b034e27246b0805723b20b6c6c6830721ca07c40c195151b0d2726002814730f614440d3804b2206363c35a8d3d1092364459785310e1e1a340699611067a0d6c41b89c9110e026ca1b82db04ba3632424c705000a051cc3d8b2f0e1a21242b9854c966735fc2ab8eb4965b00140a3987b028222863378da0909321240a0867b028200145928d1b10932ccc0f28005164a051cc3d8b2f0a6261442ce81411092040c6ce8ddd2ada215448c864d0c4a3afa424cb3303ca0014592814730f62cbc2988141114236746c48b2d1ac207fc424814103fe4432596c6910d164ea4002814730f622846c68b251b3a2ccc0f28b2d165e14c4288814100961e0c3c28057014a0dbc76691531b1e364c09c8053057a063cc418d9b09ea3de2450cb3303ca001459281470a2261ec025870d0f061e144508057014a3a9c8a948a19666079408886910d164ea40028b25028e61442ce85110282012c45091d71b722fa46ea8da7000a051c2888b250e1a) (ReplayFast.packedGroup 6 0x1ddc3c2876f11361df4346850b252a172c06180ff07be3afc07e8e4301e635ec1b78e2d1b763984c3883d901fe006c6fc81a501e635ec03780f10eee096c0fd822f044e058c74a88111bba2164262812501424eec43286532a1e06ca44dc3df148d1bde34a8c2687bf00141ef80c301fa03cc6b685571c8236bc37b81a50a2a1ddc3c185f71c8e185c2eb859d0a7a4ff21efc0c301e603c437b889b0aae1d2c6c0851500ba0c846bf8d6307be61c46b796b51ad60f6445085cb034a01bc12d81fb142e35944a2c0a127a12286002868b009222844fd43df8b96069403780f1000a1a2c16f91d72236096c0248d61219607ec6b483df0d2a0e645558a9f083a194cb4d84c49137069428a8005128a279c16f825b03f6226c02d96b506de446c1e88d631ac216b4a81489b8e96226c4cf49e7928a1d2cc3896b513fa267e6c08d790d6a35aa4a2c74b0a2a25144cf89fd13cd27fe00284af0d2a61f456183d91b5527f60d285151bea501a4f3d871000a1a2c3468d631b0235ac6b783d913fe309c4fe869523d20b646b44945800a1a2c346836f109236040248944933f1d3444d8d82928b2af4450c6951ad1226e0d2825b05be540498546f7818603f4079801b1ace37ac2ab801b0e960dbcc2e8e031bee015c6d4851501e2001425787770f061a2c3468dff0bee175c6878a932262475c16c98c1034247622b3c70d0e0a153a1b3c53d0b4e32e206fcf4b0641030e06f80c31aaa34fc38683670ace34ec2af80f71a921d346af456780ba006c6a186910d1e08bc75280e901da354401c808b128a351ca8083db13d90d9e00d8d43000a12bc3bb87830f0a1dbc1b381db2ede180a1b3c0c31aaa006c6a180df00ba011c38781db0296267a06fc0c31aaa017469f801b1a8601bc00284af0e1a1e0c346868f0ede037c02381db0c6a350430185bf0296142c8a98d5b09de0274312821516c1037e06f8d5a848f432c65d40df8186355469f801b1a8601cc07887770f06037c0a2d7970be1037e69e811d000a12bc3bb87830f0a1df4346868f0ede573c94a8d5d0a16608c6ac85c50ba20512061cd3f000a12840618d3d023a356c2eb824701be0d9c69d821f0acd0d9e2eb80050942006c6a1806f00e603c4a59856709ae08844748d5110c20d5c0b08d4707b243d46a540df8bae001425080df1a81091e2eb8005094207ec2b3414599c6182a061cd3f048e030a06fc2150acd030e6148005094234fc1b38d41024a159c1b38d41042a356a00dc073000a03ec07a80c301be538469d874b06de35746a385571aaa128435a801b1a7e05146a0812503fa1bdc26d941d21551bde2ab8d55048f175c6ad4145800a155c6aa84a106ce34f46ad82090bae017eaf48956803703ec06f80c329c21d2c6ae80f51a760dbc6a385571aaa1ad402f80572a2a006a02fc0050d161a3402481451579006e06f80fb018603d469d836f1a8e53843a58d5d0aae355435a8057000a1ddc3c1870f0f0a1a2c3468d410036011c0ca805f1a9e111461d842b1aa208dcac585ed1ab6476410182d9163a051634a8d4480bf037c07d80c301ea34ec1b78d4729c21d2c6ae85571aaa1ad4002868b0d1a0c6c6a286951949006e07d80df1a82030c07a8d3b06de351ca70874b1aba155c6aa86b500ae03c400287770e1e1e14345868d2f1e0c6c6a2869500362af44e691531aa2111c1008c3b163a05b44088d77184d006e06f80fb018603d469d836f1a8e351412e800529c21d2c6ae8d3d023e155c6aa84a100be010c04e801b11d2556206fc0c3020601bc0788005095e1a2c34686910ede01149d4824716e6226c70b8057014a0dbc73f91531c5a046c45086951d861bdc4f38ddd028a037c4e68a8d1b3a3a5442983a5040222ec89494ff1cc2508c79d49e78d221a2c9d48e17000a12bc386870513ce3674a7d83030a8e03420a2c103048e36ec06180050d221a2c9d48e1711421a5476182e116e6015c02280a522a603c43c187851bba04e40fe8aa110ae21ac12781450136146479d4ae385c201143bb87830d1a1a3c52395cf21f606842f84aa18206091c002869101861a2c9d48e1711421a547618b7300ae01140529153023601bc346868f02be172cae78a468def040c12380050d22030c34593a91c2e228434a8ec316e60dbc716825d00ae01140529153023612bc44d806f00e203c43bb870f0f0a21dc43e8851151a36eca168aa107a23a541a887492aae202c22286f6951b39fc0228ae29143040c34880c30d164ea41238e1716e60dbc716825d00ae0114052915302360014257889b1cfe01bc387878511423a5421f8a8d10ee21f44288aa11b762b8e06f93fb1b392a86037807101e20f6ca164a8d84ba01c4078868b0ede549c139830308a2112c068967118b9228606188a105be040c348868b2752091c70b8b7306de38b412e8057008a02948a9811b00de01c407887830f0a0d444e693992aae03bc5238dbb02720c0c0fd911b04e63afc28588771d76215c2e8815e9143091c08180c316e60dbc7168005095e226c73f86910d164ea470b806f00e21e14346876f1cc20f1c1cf8bed2a4e21e445a841129fe0a5474a835116ed1b4612e807300e2222c43f89210536549c20586da848f091c3688bae9093016cb5a91d730e1159e03780730acd1b4600280c30e9603d41238d810d22))) (q (q (ReplayFast.packedGroup 6 0x7f40c1932e829344d42d985bb0f11037e1c8813881871f1440540158036001425787830f0a1a2c348876f002a030c6d481e703ba07ac6c385c7027236d42d683671ac603dc06f8daf1b864ea46d590f70d2a53aa06fc0c301f203dc6dd874b1b5d030e00a801b01e20014257870d0f061c3c3c2868b0e0a1a443b780c303ce07840f687fb0c6a111406f93a9063637e42a380f90a6a359c1b3814b02920c8466d8ae32da50c866f88321089a30ba190cbcd0c822f2a18dc01b002a030c0f380df03c2372418d8d673126028c1a8801b00de0c842e593d11bfd0d4600a80c303ce006c0f08dc901be0c6c6b380a3312601bc6fb8cc71bfd0c6e348868b2752001425781e70e965b4c3c281e10e1e07b42228df10e0a1dbc3fd868d06de0d9c2ab985d029230ec5f6844d1a69037e00a80c303c2006c0f387850e1e07b422287830e1a18d4382876f0ff61ddc345868d0d2237ac07b81051ace37e41b38557029605246fb80df0636536c896828f1e62100c6249183309e303c615431b8e0a1dbc3fd870f065e379ca0d8b5a81bf37c4387870501be0cbc6f3941b164e2d942268b3681bf1ddc3c2868b0d1a536c8968f3108063124c2e8c148187005400d806f00e6001425787830ede030c0ee81e51b16171c08e85ad027e212c46f80df1bd603dc0828d671bf2155c6fb958d1bfd037e00d8df11b16005400284af0f0a1a2c348876f27520c6c6f383cd06a2359a061c0c3002a006c00284af0f061e14345869102720d9c06f8d671b9203e407b98931bf237ac28a93a90e965b4c0788015008a212400d8d8b000a12bc3c1868b0ede171c2d68a7b2a06475c62440df8f061e1409c80c3002a011403780f1000a12bc386868b0d221dbc0d281eb30b6171c31a80df01ee131428a86170b960f049d4874b109243dc00284af0ede1e0c2e3868d16f232ec29892df22a60174a8c805d000a04742d6943913ba39ec1d28e14878300146e78d91024a08442d693d681bf1e1438781eb088a1e0c3868635000a12bc3b785c7034a0d9c34586911ac235942d680df275235b4a7785150c2e172c1e040df800a0d9c2d681eb1ae6616c02287850d221a3c3b790f71ad20e944ee8bb317aa2f7c01c844f0c8603140638b4e81871e1400a80c306360f7c22a81eb0f061c3431a876f0d221a2c9d490f730b6001425785c5098a1d2c06f8ecb1b3e386c7418695074a3d1a262c7830e1a18d400284af0e0a151c65d40df8d22005434593a90f060014257876f0b8a3d2c190874b01be3634a688da30b4e586a06fc005095e1a2c2d580df1d6e39ec70a983d29d5037e08e80de88ab006c03780051bfa362c6b38dc90b56047407c9893027e37e44258f4b0642215caa28df687bf1a4434593a90f060014257876f0b8a006c3c281dd03ca37f46c58de71ace37c41e685ab06a30e9407c8bd91bf21d2cb69431b8d22005434593a9008a006c037807101e21e0c3c2805706ce04e40ee8d9925860d448ea40c38f060014257876f0b8a005400d8785018637ac6fe8d8b01ee041408e8d671bf2155c1b38f4b1bee04e40e280df8ba60c6a061c0150e1a1e0c3c281dd30b618d409c836701860f7c6be85d301bd0f7e2e580f901ee390c72283210ba63902061c07307be037c07b8f4b0185037e6b68d7901be53ba1efc783000a12bc3b785c500e61ddc26a85f3018603dc6b0811d063635f21b3c0450d221a3c22a431b80de01cc00285ab2872486431d8cde81871e0c00284af0ede17147228d912ac2047490c8ce70c7a337a00ac005095e1e0c3b780c301fa0f7c2628f4b064200547208daf1c8a174c2df8005095e1c34382854f06cd005626283df1e960c8406180f3003603c400284af0d161a343a58575002a0f44b5a875d1b52359c6fe8e031bd261746fb83db0ba637cc68783512262555c18d94db03dd00562ba84c507be3d2c19080c301e6006c037807301e20014257870d0f061c3c382876f002a016c747836f1ace358c6be8d790ba643d42df81fb02c6218448481210dee358402394db03d261b48ed8d69066a35cc2a787fb1aea0c2cbc946f78b56540a00ac575098a1d2c1ef8f4b0642030c079801b00de01cc03880f1000a1bdc3ae8dfd1bd261746fb84a10ba6136caf588e7002a54d23aec1a321ea1d34b8495011b051bde2ba84c50e960f7c7a58321018603cc00d80f10eee1e143468da91ac636b4a6c8407142a305a2bac4c507be030c079801b0aea61c43a58f4b06421d347388a15183115d6c3896b5189215d437b874d1b8a0f6471b46f7b0e25ad46b798b50eb915d6c3896b50e9606747a598c1064215d437b8005095e1e0c3c2868b0ede36fc6e18d871b5636c44ff89668def1e0c00284af0ede171437b889b114238d41ec8e6c91432854672489b800a1a2cc1b85ab2e0e368ca6886951a211bde73383d91c6115d63c18005095e1dbc2e2868b0d1a15d4c1b889b17c21bdc76545758f0a1dbc1e5868b0d1a304c60a8ba90aea2b3244dc0050b565c1ca688c18898b0f7c06180fd01e603fc00d80f11bf236ec6bd8e4306de38b444d8e6130e20f6475d8dbb0eee1e0c262489b86de38b475d8dbb0eee1e0c3c294d91d2a101c1ed84c59d7e17c42e88bfe87bf030c07e80f301fe006c07887770f0a0f7c6fc8d7b1c8606941b784c505be53642038424898b) (ReplayFast.packedGroup 6 0xb3c0c595b12265007612089bf1152152c298801d09121c7c39e801f1366284c174844f12ed007e2d088a90a9614c400e8489003e269c3ca86830f461c7c93280230892226c4f58a150f7211ec4a38a0e80471e5493282e90e7a1e8c3ef915f0a3a2854507401f8482270c4d68a7716d6283200ec07d003e00740118a47094922a6023804911521e8c4c6845721b12636454898d140a012c982854b0e3e0904518926b137d263622489e69153152c38f898d0e3622a4b5589d093c353d41798a04915322a450249d78f2a1e644c949cb84821eb44e5498d8a9609044c68477137d26363958241131a48e44de498d88f611fc50282f313da2634bb2864314452666176980292ef11dc4bb499393b2291c4f149698e4a1d82454c72b24711d86024804b25d51c6e12089be8b43192c2a5cbb5143112263d1924c88bb439c857865b08f21d82211c7b927e50ea602888a88527162ca48424189120a4c22e854b147a1e340448087008a012c045808d07520904b8284230d9a5004927864b14b9108e22e854b147a0ea43d689e112e624b44ba923705261e344b497470b4e1f421d4c3a90a960114025864b249e27c21d4c45d147a09444cc854b147a11743d682930d061f7c4b489d121821144205837f2f5d0a4e4b4845d0a9628f43c687ad05261f7c044804b0116275c4fc8973125a1c6c21185a114ee27ec4f1840b08a20ea43ea45a18092012c4c989b08753229c205837f0b420ea42d58e5a932727e44b9892d0a9628f43c6845d0f5a1b343e989d71326274438dc9d7147a0a4c024804b0e36282c392941e941729dc4fd82e7142527e62a589690e4228f43c687ef0892279c2a58969218227424ebc45d0112021c045808d048227844b690af2366275cbbc8a3693af28f44f089d70d9a25cc496829314ee2af488b9181151d27862a589690e4228f43c687ef089258cc44d869893af01240259401157a26c639286ac92d349244d3454b948625a42a58a18935702240238049011a187cb838f6d20420e8480d49998e3628124c9c40b13d91226149848892d30a4c244864530551a6686087ef089e273a149c0470096022c0468bb514f61a4c53082930d321b343749249135617043c7845d0f5a022404685f90c3a1f448c0896513e248dc1288cff14161c6c4eb4699976a0a4c53d8a6108ba1eb40448087011602344b4824128022974367869892d32ed41498a5714c211740448087008e012c04689f104a2282c5388a650c7a1704529861d2ffa072cbb4495588160dfc1d3475d99fe518c4b5471b870e5baa149c2931332288a34cd1b30f1e011c025897d125a29b2149c089011a29ec530863b150e18742c485f90e361e3c22e87ad15121f444b2895d246e24dc85786990c862ad43d08293155e1a343e3918113f2492412889b1142209bc97b89e0852711748d9916912aa25a4330846d09aa0a4c3ae899295131b34367936b155d2a1e023804b0b8129865da8c9f14e22b2c3248a6094f7291c5184a718f42285a536c7d10bf2170250bc089008e012c0468a17247d291e024804b0f4a1c9435849998112011c025808d0b82432c30e454b808a012c399854a93231a0c902445d88ba29244cc898d13225e2250bc5890c3a170250ac047009648f24ccc1fb0112021c0238045003e007402589991486096c3d081f103f2171c230858b03b126663f68047009607ec0448087008a007c00e825b03e207e44cc81d90b16171c3d1924908d527f610c82111f3d27de79282151e0d27ce29b961093cf226cb6249af9fc20e947f7499f8f0e171a4ccd34b1323011c02587978ed61de42e3445d88ba29223aec0ed2cba5a5222eca3d08ba122450282e72e5e27b222ec45d09130234044808b010e287222ec99108c2290c4c88a4909120be4bed845d089212249c1875d039619044fb89df154626bc8e789730f2d26468c38a488ebb1f141c6963326f61224044801f011611640df842708025a7c0bb4575813e03cc4f9918484835cbc2ba809b0096011c3ae848d133203b44cf8a87132205cc87185890482077c44d85c7084e1dcc8a34991a1d25cbc54b8991154d267e2ba809b0eba27f44cf89e693ff2a3c32e8a9c86bb03b4246835d06be1c54157981e904b1a0c412888f250927f63ae80ed133212342ba809b02e6438c12081c10f9605cc023804b03be226c4fe85890b8e109cb1749fd94da194c538499993321d7407690e3091a05cc12085750136167402487cb02e6187c2f887710f0e43e4213914693bb33fc22593a093331d742ba809b2e5e259c4cc89dd13cf279c32b865d1531279e5448653151527762ba809b0eba267e4b3802309de514a4ccc02309de2a5c4c89453154d26463288ab892cf1234a0090a7055e5b5c076918b0e960d7a3aec57501361d744c648498f961e8c1c297408ebb15d404d875d1092198c32d90cb151522863cf930291371e8c1c297e090935cbc524475d8aea026cb978a23149219844c64575ae5e015c02e85750ac614a437b8aa9091a266432a8aba8def016c02b871506c115d602e805b00ae158c294965d06c212342ba89910ca626522bac6610cb62a6a271c099012e12dc25c859d0d26529c0ab44c58a0e4be222ac09909c60aca1efc1cd072a5b821e0c39f04e10dbe9e4954086cf085ca8e4351973a0c8623c8b828637)) (q (ReplayFast.packedGroup 6 0x29c600e90fa8073007401c409b803a026a172c18705c9008e29e802294db3bcc18390248b9b1e0c2e6800494d31f9cbf64a65803a14548df4a61a48208741058fa294bb06140ae4a578132150caae828309a5270e02a89c28097140402545838fc2160a4ccc1a31331004616280108963063c258431b824a0c6a1b5c0fb06d51ea63c3911c87730e6c3d441d78e3a0ee2059c0b303ad0c8623f832093bb0bac4ee4a5388964972525c10929b1292634897d8948f147c7a149eb889627aa521c7a321f104f60c0813c947b047ca834a3789e65752044c52b011101162858044939b042c4e6407d902601f2518c0f52cad28ae24597a29447164c8044a1d81e6461250cc3912ef5285e3d19794942b1e8c9844a138f464bda508c7a32a65283e3d1945c941b1e8ca3843c78f460f1a1e6c7a307990f263d183c89417089ca594a058f464fa24ffc76d0ede1dc43b585bb077d224e27c889293f758c488349f98f8e526a4fac7a3219927c63d190f693db1e6c83749eb8f3642924f3c7092fe5278e392968293c31e4ca3949df964a55ba4edc7a329092766161933293af007428c82e123d12746ab3867523fa1c6a09ec11d0279008629b800d106e02f400480130041273e4e389cb8d7e4a524e3c7a32a75270e0818dd8937f087c0c0811d0bae226ca69404b8ce2012a379c82121860e04a2b86f3085926f62308986936f26dc31e8639150926de5378647154926ce384855c93631dac3b885f2935b19dc80041d7803a0bf40eb49ab800a12bc52549a781c22bda4d2c3ab24da0b842b987290a3e5e742a38111095e00148b2918f06f526761f9878887971e8c1e54999a99e096a4cbd1f90241264e0c886790499263608490f4928f0e144a349858dc61d424bbc4fd0b4e00324bac01d28c925a62eb95b280230c1ca9f801104e5251e3e5936c917f00f45f748a983fa057a450c0f51ba9226e42288e501ae004c26b482583160e8c20847af894213cc25d46a18f120ec49f486a1271e55ca3b0c03d01fe20a239fc4fb0086040c0c788268e3708341264703807a03cc40f46cb8b720684ae246b98b720684288861e8d5b1fac1c394a48d330ff49ab84008b4300743e384ed0d964964bf482ab22d64a3c0b785f68a9703ecadf4533882a56a40b1451b86fe102c14944b183fe4492244c01d0ef61e1cc0a90090071121658d8ae108e62b9a120c2332e2d03ae3d1838b079902360ef8197025e08940ba8ac9296602b4b1990cb03b1022e0c3815e81130bec07580b6810f1cd4196833304c20a32025c18d0ba2087c090921f12ad012600e80592445011e07c80da808b17944c4803509dd00ee1eb95048043010c29b84fb2591007601d801d0f460224043808b011a28ac50b8647143900764e8801d1492022c04484270482021c01080490096023401d87dd0f3226fc51e84b10d9a01145188a470e4a25a43588a1d056628dc3b587730f5e011c4f6848507fe2814236935f2e0e22fa023c7af008e012c1bf840b24ce0a5481c85a51ee1011651e84b10d9a022c04686930dd2146c50284890e921cfc02289a714d26272022c0450092497a244c4b10d9a258424489ed24c24b044b5451b8f82152a258c4b10a662812258c51b146216841208021011612c451b86c5295e0ac2258c241137e008404586b30566121425845a1848226fc010808b0f821f141598a37096327b420584b08a6709044df85a10f8a27b423785328b43146c518854b8e3209044df89db2d5514ce12089bf26be113428d91b91461146e024804b136112163e28485247500ee01d8a4289630a5480644898962122221ad0471de20c2c80a42938f364d3203ec7270ea100ee00e93c11491008e29c904a803b0074521803b0046022402380450092022c03e8449060a0c244f38edd13a2109c1d08ee880fb2284518872700461c6c04480870116023451e87ad00fa2744213826f0846281423090ad1356287201dc0230526112401d88a113ce10d418182410112011c024808b207628c4213826f20220e847b444b1808e01241cf83a11edd12260238049203a0e947bd4435852611244f389d0852700741498a4288470e0435d429385261c6c01182e90e7a1f7c39388a1060609040228049009640ec4e88a310e3a09bc4128ee72026146c2999252852700ec03ec46713cd008e00e802314861c9c03e89e1134d01f638d82ed08ee008c4f38047008a274451e83810f5a5f1c4bd90c3086a06ac0fb4023803a008c521403b803a290a011c469134d007e23b8998803b152c38f85a10482012402588a9003a275c00f8693148e1c943568761132629fc4e189ad0d621b3453e845121821eb439e92d708da11ec35c89f4803f1c6c45489a7115200742d089d7003e152c38f8023132629dc22890c112da42bc01d87ad158100ee8b789fb0e7a5284608899723220a4c4ff4023804611444e8402385d21cf42a585a10fbe49848af89750a3a48dc0118533217a276487489de804749844ba88950a960ba438f830f04de274200fc54b0e3e007c01d89a50046284a01dd1e324d1008e341873d0e3e1f7c174869924ca25d44e79237112a1c0c228826f217a14cc187401f8a961c7c120803b130a26dc4ce89c7137a272c22890c104de0bac211838112ea25cc91b8895114e24b485e8cff061a5af4c2f83ad0962) (ReplayFast.packedGroup 6 0x17d64ab938b27d911be28585e508ab066c30e4145828a1154337866d1bf511560a28e010cf63b021f0c043259105169de8144856f14c42ce95c6828b05143368ed4828b1c4476082b7028a195c32983e108aa065c0b98dda87c33b043f487e70e221fac24283e12316157c5cf822f2461115615b877f0eea1c442fb85f10abe142c0d287810212096c1178109228e29ec2fa414588aa3a5c76087e90fce1c442af822f02122c24c44877f0eea051222ac2b70fce1e043ba87110e0e1db4236855b0abe0424237918b0456100420381a305aa29ec59b8a7108aa141c2708ebd1d8a097c75486a912c6386434a8d1288df3b04388855f08de1fa43f387e5163e18f458a446f8442086c6de808d1bbd0ade6ec8dd7045608bc74b8ec10fd21f9c38887e523162df415b846f185a18f4610446f8fce11bc5ce42b79d822df46de87e90fce1dfc3f58bf9189a0f6c1eb827d1c5e0adc7314b7d8fd21fac3298b7d17ea11ec5c24b7d88e611dc5be4dd99d821fa43f3877f0eea1c445848dd90be206946edd5ab0abd37660cb95ab1baf1c442af4c49814212846244dd587f259da6e7d6a9288a28da6e6c66d1b9719dc851499d82921e8c4ce4dc98f460ed43c44dc5863a5c726e0d03d057e4112456c3e9115936fe116949e880b10140684dbba8121eba66cc18f19b136e616797669b6b0d3c6d8c2d3056135ce993803896230e3458847a9872a1ea22f9c7c70be50a5620582951ae5305e19e8c16933b17844ce49fd93ee27f40fe82031e2127de6d889fd13ed36c678b8f91043e3f226d7c4f5137d36b60c5882c9b5736ac29c85351ded36ae84b853d1df129b616382cb2029008627d8020875316b41d44435886a3bb4536475b898200e2216c44f05d61c843ad842c9b53068c08b89749b4f1c84c034b7780ae2dda66dc2610511131e0928501098e5c1c66d432386260c8caa54da1805a05b40774d9da6d2511426c4d9b83160e8cc0b4d998d46593cab44d9380a258fc06b8001103d36460c891f69b1f1a8c13187890b1234f26c6c4fb2d8215a26c4c10d00ae069c4ba483d91d220f26c3c25f00b6144c3519115063e2a2c4994d838206082429c836b10d621b442b91ed279e55c26bfc11d2ae135f6a24949e8c17174c08e860a9af7069430b47dd8fba4c8a4fec1ff13f935e6019802d0601343629494530c6212a4c0f4c538e1256ba626cc4d0ca2314a58dc10b0135121658484851636343432f8d1e9aef1a8ca3b4d7580b2016c1fe4d09a30230ea612c05b05ae026a585c70900ae01742b14485890a5f3c58744858cc22c2a238c48508f211c2497c293125e42f2586c30b0d2a2d12238c47118492c26584865b0cb219546844b0996122c543288b0c9613195c3298b08974b08847cb447188e231625c3c23103dd2dfe5bf8c59184a11bc5d24b7f96fe2e1c23d8bf696ff11dc2398b7e9ae71ee41ee4d6f823e04747c94d6d9f2a081478d4d6b8132025430b4d698e462eca6b3c3552a9d116e3d1838708b658da4d5c9ab2a9135961c4828a9ac70b2c9094d618f46116cbeb45bf8f1216fc25780049ab30e540e684409aab1e44b7b4d519f060e8c8114d4f88161ecc3ea4d4b8f3a0e049704d4985ba0b8c1e549b393661d526a3c3811321351632b865d1a392d665ac85c29a7f1f2c3e491609a7b144c25384ce9a7702840d94d3585be0b6c1964d1b8e4e204c3a74d11823e6192687c11d2a0d33f62a184ca99cf03cca784ce5807a03f48d04ce3830e13dc2e9812099bf0f5c12991f514b9336e0c3860d243e022a65cc7ad0ca61ffa62ec445287e1e141ca8b248de7085c2ba45dd889a1bca2c8c591216a2cbc2ee4c5b988a2dec2398b829893570429b94189857049410881b49853016c12f8ac2984f0e141e34c19807e0624080881e982f0afca6e4c15840e0f5c0b14c13824a17444544c1181e65d4450e4c0f88ee4e224c0c2d9078d2016329898126f2201c65688050e7a200c3db8925173230248c08c88900f1ce44034bef85a25d525f6c16321aa567a5f4c0ab01a10a9e15386e32f892f2e17a80c5037a49e2295c7c92eba59fc276936b055a2cbc3bf8aa30a564ba42b180af284d2cbe9b5967f05ae0ab427687c92eba2cbc2f6827d02e2066c5468b770ac5115e3bc9310850f115cb5b82f3070e4d1c39882872e351f5e3c7948d0fad2ed635e90f2852f28c4423829697671f84b144baf87b20c6a5d4c2db08392e8e617844d176d2e061ec938c96f353ec1d2887d10a204f200ec01d30952dde00e91d896e700748ed4b6b803a591a5b2c01d2a212d8600e9852969f0074b434b37803a57fa599c01d21a52cbe00e96e6965b007486d490f803a243a593c01d2819252600e8948964b007499f4b1d803a4a221e9c01d07a52c5e00e973e8b3300742cc4b11803a5dda571c01d2ea5073e00e81ce95c30074b7c4acb803a5afa561c01d2da12b0600e91e0957b0074b2546a5803a1a9255dc01d23ad2ae600e915a8d8300743604ab5803a43ba557c01d25e12aae00e92ee9553007499e4aa7803a4dda551c01d251d2a8600e9290953f00749454a9d803a455254cc01d23d1252e00e894a952f00748e44a93803a467a547c01d217d2a3600e916a951700748ab4a89803a45e2543c01d22a529fe00e90a894fb00748ba4a7b803a440a53bc01d2211)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367278acf171e3a084c10b8f149e3b3c7410e8f969e2f3d047de82111fb532f664f839b19793c2605189d09cb3128427984da9adb19d412649f791be136a3cac79513ee35b41048e589dc74454231912c9dc319d45784dbd90d621b442b91ed279e057a454c12511512cbec318b2e9b333c2478b8f4e99fb2c5c2004b2f96c232ea38dc0f50e35008607f802093a3040c4e8483f831220fa4fccb2f13f12eb607f8bac839b073477149fda2b236f23cac1ab13f91c6638c87948f530e343d44c138322304a60ac183182922a60c188a8904b0b1c4124b7d8402093a1a9c2bd278d02be05783528aa306042a841618302058258ec18916f92c4e39397f0961f0b746cc4b078a1e33f2582c2bd2cd1288e2938a228493061c12448bf81f622fa41fc0fb107d16663f4859896071f1c58e49d39dc20c1c7e54575a0923f3410d905888eb11d458c8b0f0c822c122afc575209111d65898b030c7a2c1a1a8c56113a6157c02e8abc86430d44190847518813d5e3e595529ea3369468b8dc69e9b11a468c4f4b97fa18e46004f438cde384267cc7c3102208dcaa94ab7936e29d455b8641153528a65148a2d15650ee664f83b919f1333e6678ca09e7741247d583d72089274e2b089d324a125c64b88c7e9e6f215c43598309857028c6154f358cf661aa1a9c353221d1b7e26286df22c13a8632e8c8e85070a0c7504f318c4a19b46474f2987120f1a621c4510896310a793cd6505213c9608692c29e435b64a2184c29b7b2d8c6de4f1f9722190c5cd4f17841a082478a4f1381f2041479c4f0d81f602f25fccbf91e4d3c267d1900b043e3ca26b3cd67016137f607e80ff20a531366268dfc9e0f14542a44f03af9a3fda77cc3bb29513bde1da82dd27d53bb666d87169dd3540c7b9449585ee1252773cbd118d93b8e0e8839300713b7e1d7846a8a43152439992c70a9a14842674edd98fa18f46394de19bc2416a626c10118990cce39b83329bc340d435a904e97e32fc46f04edb85824102552ced914ce18ec5524b6f8c762dba76cca5b156e190c54d4ed78cf62aca769cbb718ce30bc9ae8b3a9d9f3dcc2d6904c9ccf569c79c4b01a32e416a57ece671cc62c0431e8afc9c5f38bc7e64b138c8e18e45894ecd8c8e18e464b4eb997622ee45d382e717892fe65fc8eb91e25305e0c28c169d8b08ccaaa4ec1814e034224ac49506020e3c9db45258a4a02da75fc7050e1a151a6b2cd65079135cea608d591ae535966b283c48d2f1a5c63e4e5d8f0a1e0c72e4ebd8d4a0f22261c1270985192e3258c65266a317a325cebd1942192c63a4ebd8c8a192463e4ebb84f600e260bc3d9182d33d60288cf49d7308247a64eb187120f2a754d7311d513abe0cd87809d5b0264a0b4eab85c22c6a754d0d109293a5e0d38e969d4f147cb634ea58e0a1c3c19a4a0d862a0c9438b47dba99e2834b8a47d98e124c72259c79312a212ca3acc7d90eb21f6a598cb491662038459a43bdaafa0ef40ec4ea18f4a50d25e8c63b192d2f365e88bcd0c7a2f3a74fcfad20ba0f6c81b43298652583274bccc10c393a4e0cd8cc11d26107a74ac18923453a4e0b9861c935f26bc7af8f61073e3d8a747ce931d1e3dfc1d1901e9d273a3c1d0839f1ed53a3e80c8f77074a417a735c02f1cd533d602a8cf49d0714f40064e7b80625c8a726c5610a163932705c7150ab537fe7058dfe8b9b1dbc2e64e7187ae0c6a733caff1cce2c3a4cfc773133d39ae01981d89ccf190c58c4e638c7619245894e5f81462e1272ec139150d396e081805103065814afa48ed91da15a218bc329062e09dc5924e59841a3c12726c55f0ac2149c27747038086040c3814bf182022fc26f0cde117e1391e0fe820704123f62722c05d0ac138b60c191630495382e7168e0b041a3ea2720c3a30ed937860828de086d708241b5400d801a3904721c043105620dc29e957900264b226f1cde31941390641b94329c7f02d401c470389f6484a06cc70323f603625d5c6b5175538e643c82749c6f016c169809a935f26bc1d083a31fc538ce084819730c138c6acf910d1dbd38be7f681fd1f5538b67058f089c574894acf4a6194c23d047fe82051f79389601f94de9c4702b411a81d88aeb0d042ba4e21813e559a70dc4fb09752c6e02b8b1a9c33016c04d4e15a0b217447d54cc7842a331a709c2d905be0f126fecdfd1e3e03cc7714e118c4a1932705c20504123cda704c057020e026a5f8d39f17e23cd2703c2052b3d381633c90509c032da44084dd982aa37649864dcd9b9a4a0c8014b1f8a1e2c7a6ffcf1f1f32087c7f54dfd81f603d476d4dfb8a324af26fac67b20a537ce62d964891433ce47f68f7311423f326f1cc650c86323a58fc113163d1e569308795244d2e760c48b9c9bc303dc7904ddf8a8655a26eec05d0a0e026a6edc66f213d376616d83cc9baf06646eb4bf580b62fd26ebc3ed02f136f64ad931a9a271a4c2624cf5809e3c32626c0f701fa3b620b0c11d02c130b619f8574984306248938142895312a42e342e580a20b925fcc20d040a3f0a5fac6a50072097c1e64b9f841a08147ac4b9d831a06047ce4b85b0e6035a5bec18303223d5a58fc3bd2c312c5634887050f0a4ce41e54963831233d23c0c12f02f11dfe1ab94688eeb08cc8be476d831650ec0a147118c3a187c2e586a98b3a) (q (ReplayFast.packedGroup 6 0x68430e4add86fe4e1a4acc47715ba25626a8cd5120c50e4e17e839304d5036602780d8982f03dc60b4fbf986e328c23b8b929f231c243a742a185420d7a780cb7f20e912a6b40916109513b367668f011ff53d967be8fc704423e42702c66b1c0934560ff95a69a032c745ce8f648f070b041659034883b05440aa841c8c031e0c3008d148f075ea468045bf8ede1e143c185be9f37128cab44be3898a0a0c6ee4bdd85b60a225e9cbd30c0217ec5f14bd397a617fc5ee4e7b942a39ec75e4f119f362a141098f109f471b9c372809a9f3f0984c214f9d8a1e4b9a21dd43f08760bfc09c80389f37085c542413794f604da154c0a529ee0aa401c4f3f822e43d2292c2fb0a493b367808ecc950b3cfc7ec82111f71299e8478fbf04263f72527ca4f150a293c3228a669d9315ccace8ec89f33144c6124f97870a0f22527c6470c92293a7c5c479185d3c067808e471f2a083c7c94f7f841a20fa7bec21504363e6a6e2c11f2c565d3a4d7c399135e371418e802f2cf13c0610081fd1f71397e0ff8e5e9df703cc61594a32ab5364e0888a0d17d131661eb8a5c97ef09dc1354971973e3c0223ec93312e111c62388c5915ce11f45fb456da0ee169c2d48f7c800758fc6c9881f1086000c2b64edd930e33140434ecd9f92084c7cf4ebb8086468a702d0550cf23faa66dd4c519b65a525b7c18304952d465a88b6f10bd1d6e427813e8e6f1cdc3ec91830a9e0bd4178875a92e313142b1446592e211926a3ce051fce19dc7f44b858f4651ba584c0f5170925c6335866f1ff123060898ec08f17143c28484ac88bf1c2c1ad41d98f5a51643e9401f83b2007c3b787830f0a1df43bb85bf08bd16367b88cba88bf0014257868b2de6116e64d8c75096a31920ecc01f0ede1c143fd81d90ede1e0c3c2877d0eee16fc59c41d996c2007e00f81d907531a7c699430b8d061f8c1c0970b2179076618581d88613195cc2641d9803e0764184869f037e116c22f81f303ea44d468c823a8613076400f88c106121a7c4b843098d3e0ea4184830b8ae626b2184cb090d3e0c2c7b3857d135a261c3f287270e9a3e5c2c685452fee0c2484c8b3d168a12d459d430b8f6e3d9c2be84290fda0c0c93182f30ee61e2c21f858d08da401440189ad198625f43a68453125a415446687d5113e621a184cefb06120c2c82a922f205d230655c81d9803e0764bb688c09a8b1f8c6a348c1918230d434f8edc9183261c34f88c10e661fec3c587a312e20ea48ae86570f6e3aec2c28ecd0d0618e43f18bb9171a0e046a24ecd8c7231da75dc7b70fc632445de8c7317221a0c1c085811a8b4b146074cf198de18fc63f48c191822b8e31d864518e52306631863918bd163e2c68c710c023222232cffb0cf2423a0ecc01f0e4e42b423281d90753320431c8c7083b3119400f8727215a1fe43f28b091d9a16341e890051f321d343a3905521420404166858f1f7e0c6c7ee8e7b016a076409481f91f162c1c84c84ff0751163eb6c8b7103e516362ff85fb18f5119600f82852fad007e2c78ab9003d10b617b90fe803f33c42c7858d003e0704b9b899b0c95007e6518c83186e2bc423c8663003e1194839401f9946320c3db8c3708f232845a18721186e007c460842d172606aca2d8ae30c9516366508c371ef6113c5a1858d126a192a678c58f157235124d6cf9d135915f675d8cf08af715f42bd809a9a8b20547bf8dcd1f46163c694945b0ae6192a3f4cd450cf219ec83e44658fd2119424d4fad85e200e27d1c58f1f4643a432549ad9f3226b48024fa98fd246527d1c5230e561fa456182f10e2d3e76335866f0cda3ffa7ccc6790cf6426a72fc0f51cbd3e5e3a18f8382262fa22c7cf830b1e378a7c1c8151ecf3e0c7b3458f8b1e20544d24f67a01619e48514ebb8cd619bc7f94d459fe619dc7f84cf19fea19e4840458f99e23d9c6a2458da622055486787870b1e16340fc83cd014e3aea7c1c66b0cde401a6a2cc8b196e351440a928719653d9e7b38cf09eff420c33c8ff69ecf205431e8c95169632042ff90070cf615cc84e4cf19efe3d9c40a8cf09ecf327c1cd8de3186e31d4650844f02aa3d9c5a14f7f902a3dec678ccf121093dee6508c37089a2efa1a8c7c30f460d427bccc4f01c2306a7bbcc0301c230da4d3cadf134e2b92677d649186a30041288c94999b001429e85351aad330e6668cef0c76330a666c6390c8a33327b8c005095e033c2b34f6f8cb611e47734f6d82e612341fe4f4b92fa229c4bf923704de0e0e85e838307593b9ea3690c526f13b367668f4b01c230d476ec63918613b3664a8e3f8c7231ea62bc1a7235d2fae3a1871696973b9c31e8b4a96e339ac73d812f1c7d2ce67668edc9657063cbc39886885b200c4bd90c310422ce45b885dd085a2caa5b8cbeb28da2dc259ccb3918ad3bbe08080fb1ddd307e6938c1f1a553dae28c85150ead3c1e2888f06955b001427f84f31d6d29d63e5911e94b729d455684b514b53da68de96349c8b015c72242ad855a00e21b9c37306ea026a1bcc37706f2026a7b1d46d16813d8623c8c3e9a431f7c3da92c52365332e66584b51a413d7e39497ca9e9f12bcb794adda18a303a56bcadd29d22b5a7a0d611278a287278ec1a52385376e78e8ddb20053c76336867b20153c5e3d0861e80bf13d402f4d9d89ea) (ReplayFast.packedGroup 6 0x1fec72a8d291b2d006e00d80050b9a4c7c30f89e90336368c6e185ad2b7a3b42006c68b0d220cc436684b70b9a05543818695001a2f5c6cf400d800a1c0c34a8d430a7a116c19884b70b9a0034acb85cb0b3a00742ab93fd1bed1a5634a8703000a19bc400853d1ab5200634a866f0e06003419884b70b9a0554366845b0d161a444009509051e378a400c5cd2b2e172c2ce8005003a155c9fe8eb48d2b1c0c19884b70b9a05545b086cd000a298c29e8d4310022d94a84869490031a4434785cd029600e45b0801d03c603a46a08d5b040656d2381c331096e1734348868f029600e40aa8b610d9a1c143b781ed018a1fec5b2869516a220045e68703188619bc6f848018d161a34324863b1a4e232c69247038ede1c143fd8bcd18863a1a006c331096e17340aa845b034216743668005095e1a2c3828703199a298c3a991af23e600348988c66801b333400284ff003619ec5ab8d571cc2063c00647038d221a3c19884b70b9a052c01c815516c21b3400287050ede07b406287fb16ca1a545a887031bf237c429a8c4317991c0e3b787050ff619ec6948e7e8d2b1a44345828f0ede1c143fd8db70d2a34ba25bc68b0d1a2002198c45b000a1a443478ac50b3a17341988e030036052c0aa8039013a23b46ae853d017a20dc8f688d710da12dc381801b04a912de0028077030612dc6e184a113463ada476c6910d1e00e44e487038cde3b42198c45b158a173419895970e8e618c8658c468663116c56285cd03421674002870f0d161c1434686910d1e1c0c7018df927b261fc28c89e9184a13ec29a8a512ae60aec16e8de91bda379c0298b61029600e404e88ed1a8631441988e4327ba103c5aa48ed8e0a1dbc0f680c50ff6506c42f47038b9a167400284af0d221a3c00d870329c63b0c29a867b0296055401c89c91aba55fc47649c98e0a1dbc0f680c50ff62a4474547038b9a1a2c34693d90a3227a4ab982bb05ba05545668ccd13921c3c3828331000a1a2c64f8a5919a62d4c5e79841081e09bc3818e16959b2d84382876f03da1fec6234ac588b60014257868b0d22185498f89e91c062b1476185150c3e432c0d081a719764bf458a828f159a531a562c0050a6a19ec65e4a9196ca36da531cc9f0d161a3466986cf19a9232e3678d2288b7001425796f30d1a1df42df868b08b6200656288cb0c8a18ec4008b6119d61b3c67648cb800a1a2c3468cbf0c7220045b08cc890032d84661445b88b61df42df8e03152234ca22dc005095e5bcc3be85bf08b61d1c59744b580ba016444e877d0b7e232c25a880100b61a345318a5f197e17f45f04cc999961b3c6644cbf8d161a3465f4aa58232145455d4a559db22a94908864914a9293e002868b149e296a6cbc0050d161a547a38d969bc73a1c002868b1da2356c5868e1c94d729ac0024695800a383c34a8e8a988f2d2c6f1445b988e1df42df845a9b3f3a94002868b20452a4633c8eca94d7169c2d68d9e88b700142578ebf0d16116a528c01b1bf204146f544b5800a1a2c5288a6b096a2a42226ca0913aa1134522503385ba0f1a811cde71be2350c5868e02a0430c74a454ac5993e0e6c562501f8c2a007a80dc727291d28e65198a410d9e28e2758c5052cd90ac6a348eb1056115469c5855086035d8c7588300a0331c2c13282b89b831ba43a947838f063702012c02f004a00b417a8b24a02f1d5ca108754a0270b2c16290169e671f2c20145c58ed617120e8cd7303a200e258ecb1d1e6540462c49553166e17c2806c7ad28f61f52805d83530351ee63dc964899fb1f2c67e500988f62e327d8c5432b8d3e9e6598bc70816302a74fcfa71d3e3ec41ec903ea00f414c8278f39209a373c7e642b985720ac2801c70b0ea92616b3387548573261415c4edb859e3b6a7d3ce9f07ae0f547d34fff84ca5e027c0c6bf159d3cbe2c485c6952f50a42a68a97088d2e7664f8fff177d1ee63d687b918112c7619d8f2e8d331f2c34c4aa7833e2802299cb1d173907360e68aa686570614299431986320cac38b41398b2a0e5409c4f5380722a8cb594d518ed61dc42f8424980a20922299c3d70a6534062f19250973b2e7468081871ea525e67478d510ce23e044bc50018602552a306c5010ad2477c306452b8d1a14aa797c33f1e5d1f6697e87d8898f19f42634fff8816300a7fecc3d08162fca306c5010c193e067c083a320411f6617987350fb21c5a2e1c58b0b853cce8198f329ddb51dc16e872f1dd93fee0d3861692f325e48304ff984de1c741874ff5892e4252297c1d50a5d3fce0418081084e35d27a5c79b1e95037e0b680de9fcf11dc7b483449d4f3f9c65b4d4f8f26353a193c4c9218e0c9c7534ff1977231ec2058bfc9983101c2008cc114f51cee342873b17653fbe5de8c0108163252156c7c9273a1b1427482ac9fcf2e6c23d8c0a9fc71c7c59d4fe1980231cc1738c949fbb1a0c62a4d218d0a34823b2c2ed08ee1d921e5c385079517163bc85c49f97317c1738bfa9f931e343e84fc788e6300234bc697196531563f183810f3a3152259c38109652dce92791610f7d243e3978fc68def2dcc24396910dee243a297cb7307be121c8c797df0a5d3f1e26487a5297914be297852d0dee00e23eed0831f66174484245bf8eee16fa3ccc7990fb9232617c88c88a8f3e442a34fc39e0e))) (q (ReplayFast.packedGroup 6 0x4d8480d4d0182224082667cb39199d33f629c93f899db16a43044ceb923a246c8ff886b0c12337e039824c99b704941ed815c8b47146404d82e30b45335683690c899a7227441a4ccd87763be44c38d28999704742d6813e8aa315444ab4cc980b249fa65ed2b7216e42e2630c44b08452cee4a38dc71a2e05546d2494998c22cec2ce8cbd1a6631ac39386570f2216042a28bb719922ba44a48c2f1f160e049bc8d2112fa23d463449499436252431c8c62999318e4bb68c62967732f463087b718d6317c3d0920116763194beb86570892119c2308bb7185e1e4c7b7838112b22ba45c58cc912ce31a2664cd210afe1614b7d4cbd98d62fec50d87fd01c230bc4a48c631992317c31c8cbc99931ff463580e1234a30ba156d39d00ba0ab2661d37925ba25f265fccdb298a0b64be84b6b82fa04c45b54c5d8b121df2628c7ad26f24ebc9104c498dba55d2621c73d20192fd639087ee97d71edc92a865d0b0a45125f4c50109ea13ec82b904f209a34fc3cd4be3ad3256e42774b3396662e325f0c2f51f592f5e07c889a97ab061c08e89570b524f525e7cc35089e2d025e6c7211fc52e16bbe8c4096f74e347c7468d8a323e44c1045219d9a1a342904b718f465b0a5b5d33129320f225b2c72b0f092d86b8f98432e120f1a5abc0fb1b212d568048bfc96a73f1c61a4b519fc230d2599cb8316f60b9c5cc4b2f88ee2e42594c4591429278e6178fcb18d500963cf87c913c5000e0018024964b000c7764b1580063402566c00320010c660018318958f000c6c94ac58006565255fc0031b912ade0019192885b000c2164a0d80062832558c0031f052ab60018bea9523000c7d4475f80061d7a543c00317092a0e0018b709503000cacd4a7f8006359a53ac00328951f6e00187da8653000c194431780060c5a4cec00313391016001840494e7000c6be432380060c8a537c0031b0d29ae0018d8e94d3000c5f449478006251a18fc003063d1a8600186a094c7000c9f04a5f800629a20a4c00302912126001884894b7000c5994a5980064e52528c0031649293e00191649473000c8c740b5800602d2509c0032c8927de00190fe93e3000c85849e980065aba2dec0030b79276e001964c939f000c50940ab800602aa09ac00302692726001954a9347000caa743b180060ec24cbc0032b110efe00183be92e3000ca4e48ed80064f7a465c00326d92276001944890bf000c9b748018006276a3e9c003284d1e6e00193f68163000c058412b800604aa3c4c003225d1e16001910a8e2f000c38b477d80061e223bbc4a109b51dbe385874e8ecb5a64bed91611c151c3e5c8847b18011c3649396228a5b00c401b852d14fd0746a6081d08353054c0d4470597ea3e82381c9711dfd1a5634a8f23041a082478746959e924012348d4011875148676685211eca391c7c9468f8f5a1f4a346c20f1ec91a2e23c8c30857336c415c460b9aea33f2301c73d0ec9173639e8fe68b7f17e470242a980ae0aa22c6c1ab1e2115c676487568acf2f8cae3430b8f360c2a23ed27308f90a561bf829488b7060c22d4347868e4062290c2031ef9138e0b98a7486230c447cf44b78322265a14ac47b052912d63f58c5c88b7081c66f43318a1a273a172c4f705c9016e27884e2809b0b2cc51401da986148200ac2c71b35003627b860a800b0b1c68840038ede1c143868005095e000c00680850102005430f85cd03d2076c0f387fb2362153c52a4015801a000c00284af0e1a1df434587050ede16fc00a87fb30b607a40ef854f14d646c425a8a5b0c7629ba00ac00d0efa16fc0018005095e293c55b856703ba46c2006c003000a12bc38687050ede00340d28015003a1fecc2d81e903be153c2e692a5263e187c25b8b3729fa13c46d18ec31aba3adc6f285ad18910076001800d034a1c3c348868f003a145430f85cd0296076c0f3803924f2517a00ecb61002a00340018005095e1ddc3828ebf0e9e1d4c65d8f1d0b9a2ca42b88814802b000c00681a5000a59f42e681e7002a14f466687471abd005600284af0e1a1c140068003034a59f42e681e70a9e07a45b2876f0ff60554a848b6113d20b749ec8bcd10be310c71e400d80060014257870d0efa1a2c38286910b7e2d8400a8a6b001a007402692fd30c61514c2d874d051e153c25b8d331d96387c7248d5d198613f430380fd058a3a0a026cb610efa16fc00284af2de632ea00ec77d0b7e00142578ebf096e00540068ecb0efa16fc76186771a6500565b0877d0b7e000c00284af0c0500363be85bf00060014257870d0e0a29ac006986330b61d1c2a78ccd18bd00365358b610efa16fc0018005095e1e1434586911976163475f85672fc64e6c0f589f11caa2a0c5ef863d17a9000e00284af0d161a34348800d0106016c02e889d000661747018ab1157e44c414592fd158e19247b88a5e80070034345868d1472003444e80591b86015c6c082050306016c71a805d155a0054040804d010600149d88d5d1502000c1e883d9084a39b200dc9f7103d003600284af0d161c14348845b001a3afc28a8f7125be2a1c00e85cd00364c7c30f8d8b13d24ce40d385ad1c062c548988a7317b100760d0960e8037003400284af25be3dc422d8ebf0a2a159c38286910ede173400d931f0c3e1b3499c81a703362c5472e8b6b03ca) (q (ReplayFast.packedGroup 6 0x10ac82c821b0cd62b9a666c1271aa641240ed8fcd04563ce482c8ccd02e62034697c1fb03ce07a4bfe8ef1208e1894079842b036e21a4422951d06721c3e3878c98999b08ac79c81271aa641240ed8fcd032e05e46eb90350682079c0f48ef1208e18643798303199a10d2689c5e1077d338e07a94050e3530a628b8c24984302b41264bd581f603d47788d191e712de60c48f08962b1e8c58a4b57a0a614047e681e71de237f4050853923de02f2547d6092772255a2b3c6df0acd28b60ed8f7293a314e42b49775027d258e9be9614917f077477848a1842a076c7e642e585ca416a429c59d0b724fb47b947f9ab3e3bc23c2c183072e21ac42b80f5015a07847b995bd12ae167476785d71f62413a3afcdfd01421b9e29c93a30179155631280a1301d134e7e6821520b110e682b8679032202b421c81e11ee616a42aa8f3901ea548c269800f20a6274482c455584624164293cfab0ba22f52269d057037e10e40f08f730b52079482381bd0cf202b46108399074a405488287f91ef510e682b8679032202b477880fb049a21ac8fd843909a6567c79c44d390de47fc1188fab19c612062ab904e8873415c0c880ad0cf203ec126886d23da414c2809615096e3ce41188e14879f060c0568f7320b219bcade824d0b3a21ac42b8d7f0b96175ca1e904e868f21ac4368857109a255caf893ec8633167430b42b3820603d48298b771e7102b60568fab04124162106cf7303c23bc2056c1fb0566394418c905720b208341018673041e3ce47e69049025e589482280ad26625b640f083d10f960fdc1f98ef10f0600f407d8a2d2426467427e8399209a16f489a40ad815a04bcb128f7320ae4164339805905660d1c1e785a9177e31d4a2d8e7a879f079477880fb0b52258a1a3cf73007e4114097905720b219cc1d183a1202a411c0f284391de2388c61480fb0b5240d43c18c7500a6484c8e085c10b8613c4353946686330c648248347033607ec7289059041a080c79c8fcd025e48a4966937328820fcc1fb899d09023bc407d83ce890353dc86584812abd0f3e7b9878320b24114778803f209e01540fd82b31c9e392c3378255242621b41e784f909e6405482d95d120990d1e18c904904823f3410190588633083c82c42b39ca206440c781830312415c8228fab1ee609c699881272db20fc41f289ff0bc21df20a8ce510226150c2878a312e5605442aa85272e064164ab4859d27fe07b40f281eb114219bc7f641519ca2044c2a1850f14620c0c4f8831906521d7c823901505e21b9c26984c5099a1674827849f04e202540bf81511ee60e940a1884b10a2214c46f887d117653ec81a834705660f4435984d900f213dc82b81a708224112138c5430a1e133401584d30b3a411c728811314625cac18196551f3225d415d9035208a09741cf827110fa2144b2d8f7303ce05547f688bf177d1b9e72881130a86143c518875f05e20ca480a8319208e27c4b9583030d261ef487886e7159e40d4582887710fa47ec4288785229e382402c8f391f562de47b981e703c23fb47e680f52ab51e1672881130a86143c518817f1ca20ca480a8319208e1e147b983a50286167432547858102394418c90470e561e140f0814f151e2d2c7bd4a3194d21c94b3d49d3a9ee15544f88d1889631cac00143c185c629c21cbc66f0e350b9629882e105c641140c782dd202a0b5c81a82bb048a0b94826853d1de21f4c1cb887910fa22d44368851078207840f69047073e093c20881fb1c5e0f4499843c19ee63b3cb2d43979a320c0c12e89d3289a3dca172c2e10a6202641e083970d26134c2ce84b10b72415c33c82e105c641140c782dd202a010416b903500a60aec4e98ef101f60b941cb8d13209d274e68c81ed0606411c1cf93aa896314c417082e3208a063c16e901505ae40d412e8f730782596ca26884d060621b468c8ef101f61f4c12a43c185ae0b8481a805305c6411416e901505760254048808301323e8c43e8851110224240c7804109a613142ce904f2cb63dcc2dc83c120ae01cc33c86090b9e41621cbc2e105c6411416e901505ae40d412e82bb012a0244122827304ea0c0c1cc83a31a323dcc1cb8ef0878316742dc90570cf20b92054c24505c20b7480a82e3208a063c2ce81ab01a612c407a82d7206a097415d80a9060622fca18824d1de221b40f688790782411a45fc2e10fa719bc82c44b19e723f340518f7311420e8c31d8dc4815314c41708fcd03fe03d40548ef10a7a41342dc9057132621ac8fd8e3081530b8472880912a86034405487d2872f12c41838f990a2602e402b8eab01362f9c21a8fed206a0aec82281e300a609740c78fcd072e44d40ab8fab006a00b408d83d9099650b429888330a950e5e07d82bb017200f42ce85b920ae19e4172904f0aae58ec2808539117d0b9627b82e515660e5c7d581fb0b965b62258cf99017200f47f2900f01f62d5c0298435202a078c4e984b11e5a015c5f3901d031e2ebc7d291350b7240c433c8d630a0213dc8168557205512c65ab901501f63e64807833d03fe28c47a091fb0a7221ac81684b11326407481889750b7243aa5abc51305c23aac8a78ddd1e5a0164875902b1f4a16742dc8205206213dc2e9867916ad184e0b587cb0c2617c2692cd9915e1348e1d0938c872b0e540e192b69a23) (ReplayFast.packedGroup 6 0xe9477885610a864132240c0dd1fda005c0c785310576058c3e980dd1fda07ec9fc824d1de221c447883a5209a0544abd9052874b015402184f31565058e0d580dd1fda040c07d90531de2416429f866f0c4a18cc64741418a62413c00b81fb1f5606140b18fed041a3f34092814120b108367d590591fda10e400b818503f619bc2eb820d1e7208d482489a11829083604a809901ea0e5c1a38dbd0419058e00b8fab030a413c20481fb074a3ce42408fcd04523cec82c85d702c62174422959f117d12061d2904f087f3ce405180171f56061429643a5802e3eac0c28531209e10240fd822f044e416479d8fcd0bae04940b1885910c22194467804520a606cc7788151209a551c0f38f7283673f3405081b2808b07ecb04401785760254048809903f6411453d82db05c60e947f68045002e10fc6f0905302064054020903500a637d45598183032206247d590571ee6049c35c89ff16021abc3638d2c887f41141d28fed002e414c08182e3008a0b6c80a80410122026404a8a7b206a014c15d81fb1dae060c0c8843e802f411400b8151074a3fb40fd84808abf07847e6448185b60b8c8268045202a01040488099012a29ec81a805320b60aec9368d851d822f5468c8fcd1e72443442188d1105655640c18191209e10fe7d5846f20ad011682d84ff09f2413482784a30ae1005e82c9045074a3fb477880fb05b6405402080910132025453d903500a60b8c82d82bb03f6219c82b80450a0613fc829904d0d7207c435c8017074a3fb477880fb012a08cc1e78faa808b07ec15d904505c6024404c809514f640d402982db202a01041d28fed1de203ec00b91a31fda01dc0c1819103123eac82b8f7304820fa409386b91f9a130c4c4904d0b96413c6f0843f107a137200bc3a51fda3bc407d82db202a01040488099012a29ec81a825d00a60b8c82d82bb03f641240228f390abe3eac11890591f9a02844339057090221dc0c48f730d724134580843f106e20cc43d88632a4e0e6489a859d002e06ca240c50309f21204829487781f640d402991a290cf064428286731565157e0fd80910132025453d82e305b6405481a83a51fda3bc482480fb20b6060c1ed855f20ae4e0442e81630aeb174482c455f8306412477880fb05c6416c0488099012a29ec81a82db0576157c7b983470495157e80a804100a61ae482684ff2342209c42e887919b659ac7e681e3086910fe77880a101f655e2022c0fb206a014c82d809f068255944218887289e0a641e883db0d6637847d5804520ae064448643a58122026404a8a7b206a0b6c0fd83a5044e077411481df1e723bc421a855e874b0d7406e8fab0122026404a8a7b206a07ec7e683a503d207ac7b98ef10302028482c843f0c4a3ce40da822f10ce412442d8cda874b3f3406e8fab05b640540488099012a29ec81a81fb208e15d47b983a5271a04f41ed884b2092218c11790591e7218946154575a08e3f341ae82db202a01040488099012a29ec81a825d00a60b8c82d808303f6079c7788d35086a02842ba88771a5210a469d893d10d2127c41c8d7319ce08bc79c4877873205549d58b5b10ee1884ae14575a08e4b1c8bf9151161a51e2296ccc720b10d7606e8fab024a04745168fcc842f3dcc27885150a1e142482b904d1cae413c0c684a10b9e135c9e988e083673f3482c85750c4a06d206ecba31ee600fc0cb8e511c66018c79c80dd045a6224c45945f01e2043c5c490531de241140c581b31f9a48a41fb83f32c2a1e0c41b8d3f1056415c5f492a48367065c71980dd045a6224a2f90531e72043c77881b3106e58520d9cba31ee60374116988b171241140c59889032e517c82980f11c66018c01f884f1b7255049ed974f20b640542ce83991d9e1a8ca9840dd9c663ce45d18f73032e41241ae821703f608947e69059023e028c21f9047085606cc4338869109e211451e90450146443406e806f06825d3c81a83992b49085e7198f3906ba41240cb922904b6517c7e6810f20a63bc410b9812887f3f34051811f03f607ac77880f30c4a06d443488451c610d760cb805906ba04bc564822528be07740ef843f2196411c7288cd7199e311c4a387371a5110fe1c690dd087e2ae4a148c4686bb034c82480591f9a085c1ae8ccd071a1104bef84470e161c5417f852d02da29f401c965d094607ac86b854f188d14b6385819700b2517c0f590d7152e2a4c57e435da0923f3410b81970856411c1ae945f03d6414cc098ef086bb412402c817320b256141ae8c8319461974ba58c8e86bb0d7464686512e9632621aec6530cae11dc6408b8f0a5a0d72666cae5186e05cc82c95851866195c6204ba383b63f345d18e331e7207a48238ccd209210ac69783f5071a40d41af8341170534be5d18ccd2092076c7e68e331e72049c98384c3101a34bc82c4ccd845a0fcc9984ba3999a41147288127032e2e8c1168dbf266244840f3899d07ee3bc482b90350f06064c0298d409a7f03cc01e8d3e9a8300f411681973112517c078810920a63ce469fd2452c292e8e5d1904903b63f34093819702ae07a43fb9343208e10ac2ba8ccf0c965cdc5724ba382aa41240ed8fcd024e01640f381e9208e11048bf842b1ef634a461f87370c922e8a666ce5103b63f340938d5320923334998827103d20f9482b90470882)))) (q (q (ReplayFast.packedGroup 6 0x413c822859d0b96142c7fd424f808a3fb40698fcd037241641198fab03060e5c43591fb03f61fe20dcc0d31f9a06fc10b80451fda03d40fd904920b206e40f08ef10cde093c435886d23f647b450e82e5067220347df41b9808a3fb40698fcd042e0a3c7d590591ee606e4436832b109a21ac8fd819b209207e4337835f001e60acb53435f842e01147f680f5002e07ecab3956520a640d428a81131c310cae0f28ef10cde3dfa147c0451fda07ec0c180f5049621b48f6886b10ae056410b80d31f9a005c14785cb05ca3dcc08e929b2a0a0e641e892751e750b960f086cb1de2413404f9578851f01147f681fb030603d4125886b10ae05640698fcd0382005c716895707a23cec7b992cf083a1fdc667421781a63f340d9c0450365034e0228fed01a63eac0c18e5e81a70b9414781ab01a601147f6801703f6394402c8127065606440c79057208a27fc6ea83e9115a172c2f082170efa446c1d99364865701147f6905903f619bc67142e5808a06ac069823e851f3dcc0228fed0312397a0dcc0451fda03d40b1c1fb3061012e1ec81832749011682c80dd1f56005c0259057034a058c7e681b91e72015c0848b77166e026c829904f0a22175c826962711a2247402241b98096415c06e8fab002e06e42eb904f00ba142c5a741b981a6058c025905703f606e410bc5150a22142c80341b9802e2d3c0b180dd1f563f34092804b20ae005c0fd805d209e085c42e895702ca0b947b983d1208a06e420e8ffa842f2114472959f2d5228dc778905302a241320dcc0dd00ba5b3c82781631f9a012c82b90b50c4a2a6c58587f3136e29542ce85b90a624ff48264163945a089c79c816320a63c4c11490490096415c0d280dd1f56005c0fd8181023a36bc827805d0a162cdcaf08ef12b3e210c427885b02be31640ae85cb208a0f440e993650b3a57920b1c2292092089c79c804b20ae069406e8fab002e045c28a8b371c32026c827903506be175c1a083db138a450c4dd404b80963f3406e8fab0ba2061c0fd816303ce2514778416381ba3eac2e8804b03f63f34092808b10b221341e7404b81ba3eac2e881fb044e3ce40b1807100f2012c0ce81a31ee641143c18957137e0b3c536885d209e416c12f88451ba23e020b1c0dd1f5617440b190450346012e0ed82292092089c79c80dd1f5617442fc80171ee604740259053022e085c04d8e19199240d41af83411389058e114904901ba3eac0fd83d706565c1c0ed8ee8802f005c06e81b8802f058c7e68017036710e47f640a98732154200bc1631f9a02a40fd80171de2078421f846f1f55005e05480171d5a17947d581b9030a06ca0dccfab02c63f3400b840903f608a40ed81df1e763dcc6919046836702a475685e50b96058c7e681fb1fda03ec24082351c563ce20b1c0a9002e07ec1d2853102c606cc7f680dd1f56061421f81e71de202840dc86cb0a92155c73341b98b9608349dd41b3874a14c400b81fb031e06cc0dc8ef08367058c1d281ab002e07ec06781b31f5610fc0f6904722a214b48d381551a5250fc487828f202a0e7c5df8bc70c7a2ef2296cd6b2682333a21fc095013210ae3888f728367058c23780a882c70e942988017057607ec82b819303663eac06e8fed087e3bc40b1842b0cf221bc4bb904d02a2414c2808a28887f03747f681fb037306e42a5442b81ba3fb40fd8163132506ce00b9057074a14c40fd81b31fda10ac42b886b0cf2093a215c3a50a62005c82b81b31fda049420481fb14ba0f6481a82d7252e19e464f41b3824a064c0fd81b310b215d40af41b3a3da2134432842b1de2584479c822f036510ae0f383cf90ea3dca1d2c0a9002e07ec1d28fed031e0f3c77890590856155c829867519f910ae7f680a116123ce21e7c017074a3fb40c781fb20b20f3c7d5866f19c63ce468c823701da472c824880f1f7d0f3e82c83a51fda06ac05482bb012a02440fd81590476155c68c9053020619d4ad98e5b0b96159c82643a5802e07ec06e835d1f560e9479c822f2092316442c884d10ca06cc77881eb03ce411c51e8f7283670d740d581b2874b005c05183a51de2416406e8fab0c4a3bea1d2c0dd1f5606140fd81eb03ce411c7b983a11b8a08363129058815307ec827820d1f9a02a47f6801701ba3eac09282e5074a3bc442c886520b2189421f822f209207ac0db842b208d0e9600b904f01523fb41068fcd01ba3eac0c290590142331a172c0dd1f5606140fd815f0283175c82c40a9874a3bc407d803d041a005c0c78fcd0282413c15d80950122020c0fd82e51e7214fc8298d15221a4ec4421904d2806416c0548fa328e90b961d28ef101f600f41068017031e3f348278055057607ec82c866f23464fe427c82e4874b05041e7852d1e720e9468c452d802e063c1068fcd209e07ec07a853f20a6054482684f30a5914fe79a91fd2d5114b600b818f00aa0aec0fd8eba879f5d2c106c141012207041068ef11d820e966708c46841b005c204904f074a3eac0c2852d1fda10e4106809501f614f429c904d20a61ae41e7452d9f5607ec0ee822704523bc479c8f3b20b2175c5f64481802e3eac20481fb1e7638b21d2c23101ba3fb40a08095013210e40e08c472b463c5c3f94141a09e005c15d81fb0a62050406e8fed031e12047e682311e72416407a866f2b4e) (q (ReplayFast.packedGroup 6 0x1dec24581bf08821de43b597a1145607ac0f4979d25f632ea215c51f0ae61efc39493b2883b2eec5ff840b1911105e75695d887f31e74bb543d79a8a25f21e7d40f2d361a5a1dac44d07690f163958371272e097c19743b59a522a441788ac2874b271c3be414187f20504b6c43a1821204542bc80910126405c27689b2873f24dc49686b6872f112434f435fb116517c8e18dc081575a5c4c384cc811302ac044435d986a3dbc5a0434783e607dc087825a865730dc37c8ca285674c1c9c887c311390a7666985e72635031e0638524851f04bc983424f8d460ed455f85bd1a79083609381792cee344a0dcc4f72a5503762d680ad9b7604fa011c501032620a200ec3bb2989005e0568fed01ba007400b84d31f55005e0568fed01ba3eac00e9059043e3ce408488a11ee6005c01185a92f2e415a011c0ad1fda03747d5801d20b2087c79c88a11ee604741109049149641145058357206a0f640c2878306720774778813f1096215442b88831232058414e85cb0bae196432f86b3209e19348b085570045007682c81b91ee6007482b80ad1fda037429341b9815a3fb400b819d037202b47f681db003a415c2b2867716ad00760568fed034a005ca2f801d015a3fb400b824f20a602b47f6801d002e43d429c80ad1fda0424733401da08a007482380ad1fda069406e8fab002e08347b983a11a1e4e345c0885107a23cec81a8839051e414c1598ef105cb043cbcb42b381722eb4b0a84350efe3ce2147c0ad1fda005ca2f420d815a3fb482281db1f9a083400b80ad1fda079c77881db1f9a02841ae80dd1f5606140d293bb036a172c43486cb10724134ae081b8803b02b47f680dd1f5641140c2801d015a3fb40d2801703d207aca2f95ad1ee63bc41ae81df20a63ce44b18fcd0c721d7a00ec0ad1fda069400b801d0373517c829401d802e26540568fed034a03747d581b9208a0074823828f021e079c7b983a1271a2e0456d83d1206a0f142d183c921e60b443bd8b370d850a3e8238565015a3fb400b8ef10a722bfca14915106662c645698451089e2b6c5738a1503b64ad200ec565015a3fb406e8fab002e0d740ef81eb1f9a3bc4050875f1bfa14e405e862115fe20dc7838549003a213c4298474837302b47f681a501ba3eac00b81b921ea07a4049842a8373159400b80ad1fda06e457f8539049f093c77841b9815a3fb400b81b9049e152435c81f6849f043c87a41b9815a3fb40d280dd1f56077478385490d7210aa0d9c1a12a525554966814187e62672056c017015a1f4c57840d383425b649988127226a44842f08a8680b7511c886404590c2215c484886b19be048200bc0451fda005c02d84391f99016e0698f390366414c0228fed02823bc407d801720ae016c7d5818303f604942ab904f082e55120d9c01720ae14040228fed0cfa050477880fb00b63eac0fd905902a3174425b4141828206e44308909002e415c0228fed00b63eac0c181fb03663f34263905302a2413427e8679024106ce00b81b28373016c7d580451fda07ec4ab88a90abe3dca0a0c05b1f56005c2ba9056802f005c02287d31fd9005e02d8fab01a63ce400b81fb0372414c5bb81a1034e3dcc127855712ae0504827424f80b63eac7b9811d208a01147f6885910ae21344359507208e093c07d8ef102a207947e68ecf2ad9093e02d8fab023a034c79c80451fda116c2729049046a3f320dcc0451fda016c7d5818303f6040c0dc8f73049e486c4ab424f80b63eac0dc8f73023a01147f6810301a63ce412782352092116c82281a720b2060c0fd85d7209e30842858346849f416402d8fab03723dcc08e803f008a3fb4081818300a207ec7e684e52a4654bc4b495b310de16741e8904f0b96142c7fd90451b722ebc82d9119206906e682c856500b63eac0228fed03723f340f08ef11b0614e463285cb0d9615220dcc1a1008a3fb402d8fab030607ec0dc8ef1129a4fe42e585370d9641320dcc05b1f56034c79c80451fda005c0838e09166e1444827904d0bae589c0b1d41d1151016e0698f39008a3fb400b81fb20b2058c7b9819503720acc5bb90530cea093c0838e09166e13c42888519209e413425085351b1a15a42b58b0111de063c46b90450776016a127c0d31e7241641188fcd008a08dc0b18f7303723fb40ca801716ee414c33a90491de214e42a591ed10da2df20dcc0d31e7241641188fcd008a3fb40fd9057032219cc1279053037233f477841b9a0ae093c82985010372034c79c9059008a3fb433981631ee6015c0fd84b70b963c840f6801e849f06e40698f3920b201147f6867302c63dcc0ca8057002e07ec086809b09e2142482782178b9e12da0dcc0d31e7241640228fed0ce606440b18f73032a08c47e68057002e07ec07881030136414c284850f209e41342e786250b4e33ac332416381a63ce482c8237209208c47e680451fda06e40b1821720ae19cc5be4217808a3fb400b819b0565058e0dc804502c63fb20dcc0d31e7208c47e6886d109a06e443a90568373034c79c82311f9a01147f6884d2ada416400b819b16ee414c33a982a81a7034c7e680451fda07ec82c81b903c607947b98ef10cde20fa0dcd047008a3fb40698fcd037208cc7d5818320b2085c07a839710d621b442b884d049e1e140f090531ee636bc68795bd1afe) (ReplayFast.packedGroup 6 0x1bbe90089b50dbb18ec62f46c785de0dc424690e08d670ce423b86b28d834e4cb4586c12eda33ba360d2012d161adc31f893513c51ade5fe8c3101c231ea359c6530a3a18fc63b8c31171a31eca41897f26f11ac64a48c6e850b0a1497f44e989d20d7a357c19728bd1a960868a7e8d2f204c4ad467f82e64dd22f8cfa1043917b680185993069170e3958b6506e24bb405545bf8aee0202276c657238e4ebc8d940e389da038a2d1ceef1fd603f477240b18e160434058443988962562013c027087116860138be083a3009c0e8459f804e2a922ccc0271b511646013901e839b009c0e6457b804e3d4a21dc027087515d60138fa28ae3009c833401f804e007a2b4c0270e6d159e0138a8286e7009c1b94379804e0de22b2c0271d7915860138d72862f009c18b44b5804e12d22afc02717cd02ce01380b28aa3009c532454d804e16822a5c0272bc114fe01389d68a5b009c4ba4527804e3aca292c02714b513be0138b2c89cb009c59344d3804e29421e9c02707a5129601384a4898f009c58b4493804e279a237c0270b31116e0138b10839f009c0e74457804e2b2a21fc02715850ef60138abc8773009c55d4337804e0cda1afc0270d810ae60138ab48563009c5574289804e2aaa128c027229d08ee0138aa8843b009c55141f1804e2a820abc027153904ae0138a9881d3009c4a540ab804e2a3204dc027151502160138a888107009c88d4039804e00e2040c0270135015e39487e7295e015c8bb934b01025c5405892728103015c9a591770102020c93994f716e5020e02b934b1022273ca5787e7297e276c01383870f460bfc17e8437007204ac1e44081804e015c1c387a30fce2a844ed40578f86015ca5784571d5a5764377405780ae20249a280570f8634cc30a857310121ca438a854d135a07749a1405d8b1e1a5202bc45900ad01667c68d171f81015e9368027070e4aac4b0872900ae50fcb5b844505725c7c5b087152e1203a41e382d906f615eca5b95df0e9d015e40787e7087a276a014c21d1f29009e013808500521c9c05590ac804f015c04180268053287c0148a2f0c725d2c513405780523914040805700b20174a2f815680bb02140f88a2f0052015c02c823b1fe611b412280851c8a5db42b98a27004e201441186531c8a159402e80590cfe18ec2fc85ef1291020e4f78251148100ae0f185c28053009c51782b1148a00a450f86450c72286c513973b2f0a5cdcb5681cb13aa11244c78a21141211e46a54029945e0ac45228027035600a402b8083005648044ea89a9051243a4513863b0ca6286cb4b890f089211840f28a33141209bc86f86f91dd63d0479542b18c7a191c3248a27143e502c50d41f196161512013c0271499055e3ca898e804f009c4098085948a017402b91ad1d364844513407fa0860f648324027949a017402b8e9b304a1f9c722808100fe009c04180850ae60f3c52a8ce10fee4b1cb20872719ae2ac40ab835f08c20ef40f840ab88c22822015d201005200ac042846729760554055899f23b90aae0e5899a84fb2da498785c10bda1e9426240e5af764212071d36b0a32459c16b87c72eba0aac13e819b01360ac42b080e301ca27e2158c2ab04fa066c9b587c72eba14648b382d70af2026a155d36b0b1259f42c485950ee24dac366916705ae1f1cbae852b0b22023c0d381a1087e156c99d98290e122a3415582b108b61d241dc89e519750ee62ad87090ac2097c35888150ff63d347ff84611be60ee45718ed288b71d5465d97b508d21fd221fc5890ee24dac2c894ad0e8e1d043f98cba879f4f0411a880b0ef2432462343018c76325211ac935019103a636e8912819303a440980c881d30f3c972845a81930f3c93980e90f7e1f9c4ed8729231a291cb4d823f159a00dc134823506025c649d38f5f24da2f8c8cd80c886035d8c1e3830103da5e7211ac23f08de0f3c2b992732d36107c2358d29046a10fc408822f1a6618543f4443f879e463493980e90fce1efc3948acd006e276c0578d79087e5a6c3e0845b09de202404b81791d3d08d623783cf08561f0411f846b0fce0f3c4ed918d24e603a43df8729159a09a4408822f046a5bcc2de81f288df0f3c93980e90f7e1f9c4ed8729231a4564adc87c32f42204c11b8235159a42d41348ccf0b12297c2f885b72de50f3e23783ce8903204cb20446f8fda11bca078c4688df1fb432543cf879e20443bc93c118da328431d96fe879f4f0411f846f18da32841e78bd088df4f0411f846f090230bc3248c368903113c2cf446f89264f0411f969b08de2ccc5c590e91e3d11be23784c7090213368748d32898f4f0411f83ce890311bc9e0823f2d36503c32489e288df4f045a593c1047e10fc2408c9f08de3282240c96d21ce3a6461b446f979a33a2228c5bf20aa19bc7f4443f887e5a6c605845110262d8a22dd2730a3e1f9c1d5880f24da45641709399141a2dca228d69b08de1eac3e1845110263444407846d09165904224845b17e62ccc5ff8c0717fa1a142c08c5508ce2e9a237c43f2d362794605445ba5ca204c228c43f2d36302a21fc4510c7a10fcb4d940f180110feb4d843f17f91146b4d8c02889b1b3c95c840913e910fe323982a88731e8c352877c847f5e84245969b2f1a06fc21c823d047e130c0f88d190ae61d94b794439a2ee))) (q (q (ReplayFast.packedGroup 6 0x39d473e85bd1f3a0efa09bc3d100d2018403a86890d0e1a1409b8db3030236540b28e27053622140ed869882cb04dc6d981851ca606046ca83d100de01a403086890d0e0f9c73981db03ce374c6a68213024a028440b881b10662174abc81651cea172c36546999ba6049440c86638142197e0f38d4c8cbb076c6e9463f84ea383209bc3d100de01d43448685026e07ec112822d0456374c7398d71014618fc713829b108e559231fc137045635c40b981fb1a6e0fb41fa83fb1ca6062c6ca814903ce4c346a68d7b302618d628a8e7c826f0f44034806100ea1a243438685026e35c431a811b025e049c6e98d950146062c40c8e53110a0fb414d8e268c6b0f4403b807502fe34dc34486870d0a527ca2091210b96178473c8a8709b6239c445829b0c7d04de03b807502fe34dc3438685021204dca4f94412242172c2f08e79150e136c473888b0c6a18fe71383ed07ea394c0a4818b1b2904de03b807502fe1a243438685006a05c46d08127067236540c58e5307da0fc47138299111a23a426c8e790a160f0409b46358d121a1414c829b06720f44077802d106918ae5788aef0c7a2be2305cf871eba084c7ac45f79906198c65145af950a13ae2758219042a3c2a275cf19043e3e4a1b0c2af214e19fc1b084eb01ce131a2b3c103000d12d62d493ec88d3028407f86e688431ce421091b2880f35640e843dd819e5d1489683dc880333c4b7994d50f7d0f761b882ef30350f1640d94f88687197c31540e381c6525a18bc4610e4e42b414acd61052a0be463987e513b60c5c62f4295971a0f1463f82952f92118463a80870e4e31cc39e8bb918f62cf45758cb905d211fc3fd897f0ed61e7c91b889918ee1a0c38e937f19fe2ecc63c86cd18be15cc1a14295878a3fc463a8c7f177231ec3dc8953171a2ff45aa87930e7a5f1c1bf900d03b225f42c786cd115e0a541ee8e9d18f10f16639846118ea204c8a886dc8787147c51c437791ee11e47b4436d810e0322197d805026a07ca18bc63b0c7e31d2151c5850cba3482142d0cb19190a061518bf684ef2bdc23c8c3c81970f9c6134087810e48046994087896a0a1490084690e6a021c140831702e205ac1b686af19ae3314b4e874d226a0ddc06780cb018a5fdc1ca82f1065e09dc2df4395944600e21bbc46903f10db60b587350ea60dc41bc87e50e6a284c98c4335864248ac57d43178502021c1428735062e1d4c19a819723850cd668d920108d2164218bc281050a48042348577062e5a2c2c84317b1162b02140c46919ae021c25a828508d21cd43f28813066a0ddc95782810d4a0db424d83170fb10db61529396862f0ddc1ca83172d610a062348281012a024497f876b0ee6330219ac285096a021c19a836d25fe204c90084690ed61dcc3d1879f078a0f0c20384012d0a12b4a90859103e6432c73585ae878b204c90084692f3232f40ee8d510b210f0e1e1881308d21cd43f2849b05de0dc419792af13a60f143a045598aa61c5a1b6c285096a204c234935506d912b68d48f3f255d114e1c6885f0806097c0ab436d88d21cd466292632d3a1dac3b9836d0802100c24d912d24ad0db64cc836c8787204c234973b019e59c4bcd8a4f0ed61dcc24d8401133234d41b6d52103f10cd69008335263e18549528b370f9611a4bdb9262866b480430a87cb262e204c2348735142e069c0d0836d006e00bc178838f0786182c20183710e9a097c24d8943066a1eec25689af08a512b633d8e8f08a72b8c5db436d8342069c90093170c2a204c23487e503f2031410e836d08a60e540558b6488a71f2c2fb855309ce27c424d860a86db480430a80c5019e1f2c98f87350fca1d4c1b88ac706da126c34c860b09d61b0a1b6c3950155021e25a8285240211a439a8ce110261d240438615263e59f40cd87cb034e0f0c1b68edc87870bc41c79757065d0db606280cf240218543e5931f043a0db41e1877325fd0f0e90084690e6a1f943be84030f3e28141e197f727fe12b21b6c21d0f961f9426385250c1600e4201879f072a0f0c7a290a70935021e6628086868f0e143d196d915020fc41e4408799c21d2440984b5050a0d1c1b684530ab24804234969d0b22622c0ee808688a7480423484530ab21644c458edd311611a4065825b2d3a498c04b876b0ee65ccc37445598f9611a4931969d0ee65c9c4d8436d8e8e0db2229d79919790db64cc89ac868f560c67087490e8e204c25a8285240211a439a83470f764bfc980876b0ee21dcc3cf98012fee126c1ff912d07864ffc19784ad0c6a0bc41af4347a40244d4670828508d21cd43f2836d0ace114c0cb834688a70a143f2873519c2480489a836d0ace11a40f9436d8e921d1c40984b5050a480423483030fda1f942149799197a293cb5887d929ee077476387e91a8e2fc41b68f750dba31ca1b6c2cb08a60db444f88cc896b1bbc3fe8285240211a439a873705de492c9aa875f072a12d405581dd078a498c2c885592d911d7e234837124964ffc177873509320d64889825f0e83546c97f4737926a0a1437787fd093a58e437787fd2402278c32286b68ddf5a2cb24428188320a0461346b38f962a1a142c6b324020a1449a8ae318c51ace31c86b28d8f28642bd46c18e7a11dc65c8c3c8d671b04be4968b240230c463f86c7171a1bbc359893518bd) (ReplayFast.packedGroup 6 0x2c03a8d9503362b246e986170b5a571473a4005801601d46ca83d107da0fec7298f97028637bc0e980050a2235ea002ce751592374c08f803f1a6e1a2434382d30ee229cc11580051ae2383402780a3298a097c1688a79102e0c0c19b883319ce3532169cdd30c623a142d6862518e5074e0a18def07da394c00580751b2a0f4434386850b96179473c81d31cea13cc26d88e111aa04de2d6813683a7066c28881d32cfa3a22164c2d30255074e01f819b051e073c47380f11176020441282d11c19073e2f28e7900aa018414784f92bf5050e1fb8e7300ea0fb47cb8e53001636540cd83d102ca050c73a8511039e3a14107983110d621bc46f88b7104a383414782c8839f066c30d4143828601d42d68d9482cb040c0808e7d1c760b4c2a8414387da394c03a8f9707f60fd40058d9503360f4469b868309521db41d18e0d02861df44e386a7299a3a2473a8e7900aa1ebc46988d511be1cfc147816482870b4412f819b0ee204cc2f08a812b9629e428884a725ce073c2cd400b80ea36541e88d370d121a142ce81d31bde002c2db85b114c62b147298f971ce60a5c3b683a31c1a050c14d84bd1c4e0b26bad8e888287220c4358e85041e0b22005c1d31bde167403a8d9507a21a2434286831cea050c00583ed0c6a389c1df829b110a213446a96a70f5e046ca208e78801739d4005814303a637bc2ce80751b2a0f4434486850d06394c14b83a50ed61dcc3d284a91c4e0ffc14d8885109a2354ab687af1ba639e42f28ec489530f448968e411c190e9673a800b00ea171a14bcd3705820b3c1638e271d1238341fa83fb0749002e0e98def0b3a066c03086870d0604cc2f096f503f618d4729800b057601e416584bb1c7623542a8886d1e6a39f2005c5e102665bd431a87790f0e1dc40e98def0b3a01d46ca803f033601843438683052e12ec46a88dd10aa55b4b538dd3001608c441380f51ae10a5e1e8868909f613fc2798e7d1d1239e415c84a90aae38ec35f8d711c4e5ffc19e82971ba518d60a181fb03a637bc2ce80751b2a0f4434486870d0a1a0c1f483ed1ce6389c1df829b110a221c42688d5108655b4b5384bb1ba6003c03982312aca35c21dfc2bf18ae38ea0a1c59d00ea36541e880610d121a1c342868307323e5c1f68e270286212c428888311b20a6c03c84ba83a7167403a8d950336018469b81d31f2e0e144a396a307da0fc41a38ac91cfa389c3cd822b1ba6014c0c38e751ae2047c27d80f91059074e2ce80751b2a0f440308d370d121a0c1df8e890a7e38ec31a88dd026e39d42db85b103a6298c70690131ca60e8c13a96cb220118d61df8e890b3a01d46ca8d370d06215444086171ba62b242f086351cea16dc0e98a631c1a00547294635825e0894a208e791592172c3438685026e13cc90743bf877e167403a8d95097a39d409b88d311ba215430b88df1ba60a3c564461780c24f6a25ec3d11a6e1a2434285b70b62298c72982cf0536389c1fa83fb0ef90efe2ce80751b2a018469b8683110a2234426887911aa23a409b8e750b6e16c45318e53002a38340e98e89051e2b24199d3db1ba50a3e34386850b96179473c84f909b5074e288853f2cca35dc16e803704c2152c1999568830f0afc1618e3b0a7e3a2209bc6870d0612ec3d784f11cf21794a03407587a234dc34486870d0a1a0c0e981371bde01d489a818703ce16742dc8e271a9a39d414d853d110a235425e407583a604dc6f783d11a6e1a2434386850d0601d4713829b110a2354147859d128e16e4b518e751c3639f2147c0d302e6185203ac075184e074c09b8def1d0a049c69b81db1ba60fdc1fd825f1ce62a1c21f821b02aa079c2f0859b1a9a38a42538d71276239d20e9c0751ca6066c69b82bb05820b3c1638e271d1238341fd81870a322afc04085b30bc2074a09bc12707a2018469b86890d0e1a143418137226a16742dc8e75030e389c14d88851106235443584bb0f5e01cc73c824b03f651020c3c3f507f6052209bc0751ca6066c1e880611a6e1a243428399026e220c14d8e2707f62a1c0aa85e10822034c45b81fb10de092c08181658c6a185a09bc0750732394c1e88061116501d669b827107ca0fc40b9814902aa1852030cd370d121a1403a80611bde06240c8818f030636547408e531b6604dc1e883e507da0fc40a48e272796059209bc0611bde060c6d981891b2a049c0c78e5303223a0403b817f1a6e1a1c3428683098608344c485cb0b3a16e473c95dd1ce9018609b806100d236cc0c081db1b2901a6112828e80c304dc03780770d0e374c0308e530326062c0c28e811b2a36cc99884c303f608ac2e585e51ae2016c73c40619ba6061c6ca81811b660634740811f026e01bc03480611a6e1a2434383bf0f460a740fd822b1ae2028c40c884122190efe09b841e830f04dc037806900c205fc344868703ce353405083bf0c7e36cc0c381251d02205c41995790d7239d231fc1e71a9a4cc40938d5303f608ac7398d7125662ea471d8e0d060e30b21dfc1e71a9a028409b806f00ea05fc1dd81651c1a21ec41b80bb060e5c2471d41658d121a0c1df413780de01d4344868507a204dc740818d030e064c6ca8db31ca6076c09383e507da0fc46e98e27053622148f68164877f0e641dd863e82cb34dc0f38d4d014202f4abc85310a72)) (q (ReplayFast.packedGroup 6 0x389c15d82e105b2014c7448e0d0286010449c8941124201ec441876101f20a646a68d710672029411580ee84171a1c28985071d1239e40a1893911be59bc74240c1800a4c8203ace811cfa19f408181fb042e3a12011ce790b3a5332005c1fb226a16746c8400580c20014740800b1c4e008c0cc83e91ce601d473a80c105760b0c15f8e891c76094415c81150216044473e8def1ae2353433e820b06823042060c0c11b2a00fc03a8e75004606640058e2700a6001474083d100c21a2434386850536223444588e904ce0b6c14f8e3b009239f4280882901e2377415ec4d91cf10126287811900910a7e011826705b60f4434486850016389c14d888310d603046ca803f00ea39d41f48e7300a6001474080612ce639f42878ac1009237bc089810d1a9a35c4105983284cf0f4434486850016389c14d888510f201d473a80230332001474086831c1a2c1418182670a02141473e8e8905720b8c71d8b1f060e3532008c87923da1a0c7d895c71a9a14c4008426787a21a24342800b1c4e0a6c3418023018222344a0888b1b2a00fc03a8e750332014c030882901e2157c36c8e88818301d473a802307e20f940058e2707a234dc34486850d06049c2de9135284a0e6470682bd279901d601183e91ce606640058e27000a3a041e886890d0e1a1434184fd018236540938267057a0b0c15f8e0d1d1238eca12859d0976236c469888b11be0a7c1a08d711d56143403a40c1800a3a0427e802307d239cc0058e2707a2018434486850b5601c446d88dd1116215414d829f057e0ce41a08e3b1ae2042cc5483328047002c71380051d020f4434486851ca60b0414d888511aa008c6ca80c11cea033e27e80708183394c0058e2705820f4434486850536221443c80231b2a09547068f97000a3a04446894102863a2442691ed00c2144c6bb86a32cca0c0c01b84cf2ad2167429880cf027e353400780c084ab1a2434183a304e9008e0028e811ca60f4434486850016389c160829b111a25040a18e89110621ac44291ed032a099c73a851304aa37bc0ed81e71ba6353401e802305c20b7471d86811c19008e1e886890d0a002c71382c10536222c02980051d02020456080f1004639f212ac0610cf20ad412a8e3b01e20aa61708250852f144c613824f05ba1a8caf3426787a21a24342800b1c4e0a6c44288d5000a3a043438683004313f400ac5a70975002e0028e811a6e1a1c342868307da0fd41fd8e530016167400a85bd1cea13f425d88db11a6248446f81431d1200844e3877d0b120cc403ace7909b6173c7424021800a3a041f68e5300161674341868707ea0fec69b80150b7a39d427e84bb11b624840a18e8911aa21b40ca83f71ce6018470682c7004237bc03a80f10496083c742407585ae29c46148e791cfa015439f402180c2079c6a68e83004203c46148e7c802b002c1f68e5307f60fd40028e8107a236547cb8015116a24ec03a8e7502863a24bad88251c19050e34286830f9e0b3c28286da80eb0014625800a802b36542ce8e531a6e1a0c4268879002a383412f912d0f4a1df404285891b2a3a0443a8dd31592029c0fc400b87da394c0028e8107a20184342868300163a243e782cf0a0a1b6c4a088bd082901c634386830b5612ea005c3ed1ca60fec1fa83d11a6e1a24341800b063e0fec1fa8d370ee2050c14b80751c76002c16b83ed1ca6001474083d100c2015427b82a91cfa04140388e75094e4fbc6138e0d226a01046ca83a304cd0aa60028e8109ee01540308517158237bc08080711cea5ca425393ef0a62150c70698591a99050e03a8e3b00160b5c1f68e53000a3a041e880610d0e1a142e585e91cf2015427b84db11ce237c45d9101073244d46ca803f183259cc6f78e7d0a2e2b0203ac14302e205cc0b582b91cfa0b4c2f485931cf201d407c80ff1ae20aa46a642d38286002c1f68e5307f60fd41e88d370d121a0c35982d30ef9050e00583ed1ca60fec1fa83d11a6e1a243418143063f1df454382d3938e44d47068d95074609d443c88b51049050e1fd83f51a6e1dc4099814300ea0a5e73c850d1395050e1fd8d37028639f408180f91bde35c41158a72828703c416b8517158230a46f7816701f603d46a68d71069e53da03ac0051d0213dc02a800b07da394c0308d370d121a0c0388e7514de309c70691350082365441383a31c7101c60028e8109ee01541e880610d0e1a1434180432a3e01ec45c88e911ba136c25d85fd0b56104c6ca83992269002e16b83ed1ca60fd40028e811a6e01c414b82c7059604cc7068e3b04be29bc73a814300ea33dc14581950dca002a0a1c0051d02018434385cb02d60ae4a658e7c80eb0c7c24984aa80171a1c34182b9010239f408a81111bde353433e85371b1900160cd800b000a01d471383ed1ca60a5c16785e12b963a2203ac005001634dc16082bd058601d47298e0d1d121f2c2f085e507ca1464350407585820b0c72995cd1d11001600580751b2a00fc0cd83d100c21a2434280051c4e014c14d8883028637bc16983371ae203d440f84f10c350cde169814300ea0cda1d2c1031ad90cdeac781f285a70f443448685000a389c14d888d11d21a1c169414387a21a2434280051c4e0a6c44688e90d0e050c169c5cb0bca074e26f8e7882870f443448685000a389c14d8885109a) (ReplayFast.packedGroup 6 0x5ee25185071ce615848da8be316fd008e0008e7d00123a04338850100c21a1cb3785cf11be23fc090400980ea38ec0008e7d020a001469b819b02f637bc0118dd30012365409384c30b7244d44c496770bc2083455f8e791d0a394c706805509ea19d466c402383f6000473e80751c760014343812f227e3abc11889891ce6172c6b88e79067e56dca228046801300fc0bd8def0a22066c0fd80751c76000473e810500c2047c0be8009014602846b88d4d1c123a1415d86752346548c27a802282fb047c0bd8def007e07ec03a8e3b000239f408280610d121a1c7428675074a548c435859d102e0154a668e7882f707ec0008e7d00ea38ec00286890d0e1a14034822d0456374c7398d711b3a0cfc02780a31cf2011c4c488410236049c40c803f1b29000603a8e3b000a34dc28780011d0205ec6f78ac100d20aec6e9817d03f608b41158e731ae20cfc07b80a301aa210c468887b110e0c7c71382d505a20b5c7298e0d1d12095414784c31b2905f60348835053a4cc401a85b7160e07da0bdc0011d02001469b824502f654a441a829d266200d42db8b0703dd05ee0bd866f1d0905ee0fd80751c7604040008e81033600140308d370d121a0c0bd8d95024e130c2dc96770bc2083489a8e5307322afc165824d10e638320bdc1fb02f639e402a80751c7604040008e8103360014030803f049a21ac46f82510b3a05f40bc878105a600d46e98b07014235320bec6870d0a05f2128c06103f6093443588df0336001434386852a46046c0bc817d8b96137a0bdc0011d02066c28785e50c39000628780751c76001403082671bde04040bd829f00024cc46ca83310332394c16583330a8605f473c8fb11d0a167433982512ad638342828f9b1d1105f6165810100aa13dc00d91a11ac6172c42885fb02fa046cb5343338a1e099c0bd829f0002001499881f880371a1c34284f700350cc60029331010248a408981ee853f00fc01e8d951a9a0654127c113010100060008e890a0a01d471d82cd03f6099c6f78101066639e4742867300c2155c6b8804f156500061338def00ea38ec0028d37053e000471382651cf2093c19982cb058a394c706819904be28145da8a6b14e9093e69b8685007e010451a83311b2a383435e8037049e5992199c05503f6040400280610d0e1a148d0881f10e2237c26d85cb098660c46ca4331808200f47068ddf1a990996251869d04c9000615f8000853f07ec03a8e3b04ce37bc080800500c234dc03c84f71cf2128c34e8e850ce60994713829f063d0996aed82650ab10c7e3448685066105ee03a8e3b04ce37bc08080610d121a140488095057605ec0fd831f1d1230a47138e850ce6094c435888306630a6419d833d1ce608dc6b8431f83f60aec08080610a0a000471382d51ca6050c4719562800307ec08080610d121a140008d71046e3a14739867306760a6414fc88904a5000602986890d0a0cf414c8883110e207c421800101a905ee15d80950122099c6f7850f00ea38ec00286890d0e48a40ba817b2662374c016811b0b96365414f803f1ca6157c53d8e891c4e1414029831f183235c4051881684cf143c03a8e3b000a01843448687032e2b0403481170576374c1339391260e4cc42e5802d0236365401f829f1ca6157c53d8e891c4e1414029831f1ae203dc0519138863f1a242ab88931cf10a7e6ca802d0d0a1a0c14f8e8905ba30a47068e2707462d7c19c833d01de35c214fcd951ba6050c49d884d10e9099e00280691ba60aec0cb80751c761a24342822d045639cc6b880f7067e0d9c421888711c60a6471382d51f32394c0a18e8880eb01d43a68e8c84a30b1c12a93c92cb5082e2ab8d7084030b7c02441ff80c233b20e8c5cb023201840ca85710572020471b8e531d120aec16c8e271c1a099c74080c18f9e1414386814280eb082c12880750b9637bc73e8e810cfa1404081800501824cc40fd84b681833a046f780611b2a240c6764075841637bc73e82511d0219f4081800500c21a2434384c31b2a00fc03a8d71009e030408d812f1ba6028c0ff829e818301d46b8804f000a130c6ca803f041637bc73e82511d0219f428081030182394c030817d03f643f40308d372c5a20ac74482c7058238345378e2680eb0c7c6a68005098636541058def1cfa0944740867d0a02040c0608e53014a2734739820102f205f404b80751cf2128c5f181d101da2dfa100c03f000a00cc0978db51ba6389c100805305823a5218fc0050986082c73e825101720c7c6b8833122fa07ba198c4c3170d0c7e6f7800509863654740867d063e05f40fd883e863f02e4afb42d38d121a1c0bc817b023607ec14fc81719e509461058def0182394c73e800500c21a24343819b0a220a7c74482e11d5609446b88111009e353401e809f05a605e4261811b1b2a0c641e242d38d0e172c2f28e851cf23884a2295b6853f066c081800500c21a2434382cf0a060a7c70682d901022c6c0888d711a9a013c01e942b013e073c40b811b02f10a7e16780050082073c75784c31ba636541b782548417030472980050d0a1a0c1058e810a2214fc09582c91d123b6c16c8e271c1a099c98d84c3045a08ac6ca8e731ae20e8c1a08b5e84cf01043428683051e073c36888e6841704540cb80c11ca639f403086890d0a14041058e370102))))) (q (q (q (ReplayFast.packedGroup 6 0x146400a95ef0975012e29a8e7c802b0684344868300f213ec2798e7d1cf20ae471d80151bde002c08b88852b0e21e47068273060e197a00ac0011b660054011c2091d09005610581a1057238ec28c80011b6615e42938c251ca6305c7134009800236cc46d88d311aa222c8fd886d001237bc00a84f100f201cc27e84fb09fe13cc7408e7d1d1239e40118d95003a04340898d711c0e3532011c0011b6660c4102820a803b00046d986890d0a06842938c251ca660347134015801237bc469885711ba010c0008db3002a3a04023804f1b2a068401181010206059400e8e3b1cfa389c6e9859f0096394a011c04f1b2a010c46e80151d0200046d9805100c201ec15d80231c760b2c1628e531c1a0eec89d4023800236cc028806111ba010c03d82bb002a3a040278d950342234c46f86870d0a154473e80231ae2042c59b82bc80470054740804f1b2a068446b883711a6237c02180711cf2008c08889f31a9901c6343868509b1013e46e8855000236cc0308cca808f00046d9805100c207f410282071ba635c473989b91c76040403d82cb057e0b341628e531c4e3a24706825f07ce0d5c9684015801237bc46e8855000236cc00a8d95023a16acb53401d81f607846a6401591a600246f780151ba600246f788d7122e2354480886d000236cc03086fd0dda1d8c2d381e11a9a19e429e836b0c9e193490b890b19d1005642b80011b66304c742400991a6010c00480151d0216ac0028d94802b236c445800b11ae20dc46e88d3008600046d9805100c21a2434380151cfa011c07881150212043c03d8e3b1ae235340c382cb058a02fc04f8e271ca638341818817003a04746ca4047802a39f40d288db1116002c46988df008600046d980231cf2589c742402391ba236c0008db300a2018434286830a162cdc15d807b01f204146b88e3b1d5638dc1dc82d91d12389c72986d11c1900560d280090b3a53f2005c0011b661a1427e84fb09fe13cc7408e7d1d1239e40d2811718521664ac38e271ca60d4c706400991ba21540008db300124fb46ca400991a6010c002c0011b660144344868703ce076c6a68dd30142049440b400180c21a1c3418005000239d4742800b1b2a049c26185cb001239e44c48e8109fa005425d88d5120219ac3044015801636540938005001239e44c48e810002169c73a4009801200140058d95266208ac6b884c30b9607ec0348dd3000239d434384f300b603cc32f400b800a00240348dd3000239d402186890d0e047c00a822b1ae2013c051881711a6002a00ac005001201a46e9811f000239d403086852722172c00a88e11cb239e42f28e810b56504406740158012000473a88d50017033c09b8e8080133a14004866f1bdd002600280151ba600246ca84c30016172c0118e788013002400a8dd31d0a08c46b880011cea011c74084fd1bde018403888d510da1c6a00ac0011cea011c74084fd1bde00546ca85ab00e25024ab64015800239d40238e8109fa001434386850d06130c2e5800b1cf21ddc47088d50029002e00284c31bde002c08081031c7639f428481d08017001426185e90bd6172c0008e75008e3a0427e800903f637bc0308d370d121a0c00583990f462afc4768e0d0766394c163887304a5011e742819b000a011c3c08dd31bde130c6ca8179023600d400481fb000239d403080751cf2142c6718d71046e03b47398d5917c637ca03ac0610d060372023c00903f6000473a86850b9617947428e7909e61ddc468891d0046581c6e94023800239d427986850eee23440048def00c208c41198d712c8639ca004cdef000a4cc40048e812a5207ca004c009000a4cc46ca80011cea018427e85ab00e2235446e890110aa1824ab685cb22fa374a004c0090cf23a02004c005266236540118e7d000239d403086830336145441a931b0bca046c73c95ef015900060008e7d008e00246f780238cea3a12004c0231ba6001400493311b2a01d471d8d37032e4e449838035006600b40bd8e8901d607fc729856510fa5994428817c82f700240029391008e4cc46ca803f00ea38ec0008e7d020a0b340e78e810ce23a12023c00500124cc40008e7d00ea38ec3428683008e065c9c8930702f6249c43e81ff1d120b3428186d883ff00b401980351b2a34dc0758e530aca0b2c12a96651c1905ee0048005008e4c1c0168033006a4e440cb80231ba64cc46ca8d3710a205ec74480eb1ca61594b32817daa823832075c595140203ac1d887c72bbd05ee4288009000a011c9c880231ba64cc46ca803f00ea38ec0008e7d020a0b340e788751d01011e03a8e3b00c237bc02388710569011e00480011cfa001434388e5008e4c6c2e585e52b6e39e2023c0011cfa3a0428088f100ea38ec082856e8047001400493311b2a00fc03a8e3b000239f4082806100d24afca94917d1bde394c74085cb0cfa0b2c28081ff120e241443f89211386468412a81431cf2014c7068e891c4e097caed400980ea38ec0008e7d020a001403081fb0012008c0348231046637bc6b88e730fd20cfcba8804680473a140008e7d00123a0428081fb00ea38ec0828671004608b41158e731ae20cfc47580468047374c0118e79000239f40048e810ce214040fd80751c76041400280611bde05ec11b8d7116f2028c6ca80d70986210c2e591ff0241) (q (ReplayFast.packedGroup 6 0x2473a96190606044c0028d95000236cc69b89df1c1a004443e8851027a0e8c72981a70a5900460028d950d121a0c582944d1c4e29dc7294005801239d400285b9034253f400540059d0200440028d4c8023008c067800b001239d40008db31f62079c0f08e791bde374c27b816300290016011800b001239d405c80111c1a001416d801a800b008c05c80111c1a00f40048e75000236cc69b86890d0a394c02580051d124fbc3518037094e128c77b970f140a39e43be829709ee00545da88e71c4e222cc064005819e007403080c1028619e449c80051bdd012e011801d001239d40008db300a21a243438035023604a49f78dd31d1202848e68142807b002c0048e751a6e0aec00d8e53059e0b2c1608e891c76389c9f7803514dd006e0cf9425025257240fa4011801239d4005850f00220b141638e3b1ca604642b84011802219e40258dee8023033c03080111d1214140608e5300362414090401b803a002473a800b0a1e00046d9805100c2468467280f10ae238ea008c01d0016002473a80011b66014434486870d0a0044729801b1bde045c0ce81db1f32374c713812501425d341a9401b819e007400580091cea00046d9805100c234dc03a80fb00365c9473c83d107b2099471340118046033c00e80091cea002c28780011b660144030819f0b32149c15c8def01e238ec03a801b049a39e4008886c8047033c00580091cea00046d980611a6e1a2434286830b3a00f46a6804f1bde01d433c80fb00463644b92824d1cf201e428283d110d621b46de84a31d12099444188790a6255a47138e0d06a609d47298399154d013e01e8d4d00971974067801d000236cc02886890d0e0494050881910b20374045403d8b3a033c0008db303c2374c01e81e71bdd00f633c95b300e62db2011c4f700ca0052010c1130a86128c2a08553065229a200ec00b001239d40008db3007e010401e806b00da019c6ca8e0d1a9a079c6f78075003a3a04010859d0cf202fc1244021801239d4005803f1b2a0104706803d1a9a007474081130a861a1451a850f000236cc7d88a571f3a3b1c73c80830be63a242e98e530f9e2a5200ec1130a1e06842dc8a570101002e01180211a9a39f400e8def0206002473a800b1d0214440008db300c214e479a8dbd03f2172c0d085b90c35008e00e80751bdd008600e8def000236cc0118e7d003a37bc01080091cea19ec0058e8103c236540008db3023a040c0308f352a4621ac43688710b3a215c43c88f12156172c0258e790946571c298856b2ec201e474493ef2b9a02b2010c01d1bde00046d98dd303fa39f408180610dea1bfc01088650cf63cd4a97886b12363a143128667292606da025ce7d003a37bc0308f3510d6237c343868509ea1362010c86d003a37bc0008db303fa39f40818b6e803b002473a800b1d02144473e80011b66014403086890d0e06940108dd3024a013c6a6803d01fe028440c8817109620cc0258d710212020415d801d104e365427a95bf27b60adc73c404b800236cc0928211009500763438689000236cc0108dd3024a013c6a6803d00a2028440c88851cfa03fc0048e7500163a04288806101220aec413801d0a063a22027c04f03ce3652027c0091cea002c74085110a96043c0008db30042374c0928e7d00a201843448687007e013c2ce813f078a215404e891900be172c742866d0bae384473c8531098a034436f828280bf00046d995251d09013e0058e810042374c0278e7d000236cc7428215151d013e0d280091cea14449f14021809e002c74080091cea00842ce80011b66076c6ca811d034a144473e805100c21a2434280ff12c604fc6b8884b0212282c441808106720aec14c882d1c4e140c7cc8e888043002473a80011b66008474285d701d500860008db3001239d40ed8d951cfa008402f80eb9cf25354ae3872f03ba4fd202fc6870d0a017a010c0091cea002c7408511000236cc69b8e85043e08846b88e7314160d544fd962109464a7a005c0011b66002c6f78021023a049432e8d94804339f40058def0042033c0858dd301d6365403081dd1a9a03fc28086770b522742085c0eb1b2a140473b40eb800236cc0ed8dd301bb0854742404f83ba3532010c00b1bde39f40108d95000236cc02781250cb9013e73e800b1bde00846ca80cf009e076c3318dd2819f00046d980bf8ba23a12027c0011b66014434486870116216440c803d0cbd012e07c80011b660144023402180423a12023c6890d0e4a8a010c0011b66047428085d10ce216a4a64400b9cfa14040008db30206002c6ca8e850ba20824a9e400b9cfa00046d9800b03fa374c0f08d4d0cfa040c280803d0a7223cc023400b801639f200ac6870d0a174c26d400b8cfa040c28080011b660544742400980163a04341868700120082005c0090d0e1a0c00a8d95001616b425d400b809639f428a804f1bde069408b8081057600546ca84ff09e6002c7448e79110a1664ac38879015b394c12a8e0c809f013c03ac001004636ca027c0151b2a012c73e8515000236cc0278e53034e1c42027c0151b2a00240008db30d0e1a0c2d684bb0f5e540c2fa84ff1cf20f441ec85cb1d124464713404b802a365400486870d0616b470d401580121a1c34181a1002a3a2427f84b909761674a7e804a802b068400486870d06) (ReplayFast.packedGroup 6 0x4485a8173045a306c83a880d1a3e11cc23d8c4f2e262e82002cf851fa2420c842866b0009007611286ae8033079c7794005835642d4312813b0b5221d46398855000a24642988e10802300445648fd10012420c842801920fe19c457882191c663cf200cc6af00232b247e88009210642140fd822b1e7a028c0088fd11f0a047c43a86252c550046116822b1e7a2b240049083032e421479084c30c3241d40fd866b03ce09647798fbf30260ce483f8f410a7a41e4287808106e60a94be8400980820044004816f28c1002600885151582045c02580691fa201042f385e50b96065c8428175045608b483a880d00123e1485a8625003a41d483d9065003214fc71b86c9210e410c1ea86b5183900663878563054202aa004cf3d014607ec08b851520f604ec0048017067e03dc06a8019108613e442790870b320b7483295412049002683d82df0a7e384c71b80090d924194843904324b60f545d54019807e3cf405182bb00aa035c02d8843003220ac0c5906505c60b7c16a9087163a27648214011809601a47e880410bca41ec2e5908520fe13d400881fb04563cf45eb891f2c11004602085e520f641fc27a804b00d201542f385cb032e3a4441a829d266204c43d18f85007e013cc408017020a013483c8a3711d226648328011031601ea026c5110099013e842907f20ea2034220866d08e1012e020817305ca3bcc02581f7008205cc842804f15e219b4a30907e809f012c7c2804102e2179483d85e7032e4214748808d1e7a088c83a8d5307e60fdcc4090652086005c3c1818b067a036427884f320f201363cd861e809701040b985e520f6172c8428e910282076c06990751fa2266c8bf859d0b72086c5788e6327fa41e2020c197159201040bb81fb04563cf40258f850d9641e402693b11de501360208ac9032e05dc115804b03ce3e12025d739021e011e75684e480832b247e88197210a3a4409981271f0a011c025931b068e01040848da113fa432424240419de63cf410c959f1de63cf407980630066210c420804123da4194a7891a906062f7421a404b95923f440238ef3024e3e140cb81fb045605b40318f3d01e644344218041082e4192023c13315923f440cb908505ca08ac116816d1ab23cf483a86310c4a2d4c9a9958120fd0106427803f023610240c58011105613c418c813e8023419416082cb059e0b1c00d9043208e421c812801120f1006e83282c70036409201ec3f320e900ee79e8ff720ca039404f80b9002e0b2c0c78101049661d4436886f06720cf48f688b7208602ec1818435298a51a41cc83d10821007616d801c806b02940838d19010e00d4077855703f641ec842803b03ce07741158f852e963ecc65d85d70d5100ee0188d19020e029401a855720f603bc0fd80171fee040484283032e5600ec8418d891656419201dc67309ee085a01acd190e5634641778e91134500c668c8e91062a0c944d1402d8cde4212010c13b20ca063c748839924b6008483a803b10ae21ac5b7912501e2040c08080f51de641fc8238f3d063a029c1a5840480430ce40c7802120860f6416091c510de2dbc08080f5208e26e479e4021867253141a683030041008e12f94c528d244ac18183390043013400b401ba0ca3a4416082cb059e410c823908714de00d400d401da04a0b54821825d00a60b8c843809901d2005c02082bb012a076c0f38fd11de610d405080fd06d220dc419887b0b9259ac582839920f21a4c508801d1f66049440b849f099e16e47589082803b3a4409391351aa616d483a8a63067605d4379822b1e79006ebad93ef14de0e2c0a683c8802b13dc27e907b094641e2008c25f138e12bc16c8e91022a14fc84180151f0a5ee40089065034659d41e0907520f6006c09a889d1fa23ecc2e982130152109a00dc3ef1769005629f9083022a271c16c8e91033a049c094812d2b0e0ae47d98fd128d641ec83f834f069a174c79e8f151b9d004629f90830326102427e811b005a00d412f84af05b23e142b297b9298a0a3418e86931de614f4a0884be8017179c465400985b204aa002c58904f900060028d9500123a04067801100ea37bc2d480011a9a077402f8dd28003002474080051b2a16a400580cf000236cc08e801d00a2018434486870d0a12d41e2884b013e237c6b8855703a500460008db3000a365408e80091d02033c0458859000236cc0028d95109a002425a8e808013002c00a8d71021a006c73c80111a9a00046d980051b2a047400e80091cea143c02886890d0e1a1474285d709be238447388e91032222c43080a112ae35fc6e981fb044237bc7928e73034a0ce41ab80811cd2389a00ac01b1cf200446a680011b6600146ca811d003a002c0048e7500a21a24343868501e6027c40e88191116238402384df002a136403a815b1d1201e46f7829b034a045c7cc8e26803700446a68e85000236cc0028d95023a007400580510aae35c4079809f043e011a008c0011b6600146ca811d001239d4005850f00c234dc2a181130036167451880c50e5604fc008884b1d12237c00a8e79098a0084355401b801239d400580051b2a143c0008db3003623a4430802312ae01d4b288dee8047002c0048e751f6239e40008db30bae3a1200dc0091cea002c7d88e79160e00c40088e89002b13e403840118016))) (q (ReplayFast.packedGroup 6 0x4a6c5b7925b004221ac42b950507a20f64a3490428013215c4359832800f42140028fb3001241ec2eb800680135a8c0008f85000a3ecc7fb81f9041219bc004959101ea00c2004c0011f0a16742d68fb120f1001e84280011f0a00147d996a31fee082433785f515e2342c0e086411a0900060008007000a3ecc0048215210900260028fb3024a0074008800920f1004600880051f661b2c84187dd0115002600081e71de6028400e80051f660494004883310c60062004c53d001241fc0028fb32af2584403780fd1e7a0574823802d2106551401d402d801241fc00080051f6614542cf82c900fd007642c8865000a3ecc092800103ce3bcc0508019836a18948424009800a3ecc0048fd1024a000484282150c4a079c2348ef2802719ac84240118002076c7e8801120f2172c0028fb303ce3bcc29e90850142049410a86252a99004635c80010032001484290830b9600047d981db1fa2003e10a85548013076c000400783b63f42000cff7210a19bc0038d330b7241e48bf85b30b3a42147fb80051f66055400785cb0bae17642ea907b0002040c07a8010800300147d990850412060c126886b10da215c8f6800103c23bccabf9579001258f2000c86d122a21ac43180051f66421410480011fa218c43128f4317ca34740db853b0f31003e7fb80051f66004cad9800f03c23f42009c10301f603d483f8ef31e7a00d4298855727fa41ea008c03120fd003e0028fb31fee08240c18ef306d614f46de400987a206840028fb3001216e40aa907909fe421c88c96a100fd002600490870a0650f483f400987a200147d995cd223201fa003c0050fba420c7fb9085000a3ecc1048183003a011483f808b1152003c7e881e11de60dac07d886d1b7a12dc8f685310a7a141400a80bb20f2421cab4874b08690016002800700220024790801e80130044004802d000e001463a801f16d2202a008c009005a001c0028ff7002600442618eaf1f0a051c7e84011800e004422a403b8aae41ea018c5571e7900460098009005a00147fb8e9109e2144428585150a3241e483d907f210e010c02a810300222acc0c7818920ca3e141f283f10292055463a402d800a3fdc842866f3055006e2d6907880230b3c16180108027001c0028ff7210a07ec10195551fa1004683283ed2085001e0028ff7210a00b484186733056004483c800720fe42140028ff7005a420c33981910206172c29a8364800f00b484180051fee06442e590850ce6004483c84fd024247fc437800720f6155c38d8f3c8023001c83d85eb210a00147fb802d210619cc2e58e91002614c400d907f0a863bcc0fa81f9025e0654c158c75099216f4018820104c615a40084031993e5fe415c85570075006e0c8810306ca0e6c3064013800e41ec25185070bd600147fb802d2106064484286730b963a4426284cb0f4a167444e801b20fe040c2808365024223fc00980311a32168439889c8806314e4779401b800e41ec28384a3099613143d280051fee00b48418191210a19cc2ab8f3d002621ac38d4013a10a00147fb802d210619cc0728af102e63cf407a800720f617ac2e591fb1236443406d86691fa20ce43fe8233039a3c02003c0051fee00b48418191210a19cc2e584f7024223fc48088df23da28dc26b9079002600f483f801b000e327a00dcff70a62150c7868ef2800f00f483f85cb005a420c27b80051fee06448428673024223fc46f84d7093e28dc83c84dd120a006c003810101f603d48238ef300623cf200dc2bb0da6006c0249087002e55a41629024807b172c016908309ee00147fb8191210a19cc090890511e2040c2b7402d8b9600147fb85e520f601042ce802d20fe00f40c48f850b7256ec83c403d800a3fdc842802d20fe19d4081804b0082179483d85e10bce172c748803f009e1e943be889d009a2bc441a820f007901362ce80051fee42140fd8231074a3f44435886d11be2134b05956d20f216e47c2403f800a3fdc842802d20fe19d4081804b008218442f2907b00aa066c2e58e91009e013400b805103f6083c10190751fa206cc1208f8520ca00fc6b14051833617940208611005a41fc2e5907b009600147fb8103210a19d4027804d002e45fc1d2886b10e2237c2b38c9b1942582c1668718809f00147fb90851e7a039444d88710e3501360028ff7210a19d483d8b1b05be0b6483290ed204900b60028ff7009a00b408080fb01ea411c7798f3d0ae600c2026c0410bc2179c0028ff71d22063c0c490651f0a09c42dd877d07663a4a016c0051fee4214337804b008216742f2907b0b9601340cd802c809b066c0028ff7210a3a4457897bb041e080c5bb90751fa20aec0d9956b1f09012e02085e520f6179c0cd85cb000a3fdc8428e9100e601dc27a84f320fe41e42dc879b0b6e04c4337802d106a1ea41c7843f065d01060028ff7210a19bc699402d83f600147fb9085049a21ac43891fb123619943128fd1046608c483a8f3d1136036c27c833f210e0ae4823401d8206140425b4011886a2d0a004c005005a3fda002c00503b63f440049083003a41fc28090850ce2079c779853901fe47bcadf40058012420c7c2818d003a41fc28090850ce200442e58121120247b40028fd103ba023477996151e7900160d58004803b1abc00e8fd1210a189400490830cd6) (q (ReplayFast.packedGroup 6 0x261c387a3012a023c051805505fe0bf422d81f1043a1f1c03d816900e22dc446498352bbe02340cf8a23001101c61c387a303e21f1c22d82f905e6101c05483c700e2025a054c7c7011e02543d18d032e32025ec1a95df144501ee1c387a300aa07c43e382ff05fa116c17c82f30146023c04a807b265602346819719306a577c0e1839480f7015417c87a308b6127202ac0a3011e025404b83870f461fac8918445015202ac03d8055093a01bc3e580cb142a114c5f781e112e260443de911480ab0e1c3d1926f00aa5b0a03dcc0d070e025c04780ab00f602a424e912281570e1c22291230482065450a40a9870e028c04a80790fd658cc5b880a5029e0f240d18199014e0d6c4b883712a8607e2053c5570bdd0296b198387088a448c3d187eb069a097c87987bd0f8e0a2c09a85c281471d0c04fc7a32f4d02360a78a1481170c2464080898ca6323203cc3870a2a01e41e483cd034e0b6c03fc579010101ee0378f3280f3068428a81550c3d01de16a82d1078d01d616f898080e706fc9c28387261a5f9466740718232522a037c41908360202036cd171f79008e011867f214e0bdc17d839115c101ae3108c7b1862333c3d686530e4e021c59e82eb0a8a2ee42258439171a01ac8d9896718f101ae1c087930fc225f44bd90c30866189c9ac899118f25de463b40358076327c699803500d643a46478c370e4e5904b0b90ad10262efc2248ca31eee1e4c1c087ad0d762e4c2778c830546259c64e406b80d61eec647406b993e0e6c3108316806b00ec6998c9f00d6205401a81bf007634cc64f806b102a00d4650806d172601bc37b8c4680df0754629852e80db328c3d6878d0e7a01b4601916f12f620840378c8f03aa515463290b308925c42037c643134a3192036c48324de0e346419371037e4624b748b4308921c5439095af1d42528201ac03521d2323a01ac621188e4efc7bb8ca1194630dc0368b93091a1eb464d8c3719421e3401a8b43089e2fd4000897308d624b40aa83852dba113464e406d9b4e24d45a1406b9a66503c11a8c4680cb0194035848115f101ae3f680670c5500ee57880670c560194035969708921c9c043961708c22b4456c8ae505d601942b993bf2f3a46ac57980b9095e00ec85e406b80ce2bbc31d8ae880d3162452f4067a1d20196578806515d21914575406580ce5f0c032406795e22bbc31c8aea80cb2bc45758ae500d201940358af900ce18f4577406b95da16044098af70f620b9c56f86972b0a2b5423691512f564b1c2248ad91fba2bca032c06929560192034caeb00d2432c035406995d62bc4576806b00d2191c57c406b95e218e4577406995f62bc432b87b70e522b945758523134e01a44be8c0f23662b5457a846f085a13a4853406995ee0b9c3c88af10cae1edc2c088fb125a23d48bd911715ea1b3c6908af307021e7c9c6848e80cf2bdc294806713ca470468888130f8a2bacb86979e80cf43a4032caeb15f2191c57840638cee16a463a4061871e606202fc4eb0442088c10d8f0480b716b427f8e8280ab5c04241946880a73bfc5cf8efd04121c0a028c7290a2214642a3404fa46a3344c348cdc809b1f9c38b404b8e9e1cacc16404986f25caa022cdf31fe9010e17596bd061a0104953883a80835af405e830e807f147c94e90c7064e2c9201ec46b1a52000201dd2471ff100d6ba483dc801310dc00440318fce0d42007c5d1001d00b63c98954804712341b040218f1e450200ec0b50111006e3f382b280331c4c058401585e20a02009c5890c2500463f184b2801310f421d400781561222002c5190771000600390830026001c84180011f0a00242d48007210600147d980011f0a04740c08e91243204fc2fa850109fa141427b8015109607ec83f9079210e41ec34e885702c20f44132904307b60f6483a90650d4a16647814009800e00143ee4007800a3ecc0008f85023a0604008813f000e41fc84280051f6600247e8821500362bc433a8ff7034a00047c2884b10ae00644ab401b800a3ecc84280091fa20854008800720fe00047c2801b1fee06942fa80198b96175c83d850b0c3900260008f85000a3ecc003907f00320044842801b1fee089c79e80f91b5e41ec28581a50011006e0fd811d020619d4a914019a10a001c83f80051f6600647fb82091dc10066ad69085000e41fc00297a50cda2bc2008c011003216740008f850b5a41e42889650802300047c280110a22006a008c59d2ca21674003907f000a3ecc0008f8503023fdc081801d1fa23cd4435885712ae172c008401d9fee00047c2800720fe040c0028fb3023a060400e85cb1e6e057a00ecff7000e41fc08180051f663fec18d80051f663fdc0008f8520fe040c8328e7120ea0f441ec90432b320e64011925a800f001c00081f328c2069428a80051f6600047c2800983f61c42003c00903ba3bcc66b80070b9600147d980011f0a04740c0801d0a6234e40af85f510b216748f696111e7a089cb568474803b172c0028fb300023e148658cbb0b3a34e42fa4009800e172c0008f85000a3ecc7fb80190bea00740048ef30a86006a004c0051f6600047c2811d030200240af401d800e172c0028fb300023e1400c85f50b3a335c12340199fee00147d982092109001e003917f0c2900467fd9065000a3ecc0008f85023a) (ReplayFast.packedGroup 6 0x2ae61991c70c761b3494e86b0814f00ec0158095010e2cd4056840b17e61eb43ef8399015618e4910835d0d9a02cc396879f014e452c4be94c52f8a30ec05a90cb186502d6247839d07f102ce3668bf30cb6432c61c8c330d9e30eca0087c9016902c632d87ad0d3e02ac31c835d2fae261c3b590cb01662fcc6198b35187202c436786cd1876500405ac321198502ce32d87ad1ede11e459f8b4526f216041eb402b8076196c043809500562574857937908f202b459a402b81660254043803b0f5a1e4c3ea8d550bf202ac3d0899b00561a7a059c095010e00ec32d87ad0f260d7431c80ab0f421a7c22486f9140e280c59a80ad0faa17e430386050bfe30cc2c4930f30ce07b47b389ad0e9a11442d195b1067211fc24d8464815b196c3d6896512ba48dc857936726c64de48d98bf3170630ec053940128265a32055cc311ede2cf2053c65b26f246cc23c83352ef230ea04ac399012a1eec230898700f902563108639062d01f60558c91192a029c61a8c8f00fa32643d680ad0166320404585ff01721b343678095016a324c5c887670f921b0c39e84d522d902e63c9948719fd02d63d687df0d9e02546498b910f921cf43ff897d25ba264414a857f0f42217a059c7ad191e296414a80b10d9a1b3c9b58c9281634b6c67f40ad992a01f464c8c910d06029c61a8fef18024ab464980ad01621b343ae40b1a6d63202056c37f0f5a323c3ef87930bfe353c4af89510b020c5a03ecc91060632540538c350de23fbc600837f0f6602b4367807d0f82324a056c81304de1c744f687d708925c1c8bf8c72814f02ac1818c8f1922629405380ad1fde1f1403e8e6526b901f66488c950d9a1b3c649807d127e346c362811927e102b6648844b0702294c4f683630d9a01f2053c71d0d0632543c98a2508960bac1c087e3085233bc64c80a70f5a025467f89dd13da075c4948931246e0b2c207882f112e259409196bd24421f44302882c812b1b3436780948157021c5a040a9a0e218947e740a78f5a112c1c086bb172102960de80e7018d028e2778b3e813f13bc619409788c230f204ad4011925024e23696e481232f146448c3d04ee352a046ccb5222e3232041d5c71f3a156a016c92d114e25acb7e802c80ff30e40708c0480f70b8caec40798f621614b9a834280ef0ba41768b3480eb021c5a482e905d62e643808c3c805316342d780291e3501ce22c81db070e5f4a038c46306f5015e212969b102901562c08d2080a7262cbfd8e9a809b01348b48b971726195c2958b8e809b4de45cc401fa1861774a368b9b010e2c8200cc009070e1e8c00c8757009a014c02a807102a60f3498785c1003e015c5874055809a002402a4053809a0024029805480e30024b6f405380120134038838700321d5c039807500a61ab400f40538012013400c87570f461ba4289805280eb002400c87570e4a481c2ba4071870e002400c875700e625840384073813202440398d4880e30e1c212930c809b01340aa807080e702042939032809b00647b583870012400c89187570f461fac1e48d49034e0204abb804c80e300641c380090eae01c41e481a72cf901c60d0967c803300640048ddb00f5014e6e6801f25a634ca00cc019070e4aac02983cc80330e1c1e68019088a0be468081ee80330e1c1e683c900ea00243d1801925e6448cb6d971f06f61dbc188809328fe1a8c2128bef08b6007cb7882b10b8d01566e68d3280a734040fc404d932e576200cc387079200640d383cd0012071c0fc831d1a025c74028837280330e1c1e48009037e373412089b91a490026029804d0032002403c8c0d00e2007c2f6807280a700640048079003e045ca2f90f5011901363a1809f0033013400c8a2b00a620240e5805480a75ec400cc04d00a62024891838725561f043bc80570f46406c0048079047e0064b2e9161265232ea029c05300f201dc7b3807b82aa34ca03bc387009a1f1402b87a3203601e41e493a700ee0a1c5b289330b8a32ea03bc04d0f8a0e1c1e4971500a6015c54f4055801201343e28b6b00a60e1c955844500321e5401d4053809a1f141c397ad2fa6053ca2f404d870e4aac02b800900f21e8c3f5877d009a0a2415891232d1e122c5b580551e4a202c460859d07321d343a38aad0aa637640aa930d19ea4c2c626803b0a66014c5fc8dff0d2a0b342828e24809b1fac3d183870efa01dc2cb880b2e2202cc3a1862d009901de3d1901b00ae32ea004c079070e1e8c00480572f42297c3e181f104765a3c02a807700f62854998807f012e013203fc0090e86456203dd71505b64e9c9858083153d01de1c387a3078e5f5404a4055870e1e8c5b2815704f65f747d040098af2028c03d807f00ee01e41c38055088a002491480978aa617ba03fc38700aa111400487eb0d66025c2df827900fd025e3f586b3070e111489180cb012b09ac03fc1c7043901de3f5805512e20e1c2229123001201e424e92290e2e029c22f8077014a2dc203dcc0d00ab01543d1845b05f21274004932b05fa0bfc10e871500f6070c01c878b00fd01ee995838700f6076c04a8a4280f74cac00480550f46116c91482f900321c2c01d87fb00f5025616d83c880f720545304071870e046403a88c880ab015403987a30e165e9a02ac7a308b61c2c0049709084a0b8c3a885451029)))) (q (q (ReplayFast.packedGroup 6 0x1f941d383ad081204ec3cb8f2f00c21e24358809b0e66153a026c44b05d60e043d687df0f261a0c137871d009a20bc1858929111e228c67f8ff92d7a0a4c1d686d7081e016a026c44b05d60e043c9857f009a230c3138432809b09bc49188a70705010e012802d83f600d200fc0a7010e01043d6801f168630dc6308b92803f007c01580a700821eb40468043005a30d43608b8280875f1c026402d8702007c020802b010e02341cc80250f262cbc23b86530c7232e45908b8d138246cc37d86eb0dea112c5cb96410f9231245ca802d11f2257c02186cd0e8e471c22b8b8e80874dac9ce978b171d00b613787ad0fbe1e4c4958891114a254467f96bd05260eb42c386d70daa36b200fc0a7010e25ec861801f168630dc7df946c803f029c020808d003e00b45978c34805b007c020897d125a021c3d687930c7200b41c0847716422e34175844b00862e3c31d8585238e25246a286cd253a2e52021c7a1010e2c844be892d12fe00ac02087ad0f260e643e585891e962e5462492d9172e2e2c34287391ad100b6020897d125a25fc01580a7010e1eb43c983990fca2cd45c18c310e7a01dc3d0869f089200b43e580950b120df47a58c3918924b6461d8c2f0e461cea016c0a718621a7c2248087166a281c020897d125a25fc44a92370f5a1e4c61980ab0bfe2fac31d91c718721f5427c807e803f01044bd90c312fa24b44bf8895246e029c04387ad011a1e4c0218639005a007c5038b35170630cc61880ab0e7a01dc2ff8beb0c76471c34f8c390faa13e4224807f84de1c7436b90bd081e5af425083e0803f430c043801e80873d8c61a402d808225ec86180870f5a18e4016801fa8da007c59e8397084500b6020863912fa24b401580a7010e1eb43c987e5166a30c43d0869f012a1624224837d1e9602cc61c402b814e021c020808d0f263ddc6778b310ca618e435b87a10d3e112402185f90bfe00ac987813b005a37cc9bc8ee712fa3ff456e8bf2805b029c7bb8041011a33bc32986390d6e1a7c02185f90f4217fc015930f03c61624c338025005a024c9bc402d808617e40538f770082023467786390d6e1e842ff802b25a612bc2c4869f0892021c59887ad0f2625fc4be9237125a42f403f872d25b200b431d8bfa8087029c7bb8041011a33bc32986390d6e1a7c224808716621eb40128793073202b42368c4518b602bc206840b1ffa0e0417580b112fe25f44bd892d21861f4421986cd036202d444a82eb010e0e640128cbf22963014341826f0e3a2ecc02140b58fbe1bd439c9203180e16142a6841c8163029c0578ffd081601047bb8087166202346778653015a316c23687ad004a0e648d98c07197e15345898bff180a18ec2c289491e9e0c2a057c041014e3ddc0438b31011a33bc32980ad18b611b431c86b70d3e11243d687df004a1e4c1cc87d512be257445290af197246cc37a8cbf015e0e040708293180a2c4c60340af804a2fcc61d89e10a3615345899550815b1eb43c993791dce25f47fe9324814f010404680250f260e648d284612f920c5c69984432e0e18e45c8870f1fde310a04ec7cb0e7246cc4bf839f12f902563e58c5c8083021c0468399004a1e4c3f28c992c922d34be48c4107020bac2258095191a1f2c0538531015a32ac200826f0e3a16743d085890efa29241c8809b2bfa12bc26090bd125e14944948931081e027487388971156010421983ad106e06bc3ad40adac92328c3f2879f0c7231fc2c48a49121d029e6378ca3011a18ec64c4095811a326465180950c7631ba04ac08d193216143d880252c925f246208087169a328c1cc87e50a3e15cc4ed96f3095e02541858685195632c43e48c48812b161432887b10bfe0e043f08793129e1da441788fd237a25748cc8b6728da056426a846d0faa157420480af07f90236bb68024805730cc0708bfe804b009469990e9004a34cc8d2808d089200ac0128af10656323a046c025075100ae01284811a65009601584810049019626095fc804b0194015839910260234639807d0f3e43c493e844908c230d45a887e307021a5cac28025172211b4649834511860fe4bc1408d805601e64098cd480cb01943f0862100561e4c0438639052a2cf4618838105d6112c9a788c3118e244403c94ab18e10196032802b811a46943dd802b193226f4200408d810e00ac57d802b188202348dd87a1169a112c1c087e305d622c43c983990fca4d3c46288c3118e48dc48880790c76323463785890f9629243be890f072232ac04d90bd095e57f2046c02b18fe18e464c802b18fe5d2c0158b4d1882112c1c082eb035607240e28433118602546208381169a0bac2258433118624b445388c5246e5c1c45883990f9202346248cab26ba27ac14990bd0f9a16946a2408d91621f24236833528020abc3668759011a10240308b02812b0e043f18cb107f20a12015c7930f5a00ec32d802b0816025404380b10892029c1c08f6f08f21be45a093792f8225ec2bf90c3085e06ac31840a7807600ac2058095010e02c4224865b0f260e645f98b35015a029c05a8c3904de02ec61985ff238e00843668c3b28020a9c190849b0522409a05dc7a10cb61eb43f285890f961df41be8f4b26c646cc6848b82816b00ec04a8087014e2cd405687ad0f2643a41ae80ab0b1202ce96c863b185d) (q (ReplayFast.packedGroup 6 0x3a5c20f842723121f2c16d80af065a00540f380c50d8d00ce17180dd006503a60588d3281cb0454084898481c31e8c4cb83e70be1037e0aa87a30b162d64a2d8a171092187206ed5770fb6027206dc1e703d63e5a06cc78f0d9e13b2010d26125820082046c6530cae023206bc2e32615035680191710edd034e31e864718e5006622c8018804f1f0c3f385891196009c1de84e719f2158a068c83107a5033e0f386151f8643a40554001813a0002065c32d2dbe3614b958517049d00ce28c81a7010100be290823d007500ae01780330e090046008802a80af004402b40c780225b8a060c011076902fe0088fa6817b004466740bb80223d8205cc011183d02d6008920c8167004475340b180221802057c0111a5102b60088b3881570044623404f8022013a053c0111dbd029600893c281470044940409f802247c204ec0111029026e0088ca8812f0044636409380222e6a048c0111a4d02360088d06811700446574087802234c2041c011187d01fe0088cb680fb0044695407980222f1a03bc01118f901d60088bde80d714a438b406796f63f12032c011194101860088c9680b700446594015871e005200dc3e9083e0fa411687a308b2006c24c40418022482a01fc011170a32da01ec011007900e60088c8a803f0044325401d9b96427a008c01f0022018400e8bb92d4a31fa00ec0390023018400e87e50ffa00fc00f804100221e8434f844908ce016c5dd8bb1178a194c03280e1174e02541be85cd09de2dd2008c01f00222ee4639973b0db9019602d803b003e1be4224863b2ce22eda030c0550f4e016e008801f1779015631c982a8083004418b401d803a00fe03096171a65007600e87a70022007c5de86391771007600f8011003a585c5de401d803a00e6b0b848100b500763db86510f42007c2e580870fca007431d89492ce25cec01f844908c22c8c5e08bb110061c7417580550df225ec5d3803b218610c431486032cc62dd44b38bc2803b007c00e961716ea11dc23f847b176200ecbe48ba6803b1ff42e5801d0c761ac200ec7fd003e1f94399973b0a3e0f0c00e8bb100821c5c23982f7174e021403280390376052c06f4061803e2efa020cad70082016e00f8bc8802301e4294863303965db402d83350a520044319405b887e1c9c55b404d8a5211ba021c1e508dd010623c8bb0802343a400f87a7178a432c0088bd3038a07240d5976d0f76021c03380231d722c8c5dc8bc9176231449bc86cd12fa25ec156892d21862f0cb7680210892261c5e040118f4e327c0088bbe805756e440a402596a6326200fc087003e2d2464f802b0076016c65a865b008232b439c8025137a0ddc61e4041803e016c65a804118f600ac0438399004a26f44c3804d08920242012c02b0076007c64f802500824c5c63d988b010e2d241cc8ca7052209bc02186390c8a3254b568c6a80b7016c3cf97ea80b700ac0128041262e622c01d8087003e2d2464f8399194e0a4413794ab008732242c78659205d0106012802b0076007c0208481196901068d2869f187a11240ef86f913363252015c025010e007c5a48c9f00ea5db412b8c9500560db465a8041234a1a7c61e844903d20e042e68b99008632b44b38c0900ab11ccb4990c51249010e043801f169228ec51f86850e7246cc4bf869b194e4a646b48c6a8083007c02040258086007c0438c9f004a5db464a802b0902469465a869f187a11241c085cd173201548c68c6a80ab007c0128c9f2eda0c02026c7c71891010e00f802500835db464a8e3f193d00ae32980c91969009601290cb003e327c0128041010e2d243dd8c3d0896010c0158c7b0c2a19147b3857d18d61fc40f290ba8087007c0128c9f21d214a430a862f135a15cc0414041a962266c635864518f500ae3d086232479009600f8c950076007c64f863b0c7231ac63d87332d2e44f422480970df2204c65a40238bee196432d8c8c803f00441b680248023021c02087ad011a00943c98399014e00ac00f804300222cd461a86530c7230c402680231872259c61d91b312fa24b43e887d501561b34204914b298a3db2011c023017101362ff809e80471b34367869080230104021801f0056021c3d6808d004a1e4c1c0804d1682194c31c8b3d00aa2d143418023167e17fc2c282a300225d7c5a340238b12008c5a386cf01390156043804d008602345a08639167a1a7c2248381004a00ac00f869300b61614051404d8082010c01580a7004a013402a863900d5015602683810082010c00f802b011a00943c98c7312ce324c030808b00aa3202030c025005613bc00f404d80860094015801f091a021c020808d0f260e64026807d12ce324c03084ef1901018627686cd197e452a026c7a108960e040208043004a00ac00f848d010e0e64026805b0afe1d8c2c2807f00c232fc3d085c702965b54bc88c67013657f2030c07700c101fe32982eb0fbe147439184ef12ce108464340778f421f9426484c1190a0294292406189de252202dc0430082194c00f802b0f5a00943c98d210c760184451895d00b601dc6348023129101de264807680b71a7c3d08041004a00ac00f848d0f5a1e4c02d81eb03da0794797899f04721ac4b6e81672532329202dc0250056007c246879300b609b4bc8807792ce3292030c7df215e4c4c417405b8f42) (ReplayFast.packedGroup 6 0xaa010c00b004100ce00580328003002c000407f8016326201fc00b007d01060058040804b002c012407d801648ca03dc00b018d01d600580b880e3002c2c8406f80161c3a036c00b016501ae0058df280d3002c97a406580160292031c00b0139015e0058498809f002c24d4045801601fa01acf97070a0f2c7718402805b002c0224023883e013c838400d8016008c0328ca3099a323c016809d006a1984321802f2f660032016c00b194600b461b8479006900b62668c8f00ca008c02b8643005d008e005806319462e4c016803b08fe01a40118d330556126c0064069a196018e005809d00ca323c32196ef005d00460f5979c8017002c05580630fce276c11a89ab24e60d5400896990855018e11a972c80bf15246d5802e80bb326431e807e80a7013c20f80a880a318ec03040478382259c686403780a24ad2004c009008d00be00f8c65012e18f48748c628057251c04e8ed4805300dc01540218076028c036400f8dc61b84040400bae96474400780290452076c0e581c5039210fc0ef800b04c209a401783cd1331002e0148229001e072c0e281c900a6002c525898a801700a411481dd001e072c0e281c900a65dfc0ef843f3116076cb6690cb21d234cc00587e70aca01ac06096cd21d21c24392872b0c5e3c9c26887871d5225e42b68bc517a601d45ec802117b5014e21f87e71e7e00bc035874319a900beb6687151cde168424a4029801e432c8748d3300161f9c0e08f67135a1d0c01d86a500b9003e86590e91a66002c1198ac926e61dd4047972f01860fdc96189ad0e8e244c029400b8a5243a48f386148007002c00195b90019002e001802f001600ec12b800d236e5a6c408805f0ef2423c0079311083e013c834400f9a66034c058400d813a4252001c02f001600ec1218109001a172c85a95b9013a3f6c7de8ea30c4a000c9da90910052111c007806f0e163bd44d28a688007049404e800320d606149dd815f0142216477a884d03ce07ac7c48a3d000100a604e8ea31aa24ed4848866b1a66327c04a8f78801b002c00691b70051017e0678615102218742888796805300ec11a80aa801b00bc005803b04865d2c0068c810112320a006c00d00523e4a006c5d100be155c006908b1e623f5a02fc5d71fa600a63128c990cae323a006c50b280d002e00581fb00bd002e0fd802f00520424bcb825b001606747c98fd91fae3d6c33585d11ade16a490c81b90a023f4c2ab8fd48017002c0178029021207ecbcb825b033a56e4006874700d208547db8f551f6a38040314069ad32299c7dc860b211a01a4031908922c21702006c1fb005e00a4084979704b606740bf898d00e2299c7dc909320d2182c4b785050f9e21d40068855211224242ab860f0cee4232038c2151f763ebc7db87cf0cd6327a02fc09d0076002e0058fdb1f7a085484a400b8016086c5d28fda8053017c014406f93d2293c0554031803600c2004c4590011014eb66805280db021c32a807c80d304742e986770371009e0138f2907a5015e39483c280a301cc00c404f80a2013c7f74051a1d23fc405f86471739013e5ce863d017d012e4d28935007900c60fd8035037e00c40494047ad72303400c825901a900c631e86470c922e445c691a71715009e397827f01a1006e0df84872fbe0be41ef87eb09a6452407687452ccd005e2bb868d1b99002e7ef82131f89000e00d85150006501c008802700361454a038117034a020498f82db14f6167c2cc80030bda0d6400b81eb03d2402c005841f24de00f2005c80d0b9607ec1cc977100de0ebc6f98ea31f12002c0364017802e203404082db0002032c018800900de37cc8148305166100c620f926f015d009ea30801b804e00c40d2801b23861d5a00dc031004e006c62b875680370964018801b004e06943ab83b92e12184442480bc803700c401380cf282a501c30a8e97082e1e8c02381eb03be0edc00d8b592daa021417d80e71f2202da023ce97082e501c30a803101be01440554033816a020a018c003034a027406e825b2b725a6c20b40278066069428c861f1bf614fcaeb807b128e1c1c3aa401b80de10640388f6a8007000c013936b22ce0f9c06b4007822e0392001c0071496069400187fd013a00040f5801b004e0e8412d84e503d2077c17182df05b60b546c285ed0ea249e438395a3006204e41c985e30af500c601e80a71629009e5259415008d000e0018031004e027429f89830ea9000e0d295812196000a013c0270063292c02580ef00623932025d159079e4c52013c09d095a4abc7c8918b0095000e0d285152b0215cc30f804f034a517c3f383cf019203bc3a18003004d001e52581a5089203143d1806900660374bcb809d00ae1f9c404809905b64c7c7568dd92c3a20041c480c908fa12c4003406980d2031452580e108321392070c0f1018a01a407081a504b603ac24b970926160b5467d40f180d206941e7825a81c30694034825b01c2510c8ac841681c3031407085ed069260b2070c7130f460bd417782f12d76265c07080850c2903aeb9096b9181a60b42f6406984b20314b8a81150f46292c1f183eb07ce4c5498b9577139e232c03487133119031607780eb018a045400b40c5834a096cc448c57018903be06e9797083e124404e40eba99e0d8c0d2988904b603161148449034a))) (q (q (ReplayFast.packedGroup 5 0x340098003001a0004003865b0076003c93685730a3e49cc3df82e1028a0c8c8b9400780021eb4001800d000e1bac38f87ff005e25f41d58573125a1b347e485f900223732003c0010006003400381eb2f3a003a003c009000600343c687ef12e624b4af98739303a1eb400386cd2442471c00a8b97171a2e3c2c480e2802b1e343f7896d215e4de423695f30e72607400b803b006203b431b91d3007a005401240178f5a1e343f78973125a1b347e485f9238e48844b690af26f207ec22e8649005e1ca49368b5d07860dc41ba82a9007a01f43458c3302d606a200ac4e312ce011c31e8c928013000c20480090d9a001a009c3ab001f192401740098f1a1a3c0ec895f0dd65252001c0030bf2007c022800d00c2194c01b801c8007007c0048003003e003400780170032006c29584ef02e61f2c937804500c201e404180930116194c1c086850f6a201c4ac897d015e160c93d8bcb00ee004c7ab901109c2139c00a8d850092131c56791ea8037000c00f8045001a018432980228033003c01c40178032005c01c40198082006c0364017a4de13bc019400f8b96003c0178017003201dc03789a50081006600f805500c1005e00f800f005e147c2b98045001a195c3db8061100a161447e92cb0bb5003e00f80610c760032001c01f001a011400b808d0006185407490a28007000c00f800d002e003c0378051005d000e00f800d001e000c00c4017801e000c00f800d0032003400b81fb02e60084015814f0c3e3d9a015c1fb02e600843e583d10b960e6400f8045001a3d4403386b30ca616542c9809118e65c1c02c85df25761efcbf484a5006900862e583991675006600c804500ea194c016918d00a5003e00f80098042003476a806100ba014a001c003000f0eac00f80aa8007007c022800d00c2194c003825904ae15d4007809b0116016c06c8039000600ac0564007803e01840068009000e00de2b98052801300ec00f8061001a002402280bb08fe4e0c049400980124d0c0348fda8013077431d8036800f001c0cb8008800f001c12d4009829e068c5948057009e0e1406d83cb2e7a577c02f40038012000c03a927300a5007e29490e9003e1ca4035846f2ddd01a60d68082806f5e740174009806e0e1c00c845905f201cc004806880df147c2b996f32dde0eac2608967311d01ae865979d03ca0774038405d80c626aa029c63b005d009e5078026805300a449a802e805300a429880aa805300a449a801e8053118c0aa8029087d000e1158227045e000c02e801b00de5dc4031805280bb08ac113822f000603b40354025804a002c31e809e8017002c02e402b8016) (ReplayFast.packedGroup 2 0xf40008313152218f403f4007800a000c006863d0c9200a403f802f007e14a4394979d2dde010c0004005800600340078009000e1124006872924da0eac2b982e123565e7449a804b1062373406680050d72009c6b24009800e000c006863d0c9200bc394851f2f3a5bbc49a89a503ba11bc5e740078006)) (q (ReplayFast.packedGroup 1 0x5bbc1a582f730160d7c02640018002308c00140018002001400397c300c9001e002800b00190006001800d000249b40074001800a001c03d8003001a) (ReplayFast.packedGroup 0 0x31800d00060004324802f0e5227dc93696f32f3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43662 : (runProg 6 (evenMask 217) (s43662,get4 s43662 0) p43662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h96 h103 h110 h111 h112 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s43662 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3233 u64 64),(R Z7476 u111 111),(R u1 Z4 1)⟩,⟨Z708,(R Z4359 u124 124),Z708,Z708⟩,⟨Z1390,(R (R Z5435 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2254,(R Z6340 u111 111),Z2254,Z2254⟩⟩,⟨⟨(R u68 Z161 68),Z3496,(R Z7760 u111 111),(R u68 Z161 68)⟩,⟨Z901,(R Z4579 u124 124),Z901,Z901⟩,⟨Z1590,(R (R Z5617 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2507,Z6549,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z351 4),Z3726,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1070,Z5000,Z1070,Z1070⟩,⟨(R u4 Z1836 4),(R Z5786 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R Z6898 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3885,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1242 57),Z5217,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6094,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2941 121),Z7132,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3331,Z7526,(R u65 Z22 65)⟩,⟨Z724,(R (R Z4436 u32 32) u96 96),Z724,Z724⟩,⟨(R (R Z1443 u96 96) u124 124),Z5487,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2295,(R Z6398 u64 64),Z2295,Z2295⟩⟩,⟨⟨(R u1 Z180 1),Z3550,(R Z7846 u111 111),(R u1 Z180 1)⟩,⟨Z944,Z4632,Z944,Z944⟩,⟨(R u1 Z1663 1),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,Z6594,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z395 1),Z3756,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1116,(R (R Z5060 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u117 Z1903 117),Z5823,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z6940,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4127,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1300,(R Z5285 u112 112),Z1300,Z1300⟩,⟨Z2140,(R Z6158 u111 111),Z2140,Z2140⟩,⟨(R u121 Z2978 121),Z7200,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3384,Z7595,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z756 u111 111),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1496,(R (R Z5520 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u46 Z2354 46),Z6466,(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨(R Z253 u14 14),Z3591,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u4 Z978 4),(R Z4682 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1743,Z5667,Z1743,Z1743⟩,⟨Z2659,(R Z6664 u111 111),Z2659,Z2659⟩⟩,⟨⟨Z464,Z3799,Z464,Z464⟩,⟨Z1146,(R (R Z5119 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1962,Z5966,Z1962,Z1962⟩,⟨(R u120 Z2897 120),(R Z7008 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4203 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1331,(R (R Z5346 u32 32) u96 96),Z1331,Z1331⟩,⟨(R Z2184 u110 110),(R Z6222 u111 111),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z3036 121),(R Z7286 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3430,Z7692,(R u4 Z145 4)⟩,⟨(R u65 Z843 65),(R Z4502 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1536 78),(R (R Z5589 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2417,Z6510,Z2417,Z2417⟩⟩,⟨⟨Z315,Z3644,Z315,Z315⟩,⟨(R u68 Z1015 68),(R Z4959 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z1796 103),Z5755,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u120 Z2698 120),(R Z6778 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z517,Z3860,Z517,Z517⟩,⟨(R Z1181 u119 119),Z5152,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),Z6030,(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,⟨(R u57 Z2922 57),Z7071,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4286 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1367,Z5381,Z1367,Z1367⟩,⟨Z2219,Z6274,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7400,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3244,(R Z7486 u111 111),(R u1 Z8 1)⟩,⟨Z712,(R (R Z4372 u32 32) u96 96),Z712,Z712⟩,⟨Z1394,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1394,Z1394⟩,⟨Z2264,Z6354,Z2264,Z2264⟩⟩,⟨⟨(R u68 Z165 68),Z3503,(R Z7779 u111 111),(R u68 Z165 68)⟩,⟨Z911,Z4590,Z911,Z911⟩,⟨Z1594,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6561,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z3732,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1090,Z5021,Z1090,Z1090⟩,⟨(R u68 Z1851 68),Z5795,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z6905,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3939,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1270 121),Z5234,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z6106,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2945 121),(R Z7144 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3352,(R Z7538 u64 64),(R u65 Z26 65)⟩,⟨Z734,(R (R (R Z4441 u32 32) u96 96) u112 112),Z734,Z734⟩,⟨Z1447,(R Z5496 u124 124),Z1447,Z1447⟩,⟨(R u46 Z2304 46),Z6418,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3568,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z954,Z4648,Z954,Z954⟩,⟨(R u65 Z1700 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6608,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z418 65),Z3775,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1121,Z5080,Z1121,Z1121⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5836 u124 124),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6945 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z595,(R (R Z4140 u32 32) u96 96),Z595,Z595⟩,⟨Z1311,Z5317,Z1311,Z1311⟩,⟨(R u46 Z2149 46),Z6174,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2982 121),(R Z7235 u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3390,(R Z7659 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z767,(R (R Z4466 u32 32) u96 96),Z767,Z767⟩,⟨Z1500,(R Z5552 u112 112),Z1500,Z1500⟩,⟨(R u46 Z2362 46),Z6486,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨Z264,Z3596,Z264,Z264⟩,⟨(R u4 Z986 4),Z4706,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1755,Z5681,Z1755,Z1755⟩,⟨Z2663,(R Z6678 u111 111),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z472 78),Z3806,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1157,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1157,Z1157⟩,⟨(R Z1972 u110 110),Z5982,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2903 120),(R Z7028 u111 111),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u78 Z634 78),Z4236,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1337,(R (R Z5351 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2188 u110 110),Z6234,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3040 121),(R Z7304 u111 111),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3446,(R Z7702 u111 111),(R u4 Z149 4)⟩,⟨(R u65 Z854 65),Z4510,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u78 Z1546 78),(R (R Z5593 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2426 u39 39),(R Z6521 u111 111),(R Z2426 u39 39),(R Z2426 u39 39)⟩⟩,⟨⟨(R u103 Z322 103),Z3651,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u53 Z1027 53),(R (R Z4979 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z1803 103),(R Z5761 u112 112),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2716 u124 124),Z6795,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z526,Z3866,Z526,Z526⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5162 u124 124),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2052 u39 39),Z6046,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2929 57),Z7083,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4310,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1373,(R Z5398 u112 112),Z1373,Z1373⟩,⟨Z2230,Z6298,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7429,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3263 u111 111) u119 119),Z7501,(R u1 Z13 1)⟩,⟨Z716,(R Z4394 u112 112),Z716,Z716⟩,⟨(R Z1415 u32 32),(R Z5466 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2270,Z6366,Z2270,Z2270⟩⟩,⟨⟨(R u68 Z169 68),Z3528,(R Z7790 u64 64),(R u68 Z169 68)⟩,⟨Z916,Z4600,Z916,Z916⟩,⟨Z1598,(R (R Z5626 u32 32) u96 96),Z1598,Z1598⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6568 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3739,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1103,Z5030,Z1103,Z1103⟩,⟨(R u68 Z1859 68),(R Z5804 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R Z6914 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4092,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1277 121),(R (R Z5239 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),Z6122,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2949 57),Z7173,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7560 u64 64),(R u65 Z30 65)⟩,⟨Z742,(R (R Z4446 u32 32) u96 96),Z742,Z742⟩,⟨Z1471,(R (R Z5511 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R Z2344 u110 110) u111 111),Z6430,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3577,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z964,(R Z4656 u112 112),Z964,Z964⟩,⟨Z1724,(R (R Z5646 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2611,(R Z6626 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z427 65),Z3783,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1125,(R (R Z5089 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1924,(R Z5852 u112 112),Z1924,Z1924⟩,⟨(R u117 Z2786 117),(R Z6970 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z619,(R Z4162 u112 112),Z619,Z619⟩,⟨Z1316,(R (R Z5327 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2164,Z6190,Z2164,Z2164⟩,⟨(R u57 Z3002 57),Z7248,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3417,Z7673,(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z782 u14 14) u32 32),Z4480,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1518,Z5564,Z1518,Z1518⟩,⟨Z2402,(R Z6492 u64 64),Z2402,Z2402⟩⟩,⟨⟨Z277,Z3620,Z277,Z277⟩,⟨(R u68 Z999 68),(R (R Z4908 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1763,Z5686,Z1763,Z1763⟩,⟨Z2674,(R Z6702 u111 111),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z479 78),Z3835,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1163,Z5130,Z1163,Z1163⟩,⟨(R Z1976 u110 110),Z5994,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z7036 u64 64),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨Z639,(R (R Z4262 u32 32) u96 96),Z639,Z639⟩,⟨Z1341,Z5361,Z1341,Z1341⟩,⟨Z2196,Z6250,Z2196,Z2196⟩,⟨(R Z3073 u64 64),(R Z7361 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3472,(R (R Z7731 u64 64) u111 111),(R u4 Z153 4)⟩,⟨Z885,(R Z4562 u112 112),Z885,Z885⟩,⟨Z1565,(R (R Z5608 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2459,(R Z6530 u64 64),Z2459,Z2459⟩⟩,⟨⟨Z334,Z3692,Z334,Z334⟩,⟨(R u117 Z1056 117),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1818,Z5766,Z1818,Z1818⟩,⟨(R u53 Z2724 53),(R Z6828 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z535,Z3875,Z535,Z535⟩,⟨(R u120 Z1212 120),(R Z5176 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2056 u56 56),Z6061,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2933 121),Z7096,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4322,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1377,(R Z5416 u124 124),Z1377,Z1377⟩,⟨(R Z2238 u111 111),Z6310,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3199,Z7447,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3319,Z7516,(R u1 Z17 1)⟩,⟨Z720,(R (R Z4422 u32 32) u96 96),Z720,Z720⟩,⟨Z1422,(R Z5478 u124 124),Z1422,Z1422⟩,⟨(R (R Z2291 u112 112) u124 124),Z6380,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3540,(R Z7809 u111 111),(R u68 Z173 68)⟩,⟨Z940,(R Z4622 u112 112),Z940,Z940⟩,⟨(R Z1602 u96 96),(R (R Z5631 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2582,Z6581,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z379 68),Z3749,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1110,(R Z5040 u112 112),Z1110,Z1110⟩,⟨(R u68 Z1864 68),(R Z5818 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),Z6923,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4118,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1288,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),Z7190,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3376,Z7580,(R u65 Z34 65)⟩,⟨Z752,(R (R Z4452 u32 32) u96 96),Z752,Z752⟩,⟨Z1476,(R (R Z5515 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u46 Z2349 46),Z6450,(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩,⟨⟨Z228,Z3585,Z228,Z228⟩,⟨Z969,(R Z4670 u112 112),Z969,Z969⟩,⟨Z1735,Z5663,Z1735,Z1735⟩,⟨Z2635,(R Z6650 u64 64),Z2635,Z2635⟩⟩,⟨⟨Z436,Z3793,Z436,Z436⟩,⟨Z1129,(R Z5108 u112 112),Z1129,Z1129⟩,⟨(R u46 Z1939 46),Z5923,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2817 53),(R Z6981 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z623 u14 14),Z4193,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1326,(R (R Z5342 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2177,Z6206,Z2177,Z2177⟩,⟨(R u57 Z3012 57),(R Z7262 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3424,(R (R Z7686 u64 64) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u78 Z786 78),(R Z4487 u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1532 78),(R Z5571 u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2408,Z6498,Z2408,Z2408⟩⟩,⟨⟨(R Z304 u39 39),Z3637,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u68 Z1008 68),(R (R Z4939 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1788 u39 39),(R Z5692 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2689 u56 56),Z6716,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z493,Z3841,Z493,Z493⟩,⟨(R Z1177 u119 119),Z5148,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u103 Z2016 103),Z6010,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2914 57),(R Z7050 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z651,Z4274,Z651,Z651⟩,⟨Z1349,Z5376,Z1349,Z1349⟩,⟨Z2208,Z6262,Z2208,Z2208⟩,⟨(R Z3077 u64 64),(R Z7367 u111 111),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3489,(R Z7747 u64 64),(R u4 Z157 4)⟩,⟨Z892,Z4567,Z892,Z892⟩,⟨Z1569,(R (R Z5612 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u46 Z2467 46),Z6541,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u4 Z341 4),Z3718,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u117 Z1064 117),(R (R Z4989 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),(R Z5773 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z6873 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z543,Z3881,Z543,Z543⟩,⟨(R u120 Z1224 120),Z5207,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6074,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u121 Z2937 121),Z7123,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4342 u112 112),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1386,Z5430,Z1386,Z1386⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨(R Z3208 u110 110),Z7456,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3234 u64 64),(R Z7478 u64 64),(R u1 Z5 1)⟩,⟨Z709,(R (R Z4369 u32 32) u96 96),Z709,Z709⟩,⟨Z1391,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1391,Z1391⟩,⟨Z2256,Z6342,Z2256,Z2256⟩⟩,⟨⟨(R u68 Z162 68),Z3498,(R Z7762 u64 64),(R u68 Z162 68)⟩,⟨Z903,Z4583,Z903,Z903⟩,⟨Z1591,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1591,Z1591⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6550,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z3727,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1076,Z5013,Z1076,Z1076⟩,⟨(R u4 Z1837 4),(R Z5787 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R Z6900 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3886,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1248 57),(R (R Z5222 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R Z6098 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),(R Z7134 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3337,(R Z7528 u111 111),(R u65 Z23 65)⟩,⟨Z725,(R (R Z4438 u32 32) u96 96),Z725,Z725⟩,⟨(R Z1444 u124 124),(R Z5488 u112 112),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u46 Z2296 46),Z6402,(R u46 Z2296 46),(R u46 Z2296 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3563,(R (R Z7847 u64 64) u111 111),(R u1 Z186 1)⟩,⟨Z945,(R Z4638 u124 124),Z945,Z945⟩,⟨(R u65 Z1689 65),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z6600 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z396 1),Z3757,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1117,(R (R Z5075 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u117 Z1905 117),Z5826,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z6941,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4128,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1302,(R Z5293 u112 112),Z1302,Z1302⟩,⟨(R u46 Z2141 46),Z6162,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2979 121),(R Z7201 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3385,(R Z7596 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z757 u111 111),(R (R Z4462 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1497,Z5530,Z1497,Z1497⟩,⟨(R u46 Z2356 46),Z6470,(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨(R Z254 u14 14),Z3593,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u4 Z980 4),(R Z4683 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1744,(R Z5669 u124 124),Z1744,Z1744⟩,⟨(R Z2660 u119 119),Z6666,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R Z466 u14 14),Z3800,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1151,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1151,Z1151⟩,⟨Z1963,Z5970,Z1963,Z1963⟩,⟨(R u120 Z2899 120),(R Z7015 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u78 Z631 78),Z4214,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1334,(R (R Z5347 u32 32) u96 96),Z1334,Z1334⟩,⟨(R Z2185 u110 110),Z6226,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3037 121),(R Z7290 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3441,(R Z7694 u111 111),(R u4 Z146 4)⟩,⟨(R u65 Z845 65),(R Z4504 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1543 78),(R (R Z5590 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2420,Z6512,Z2420,Z2420⟩⟩,⟨⟨(R u103 Z316 103),Z3645,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u68 Z1016 68),Z4960,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z1797 103),Z5756,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u120 Z2699 120),Z6781,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z518,Z3861,Z518,Z518⟩,⟨Z1182,(R Z5154 u124 124),Z1182,Z1182⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z6034,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,⟨(R u57 Z2926 57),Z7072,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4290,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1368,(R Z5387 u124 124),Z1368,Z1368⟩,⟨Z2223,(R Z6282 u111 111),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7401,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3258 u111 111) u119 119),(R (R Z7487 u64 64) u111 111),(R u1 Z9 1)⟩,⟨Z713,Z4374,Z713,Z713⟩,⟨Z1398,(R (R Z5441 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2266,Z6358,Z2266,Z2266⟩⟩,⟨⟨(R u68 Z166 68),Z3505,Z7782,(R u68 Z166 68)⟩,⟨Z913,(R Z4594 u112 112),Z913,Z913⟩,⟨Z1595,(R (R Z5623 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6562,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z3733,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1093,(R Z5022 u112 112),Z1093,Z1093⟩,⟨(R u68 Z1853 68),(R Z5800 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z6908,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3963 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1271 121),(R (R Z5235 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),Z6110,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2946,(R Z7164 u111 111),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R Z7551 u64 64),(R u65 Z27 65)⟩,⟨Z736,(R (R (R Z4442 u32 32) u96 96) u112 112),Z736,Z736⟩,⟨Z1450,Z5501,Z1450,Z1450⟩,⟨Z2321,Z6422,Z2321,Z2321⟩⟩,⟨⟨(R u65 Z208 65),Z3570,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z956,(R Z4650 u112 112),Z956,Z956⟩,⟨(R u65 Z1703 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6610,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z421 65),Z3776,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1122,(R Z5081 u112 112),Z1122,Z1122⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5837,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6956 u111 111),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,⟨Z1312,Z5322,Z1312,Z1312⟩,⟨Z2151,Z6178,Z2151,Z2151⟩,⟨Z2999,(R Z7237 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3412,Z7661,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z779 u14 14) u32 32),(R (R Z4467 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1505,Z5553,Z1505,Z1505⟩,⟨(R u46 Z2365 46),(R Z6489 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨(R u78 Z268 78),Z3601,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u4 Z987 4),(R Z4722 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1760,Z5682,Z1760,Z1760⟩,⟨(R Z2665 u119 119),Z6682,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u78 Z473 78),Z3823,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1158,(R (R Z5125 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1973,Z5986,Z1973,Z1973⟩,⟨(R u120 Z2904 120),(R Z7030 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4242 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1338,Z5353,Z1338,Z1338⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨(R u121 Z3041 121),(R Z7319 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3469,(R Z7704 u64 64),(R u4 Z150 4)⟩,⟨Z859,Z4556,Z859,Z859⟩,⟨(R Z1548 u96 96),(R (R (R Z5595 u32 32) u96 96) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u46 Z2455 46),(R Z6522 u111 111),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u103 Z323 103),Z3689,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u53 Z1032 53),(R (R Z4981 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1805,Z5762,Z1805,Z1805⟩,⟨(R u53 Z2721 53),(R Z6803 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5165 u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6050,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u121 Z2930 121),Z7089,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4314,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1374,(R Z5401 u112 112),Z1374,Z1374⟩,⟨Z2235,Z6302,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7431 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u120 Z3292 120),Z7504,(R u1 Z14 1)⟩,⟨Z717,Z4398,Z717,Z717⟩,⟨Z1418,Z5467,Z1418,Z1418⟩,⟨Z2272,Z6370,Z2272,Z2272⟩⟩,⟨⟨(R u68 Z170 68),Z3530,(R Z7794 u111 111),(R u68 Z170 68)⟩,⟨Z917,Z4602,Z917,Z917⟩,⟨Z1599,(R (R Z5627 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2560,Z6570,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z373 68),Z3741,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1104,Z5034,Z1104,Z1104⟩,⟨(R u68 Z1860 68),Z5806,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z6915,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4094 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z6126,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),Z7179,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z7568,(R u65 Z31 65)⟩,⟨Z743,(R (R Z4448 u32 32) u96 96),Z743,Z743⟩,⟨Z1472,(R (R Z5512 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6438 u111 111),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3581,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z966,(R (R Z4663 u112 112) u124 124),Z966,Z966⟩,⟨Z1726,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1726,Z1726⟩,⟨Z2613,Z6634,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),Z3786,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1126,(R Z5099 u124 124),Z1126,Z1126⟩,⟨Z1931,(R Z5854 u124 124),Z1931,Z1931⟩,⟨(R u117 Z2787 117),Z6972,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z620 u14 14),Z4166,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1317,Z5330,Z1317,Z1317⟩,⟨Z2166,Z6193,Z2166,Z2166⟩,⟨(R u57 Z3003 57),(R Z7256 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3418,(R Z7677 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z783 u32 32),Z4482,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5565,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2404,Z6493,Z2404,Z2404⟩⟩,⟨⟨Z281,Z3632,Z281,Z281⟩,⟨(R u68 Z1002 68),(R Z4914 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1764,(R Z5687 u112 112),Z1764,Z1764⟩,⟨Z2675,(R (R Z6706 u64 64) u111 111),Z2675,Z2675⟩⟩,⟨⟨Z482,Z3837,Z482,Z482⟩,⟨Z1167,(R Z5131 u112 112),Z1167,Z1167⟩,⟨(R u103 Z2004 103),Z5998,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 (R Z2908 u119 119) 120),Z7038,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨Z640,(R (R Z4263 u32 32) u96 96),Z640,Z640⟩,⟨Z1344,Z5373,Z1344,Z1344⟩,⟨Z2198,Z6253,Z2198,Z2198⟩,⟨(R Z3074 u64 64),Z7363,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3473,(R Z7738 u111 111),(R u4 Z154 4)⟩,⟨Z887,(R Z4563 u112 112),Z887,Z887⟩,⟨Z1566,(R (R Z5609 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2461,Z6533,Z2461,Z2461⟩⟩,⟨⟨(R u4 Z335 4),Z3696,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1058 117),(R (R Z4985 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),(R Z5768 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),(R Z6847 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z538,Z3876,Z538,Z538⟩,⟨(R u120 Z1215 120),Z5193,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6062,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u121 Z2934 121),(R Z7117 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4324,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1379,(R (R Z5418 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2239,Z6314,Z2239,Z2239⟩,⟨(R Z3205 u110 110),Z7448,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3323,Z7517,(R u1 Z18 1)⟩,⟨Z721,(R (R Z4424 u32 32) u96 96),Z721,Z721⟩,⟨Z1423,(R Z5481 u112 112),Z1423,Z1423⟩,⟨(R Z2292 u124 124),Z6382,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3545,(R Z7834 u111 111),(R u68 Z174 68)⟩,⟨Z941,(R Z4624 u112 112),Z941,Z941⟩,⟨(R Z1603 u96 96),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2585,Z6582,Z2585,Z2585⟩⟩,⟨⟨Z387,Z3750,Z387,Z387⟩,⟨Z1113,(R Z5041 u112 112),Z1113,Z1113⟩,⟨Z1871,(R (R Z5820 u112 112) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R Z6929 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4120,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1290,(R (R Z5245 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2131,Z6142,Z2131,Z2131⟩,⟨(R u57 Z2955 57),Z7193,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z7586,Z35⟩,⟨(R Z753 u111 111),(R (R (R Z4457 u32 32) u96 96) u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1484,(R (R Z5516 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u46 Z2350 46),Z6453,(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨(R Z249 u14 14),Z3586,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z970,(R Z4672 u112 112),Z970,Z970⟩,⟨Z1736,Z5664,Z1736,Z1736⟩,⟨Z2639,Z6654,Z2639,Z2639⟩⟩,⟨⟨Z440,Z3794,Z440,Z440⟩,⟨Z1134,(R (R Z5115 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u46 Z1941 46),Z5954,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u53 Z2819 53),(R Z6991 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z626 78),Z4196,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1328,(R (R Z5343 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2178,Z6210,Z2178,Z2178⟩,⟨(R u57 Z3013 57),Z7263,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3425,(R Z7687 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4488 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1533,Z5572,Z1533,Z1533⟩,⟨Z2411,Z6501,Z2411,Z2411⟩⟩,⟨⟨(R Z306 u39 39),Z3639,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R u68 Z1010 68),(R Z4945 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,Z5696,Z1789,Z1789⟩,⟨Z2690,Z6719,Z2690,Z2690⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨(R Z1178 u119 119),Z5149,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),(R Z6018 u111 111),(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,⟨(R u57 Z2918 57),Z7059,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4275,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1358,Z5377,Z1358,Z1358⟩,⟨Z2210,Z6266,Z2210,Z2210⟩,⟨(R Z3078 u64 64),(R Z7369 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3491,(R Z7753 u64 64),(R u4 Z158 4)⟩,⟨Z895,Z4568,Z895,Z895⟩,⟨Z1571,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1571,Z1571⟩,⟨(R u46 Z2469 46),Z6542,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u4 Z345 4),Z3719,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u117 Z1065 117),(R (R Z4990 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),Z5774,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z6875 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z544,Z3882,Z544,Z544⟩,⟨(R Z1229 u96 96),(R (R Z5209 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 Z2068 120),Z6078,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2938 121),(R Z7127 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z705,Z4346,Z705,Z705⟩,⟨Z1387,(R (R Z5431 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2243,Z6328,Z2243,Z2243⟩,⟨(R Z3209 u110 110),(R Z7458 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3235 u64 64),(R Z7480 u111 111),(R u1 Z6 1)⟩,⟨Z710,(R (R Z4370 u32 32) u96 96),Z710,Z710⟩,⟨Z1392,(R (R Z5437 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2259,(R Z6346 u64 64),Z2259,Z2259⟩⟩,⟨⟨(R u68 Z163 68),Z3500,(R (R Z7767 u64 64) u111 111),(R u68 Z163 68)⟩,⟨Z905,Z4584,Z905,Z905⟩,⟨Z1592,(R (R Z5619 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6557 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3729,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1087,(R Z5014 u112 112),Z1087,Z1087⟩,⟨(R u4 Z1838 4),(R Z5789 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),Z6901,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3907,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1265 121),Z5227,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),(R Z6100 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),(R Z7136 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3341,(R Z7530 u64 64),(R u65 Z24 65)⟩,⟨Z732,(R (R Z4439 u32 32) u96 96),Z732,Z732⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5493 u112 112),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u46 Z2299 46),Z6406,(R u46 Z2299 46),(R u46 Z2299 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3564,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z948,Z4644,Z948,Z948⟩,⟨(R u65 Z1692 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6602,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z398 1),Z3762,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1118,Z5076,Z1118,Z1118⟩,⟨(R u117 Z1907 117),Z5830,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6943 u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z590 68),Z4134,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1305,(R Z5297 u112 112),Z1305,Z1305⟩,⟨Z2145,(R Z6168 u64 64),Z2145,Z2145⟩,⟨(R u121 Z2980 121),(R Z7214 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3386,(R Z7642 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z758,(R (R Z4464 u32 32) u96 96),Z758,Z758⟩,⟨Z1498,(R Z5544 u112 112),Z1498,Z1498⟩,⟨(R u46 Z2359 46),Z6474,(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R u78 Z262 78),Z3594,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u4 Z982 4),(R Z4699 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1746,Z5670,Z1746,Z1746⟩,⟨(R Z2661 u119 119),Z6668,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u78 Z467 78),Z3801,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1155,(R (R Z5121 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨(R u120 Z2901 120),(R Z7021 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u78 Z632 78),Z4220,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1335,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1335,Z1335⟩,⟨Z2186,(R Z6230 u64 64),Z2186,Z2186⟩,⟨(R u121 Z3038 121),(R (R Z7291 u64 64) u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3443,(R Z7696 u64 64),(R u4 Z147 4)⟩,⟨(R u65 Z849 65),Z4506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1544,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1544,Z1544⟩,⟨(R Z2423 u39 39),Z6513,(R Z2423 u39 39),(R Z2423 u39 39)⟩⟩,⟨⟨(R u103 Z317 103),Z3647,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1018,(R (R Z4966 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1799,(R Z5758 u124 124),Z1799,Z1799⟩,⟨(R u120 Z2704 120),(R Z6790 u111 111),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z519,Z3862,Z519,Z519⟩,⟨(R Z1203 u32 32),Z5155,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨(R u57 Z2927 57),Z7077,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4291,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1370,(R Z5390 u112 112),Z1370,Z1370⟩,⟨Z2224,Z6286,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7410 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3259 u119 119),Z7490,(R u1 Z11 1)⟩,⟨Z714,Z4382,Z714,Z714⟩,⟨Z1409,(R (R Z5442 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2267,Z6361,Z2267,Z2267⟩⟩,⟨⟨(R u68 Z167 68),Z3506,(R Z7784 u111 111),(R u68 Z167 68)⟩,⟨Z914,(R Z4595 u112 112),Z914,Z914⟩,⟨Z1596,(R (R Z5624 u32 32) u96 96),Z1596,Z1596⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6565 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z3735,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1098,Z5028,Z1098,Z1098⟩,⟨(R u68 Z1854 68),(R Z5801 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z6910,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4070 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1274 121),(R (R Z5237 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z6114,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),(R Z7166 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,(R Z7556 u64 64),(R u65 Z28 65)⟩,⟨Z737,(R (R (R Z4443 u32 32) u96 96) u112 112),Z737,Z737⟩,⟨Z1469,Z5508,Z1469,Z1469⟩,⟨Z2339,Z6426,Z2339,Z2339⟩⟩,⟨⟨(R u65 Z212 65),Z3574,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z958,(R Z4652 u112 112),Z958,Z958⟩,⟨Z1706,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1706,Z1706⟩,⟨Z2609,(R Z6618 u111 111),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z422 65),Z3778,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1123,Z5082,Z1123,Z1123⟩,⟨(R u117 Z1914 117),(R Z5838 u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2784 117),(R Z6958 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z615,Z4150,Z615,Z615⟩,⟨Z1313,(R Z5324 u124 124),Z1313,Z1313⟩,⟨(R u46 Z2154 46),Z6182,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3000 57),Z7238,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨Z88,Z3413,(R Z7666 u64 64),Z88⟩,⟨(R Z780 u14 14),(R (R Z4468 u32 32) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1507,Z5558,Z1507,Z1507⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z6490 u64 64),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩⟩,⟨⟨(R u78 Z269 78),Z3602,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u4 Z989 4),(R Z4727 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1761,(R Z5684 u124 124),Z1761,Z1761⟩,⟨Z2666,(R Z6685 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z476,Z3830,Z476,Z476⟩,⟨Z1160,(R (R Z5126 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z1974 u110 110),Z5989,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2905 120),(R Z7034 u111 111),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z637,Z4250,Z637,Z637⟩,⟨Z1339,Z5355,Z1339,Z1339⟩,⟨Z2193,Z6242,Z2193,Z2193⟩,⟨Z3061,(R Z7342 u64 64),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3470,Z7707,(R u4 Z151 4)⟩,⟨Z864,Z4558,Z864,Z864⟩,⟨Z1553,(R (R Z5596 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u46 Z2456 46),Z6526,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u103 Z327 103),Z3690,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R u53 Z1038 53),(R (R Z4982 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z1808 103),Z5763,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2722 53),(R Z6805 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z531,Z3873,Z531,Z531⟩,⟨(R (R Z1208 u32 32) u56 56),Z5167,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R Z2054 u39 39) u56 56),Z6054,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u121 Z2931 121),Z7090,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4318 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1375,Z5403,Z1375,Z1375⟩,⟨(R Z2236 u111 111),Z6306,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3158,(R Z7433 u64 64),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7511 u64 64),(R u1 Z15 1)⟩,⟨Z718,(R Z4411 u124 124),Z718,Z718⟩,⟨(R Z1419 u32 32),Z5468,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6374,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3531,(R (R Z7795 u64 64) u111 111),(R u68 Z171 68)⟩,⟨Z935,(R Z4609 u124 124),Z935,Z935⟩,⟨(R Z1600 u96 96),(R (R (R Z5629 u32 32) u96 96) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2576,Z6578,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z377 68),Z3743,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1105,Z5035,Z1105,Z1105⟩,⟨(R u68 Z1862 68),(R Z5814 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z6916 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4096 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1280 121),(R (R Z5241 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z6129,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R Z7185 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R Z7577 u64 64),(R u65 Z32 65)⟩,⟨Z745,(R (R Z4449 u32 32) u96 96),Z745,Z745⟩,⟨Z1473,(R (R Z5513 u32 32) u96 96),Z1473,Z1473⟩,⟨(R Z2346 u110 110),Z6442,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u65 Z219 65),Z3582,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z967,(R Z4666 u112 112),Z967,Z967⟩,⟨Z1729,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1729,Z1729⟩,⟨Z2623,(R Z6642 u111 111),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z430 65),Z3787,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1127,(R (R Z5102 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u46 Z1935 46),Z5855,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2788 117),Z6976,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4179 u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1322,(R Z5333 u112 112),Z1322,Z1322⟩,⟨Z2171,Z6194,Z2171,Z2171⟩,⟨(R u57 Z3010 57),Z7259,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3420,(R Z7679 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z784 u14 14) u32 32),Z4484,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5566 u112 112),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2405,Z6494,Z2405,Z2405⟩⟩,⟨⟨Z302,Z3633,Z302,Z302⟩,⟨(R u68 Z1004 68),(R (R Z4924 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,(R Z5688 u112 112),Z1765,Z1765⟩,⟨Z2680,(R (R Z6708 u64 64) u111 111),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z485 78),Z3839,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1169,(R Z5135 u124 124),Z1169,Z1169⟩,⟨(R u103 Z2007 103),Z6002,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 (R Z2909 u119 119) 120),Z7044,(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨Z641,(R (R Z4264 u32 32) u96 96),Z641,Z641⟩,⟨Z1346,Z5374,Z1346,Z1346⟩,⟨Z2202,Z6254,Z2202,Z2202⟩,⟨(R Z3075 u64 64),Z7364,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3475,(R Z7740 u64 64),(R u4 Z155 4)⟩,⟨Z888,(R Z4564 u112 112),Z888,Z888⟩,⟨Z1567,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1567,Z1567⟩,⟨Z2463,Z6537,Z2463,Z2463⟩⟩,⟨⟨(R u4 Z339 4),Z3707,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u117 Z1059 117),(R (R Z4986 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),(R Z5769 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),(R Z6855 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z540,Z3877,Z540,Z540⟩,⟨(R u120 Z1218 120),(R (R Z5195 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u103 Z2060 103),Z6066,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2935 121),Z7120,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4330,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1381,Z5423,Z1381,Z1381⟩,⟨(R Z2240 u111 111),Z6318,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3206,(R Z7450 u111 111),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R Z7521 u64 64),(R u65 Z20 65)⟩,⟨Z722,(R (R Z4430 u32 32) u96 96),Z722,Z722⟩,⟨(R Z1441 u96 96),Z5483,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6390 u111 111),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩⟩,⟨⟨Z175,Z3547,(R Z7836 u64 64),Z175⟩,⟨Z942,Z4626,Z942,Z942⟩,⟨(R Z1604 u96 96),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2598,(R Z6589 u111 111),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z389 1),Z3753,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,Z5042,Z1114,Z1114⟩,⟨(R u53 Z1879 53),(R Z5821 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),(R Z6931 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4122,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1291,(R (R Z5246 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2136,Z6146,Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z7197,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3380,(R Z7587 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z754 u111 111),(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1487,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1487,Z1487⟩,⟨(R u46 Z2351 46),Z6454,(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨(R Z250 u14 14),Z3587,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u4 Z973 4),Z4674,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1737,(R Z5665 u112 112),Z1737,Z1737⟩,⟨Z2648,Z6656,Z2648,Z2648⟩⟩,⟨⟨(R Z461 u14 14),Z3795,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1135,(R (R Z5117 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u46 Z1942 46),Z5958,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2821 53),(R Z7000 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z627 78),Z4198,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1329,(R (R Z5344 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2182,Z6212,Z2182,Z2182⟩,⟨(R u57 Z3014 57),(R Z7264 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3427,Z7688,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u1 Z814 1),Z4494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1534 78),Z5575,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2413,Z6502,Z2413,Z2413⟩⟩,⟨⟨(R Z307 u39 39),Z3641,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨(R u68 Z1012 68),Z4951,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1790 u39 39),Z5707,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u120 Z2693 120),Z6734,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z514,Z3858,Z514,Z514⟩,⟨(R Z1179 u119 119),(R Z5150 u112 112),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R (R u103 Z2026 103) u119 119),Z6022,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u57 Z2920 57),(R Z7065 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4276,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1363,(R Z5379 u124 124),Z1363,Z1363⟩,⟨Z2212,Z6270,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7389 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3493,Z7754,(R u68 Z159 68)⟩,⟨Z897,Z4570,Z897,Z897⟩,⟨Z1572,(R (R Z5615 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2472,Z6545,Z2472,Z2472⟩⟩,⟨⟨(R u4 Z346 4),Z3722,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u117 Z1067 117),Z4994,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),Z5777,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),Z6884,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z545,Z3883,Z545,Z545⟩,⟨Z1235,Z5214,Z1235,Z1235⟩,⟨(R u120 Z2072 120),Z6082,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2939 121),Z7129,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z706,Z4350,Z706,Z706⟩,⟨Z1388,(R (R Z5433 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2245,Z6330,Z2245,Z2245⟩,⟨Z3211,(R Z7460 u64 64),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3237,(R Z7482 u64 64),(R u1 Z7 1)⟩,⟨Z711,(R (R Z4371 u32 32) u96 96),Z711,Z711⟩,⟨Z1393,(R (R Z5438 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2261,Z6350,Z2261,Z2261⟩⟩,⟨⟨(R u68 Z164 68),Z3501,(R Z7768 u64 64),(R u68 Z164 68)⟩,⟨Z908,Z4586,Z908,Z908⟩,⟨Z1593,(R (R Z5620 u32 32) u96 96),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6558 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3730,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1088,Z5019,Z1088,Z1088⟩,⟨(R u68 Z1848 68),Z5794,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),Z6902,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3935,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1268 121),(R Z5228 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z6102,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),(R Z7142 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7536 u111 111),(R u65 Z25 65)⟩,⟨Z733,(R (R Z4440 u32 32) u96 96),Z733,Z733⟩,⟨(R (R Z1446 u96 96) u124 124),Z5494,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u46 Z2302 46),Z6409,(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3566,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z952,Z4646,Z952,Z952⟩,⟨(R u65 Z1694 65),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2606,Z6606,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z415 65),Z3763,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1119,Z5078,Z1119,Z1119⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5835 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6944,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4138 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1310,(R (R Z5314 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u46 Z2147 46),Z6170,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2981 121),Z7217,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3388,(R Z7651 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z765,(R (R Z4465 u32 32) u96 96),Z765,Z765⟩,⟨Z1499,Z5551,Z1499,Z1499⟩,⟨(R u46 Z2360 46),(R Z6482 u111 111),(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨(R u78 Z263 78),Z3595,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u4 Z984 4),Z4704,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1749,(R Z5680 u112 112),Z1749,Z1749⟩,⟨(R Z2662 u119 119),(R Z6677 u111 111),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z470,Z3803,Z470,Z470⟩,⟨Z1156,(R (R Z5122 u32 32) u96 96),Z1156,Z1156⟩,⟨(R Z1971 u110 110),Z5978,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2902 120),(R Z7026 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u78 Z633 78),Z4230,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1336,(R (R Z5350 u32 32) u96 96),Z1336,Z1336⟩,⟨(R Z2187 u110 110),(R Z6232 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3039 121),Z7298,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3445,Z7700,(R u4 Z148 4)⟩,⟨(R u65 Z851 65),Z4508,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1545 78),(R (R Z5592 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2425 u39 39),Z6514,(R Z2425 u39 39),(R Z2425 u39 39)⟩⟩,⟨⟨Z321,Z3649,Z321,Z321⟩,⟨Z1023,(R Z4972 u112 112),Z1023,Z1023⟩,⟨(R u103 Z1802 103),Z5759,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u120 Z2705 120),Z6794,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z525,Z3864,Z525,Z525⟩,⟨(R Z1205 u56 56),Z5159,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2051 u39 39) u56 56),Z6042,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u57 Z2928 57),(R Z7079 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4303 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1372,Z5392,Z1372,Z1372⟩,⟨Z2225,Z6294,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7428,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3261 u111 111) u119 119),(R Z7500 u64 64),(R u1 Z12 1)⟩,⟨Z715,Z4390,Z715,Z715⟩,⟨Z1410,Z5449,Z1410,Z1410⟩,⟨Z2268,Z6362,Z2268,Z2268⟩⟩,⟨⟨(R u68 Z168 68),Z3527,(R Z7788 u111 111),(R u68 Z168 68)⟩,⟨Z915,Z4598,Z915,Z915⟩,⟨Z1597,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6566 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z3737,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1101,(R Z5029 u112 112),Z1101,Z1101⟩,⟨(R u68 Z1857 68),Z5802,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z6912,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4072 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1276 121),(R (R Z5238 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z6118,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),(R (R Z7171 u64 64) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R Z7558 u111 111),(R u65 Z29 65)⟩,⟨Z739,(R (R (R Z4444 u32 32) u96 96) u112 112),Z739,Z739⟩,⟨Z1470,(R (R Z5509 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R Z2342 u110 110) u111 111),Z6428,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3575,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z961,(R Z4654 u112 112),Z961,Z961⟩,⟨Z1712,(R (R Z5645 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2610,Z6622,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z424 65),Z3780,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1124,Z5083,Z1124,Z1124⟩,⟨(R u117 Z1917 117),(R Z5841 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2785 117),Z6961,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,⟨Z1315,Z5325,Z1315,Z1315⟩,⟨Z2160,Z6186,Z2160,Z2160⟩,⟨(R u57 Z3001 57),Z7239,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3415,(R Z7672 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z781 u14 14) u32 32),Z4476,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1509,(R Z5559 u112 112),Z1509,Z1509⟩,⟨(R u46 (R Z2374 u14 14) 46),(R Z6491 u64 64),(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩⟩,⟨⟨(R u78 Z274 78),Z3613,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u4 Z990 4),Z4730,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1762,Z5685,Z1762,Z1762⟩,⟨Z2668,(R Z6686 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z478 78),Z3833,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1161,Z5128,Z1161,Z1161⟩,⟨(R Z1975 u110 110),Z5990,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 (R Z2906 u119 119) 120),(R (R Z7035 u64 64) u111 111),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨Z638,Z4258,Z638,Z638⟩,⟨Z1340,(R Z5356 u112 112),Z1340,Z1340⟩,⟨Z2194,Z6246,Z2194,Z2194⟩,⟨Z3072,(R Z7352 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3471,(R Z7711 u64 64),(R u4 Z152 4)⟩,⟨Z882,Z4560,Z882,Z882⟩,⟨Z1564,(R (R Z5597 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u46 Z2458 46),(R Z6529 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨Z328,Z3691,Z328,Z328⟩,⟨(R u117 Z1053 117),(R (R Z4983 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,(R Z5765 u124 124),Z1815,Z1815⟩,⟨(R u53 Z2723 53),(R Z6826 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z532,Z3874,Z532,Z532⟩,⟨Z1211,Z5170,Z1211,Z1211⟩,⟨(R (R Z2055 u39 39) u56 56),Z6058,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u121 Z2932 121),(R Z7094 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4320 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1376,(R Z5409 u124 124),Z1376,Z1376⟩,⟨(R Z2237 u111 111),Z6309,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3180 u64 64),Z7434,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,Z7512,(R u1 Z16 1)⟩,⟨Z719,Z4418,Z719,Z719⟩,⟨(R Z1420 u32 32),Z5476,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2290 u112 112),Z6378,(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3534,(R Z7807 u64 64),(R u68 Z172 68)⟩,⟨Z938,Z4618,Z938,Z938⟩,⟨(R Z1601 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2581,Z6580,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z378 68),Z3745,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1108,(R Z5036 u112 112),Z1108,Z1108⟩,⟨(R u68 Z1863 68),(R Z5817 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u117 Z2752 117) u119 119),Z6917,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u68 Z577 68),Z4098,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1282,(R (R Z5242 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u121 Z2126 121),Z6130,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2952 57),(R Z7187 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,Z7578,(R u65 Z33 65)⟩,⟨Z748,(R (R Z4450 u32 32) u96 96),Z748,Z748⟩,⟨Z1475,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1475,Z1475⟩,⟨(R Z2347 u111 111),(R Z6446 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨Z225,Z3583,Z225,Z225⟩,⟨Z968,(R Z4668 u112 112),Z968,Z968⟩,⟨Z1734,(R (R Z5652 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2634,Z6646,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z431 65),Z3789,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1128,Z5105,Z1128,Z1128⟩,⟨Z1937,Z5914,Z1937,Z1937⟩,⟨(R u117 Z2789 117),(R Z6979 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z622 u14 14),Z4190,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1325,(R (R Z5340 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2176,Z6202,Z2176,Z2176⟩,⟨(R u57 Z3011 57),Z7260,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3422,(R Z7681 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u78 Z785 78),(R Z4486 u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1531,(R Z5570 u112 112),Z1531,Z1531⟩,⟨Z2407,Z6497,Z2407,Z2407⟩⟩,⟨⟨(R Z303 u39 39),Z3635,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R u68 Z1006 68),Z4938,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1787 u39 39),(R Z5691 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2681,(R Z6710 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z490,Z3840,Z490,Z490⟩,⟨Z1172,Z5136,Z1172,Z1172⟩,⟨(R u103 Z2010 103),Z6006,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 (R Z2910 u119 119) 120),Z7048,(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨Z644,Z4266,Z644,Z644⟩,⟨Z1347,(R Z5375 u112 112),Z1347,Z1347⟩,⟨Z2207,Z6258,Z2207,Z2207⟩,⟨Z3076,Z7365,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3488,Z7743,(R u4 Z156 4)⟩,⟨Z891,Z4566,Z891,Z891⟩,⟨Z1568,(R (R Z5611 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u46 Z2465 46),Z6538,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u4 Z340 4),Z3710,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R Z5772 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2727 53),(R Z6862 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z541,Z3880,Z541,Z541⟩,⟨(R u120 Z1221 120),Z5202,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6070,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u121 Z2936 121),Z7122,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4338,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1384,(R Z5424 u112 112),Z1384,Z1384⟩,⟨(R Z2241 u111 111),Z6322,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3207 u110 110),(R Z7452 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z7525,(R u65 Z21 65)⟩,⟨Z723,(R (R Z4432 u32 32) u96 96),Z723,Z723⟩,⟨(R (R Z1442 u96 96) u124 124),Z5486,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6394,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3548,(R (R Z7841 u64 64) u111 111),(R u1 Z176 1)⟩,⟨Z943,Z4628,Z943,Z943⟩,⟨Z1659,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1659,Z1659⟩,⟨Z2600,(R Z6590 u111 111),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z392 1),Z3754,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1115,Z5056,Z1115,Z1115⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5822 u112 112),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2761 53),Z6934,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4126,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1299,Z5277,Z1299,Z1299⟩,⟨(R u46 Z2137 46),Z6150,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2977 121),(R Z7199 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3382,Z7588,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z755 u111 111),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1495,(R (R Z5519 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u46 Z2353 46),Z6462,(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨Z251,Z3589,Z251,Z251⟩,⟨(R u4 Z976 4),Z4676,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1738,Z5666,Z1738,Z1738⟩,⟨Z2649,(R Z6662 u111 111),Z2649,Z2649⟩⟩,⟨⟨(R Z462 u14 14),Z3797,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1137,(R (R Z5118 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1954,Z5962,Z1954,Z1954⟩,⟨(R u120 Z2896 120),(R Z7006 u111 111),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4202 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1330,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1330,Z1330⟩,⟨(R Z2183 u110 110),Z6214,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3015 57),(R Z7284 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3428,Z7691,(R u4 Z144 4)⟩,⟨(R u65 Z840 65),Z4496,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1535,(R (R Z5588 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2414,Z6506,Z2414,Z2414⟩⟩,⟨⟨Z309,Z3642,Z309,Z309⟩,⟨(R u68 Z1013 68),(R (R Z4953 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1791 u39 39),Z5753,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2696,Z6767,Z2696,Z2696⟩⟩,⟨⟨Z515,Z3859,Z515,Z515⟩,⟨(R Z1180 u119 119),Z5151,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R Z6026 u64 64),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,⟨(R u57 Z2921 57),Z7068,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4282,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1364,Z5380,Z1364,Z1364⟩,⟨Z2217,Z6272,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7396 u64 64) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3495,(R Z7758 u64 64),(R u68 Z160 68)⟩,⟨Z899,(R Z4578 u124 124),Z899,Z899⟩,⟨Z1573,(R (R Z5616 u32 32) u96 96),Z1573,Z1573⟩,⟨(R Z2479 u64 64),Z6546,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z3725,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u117 Z1069 117),(R Z4995 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),Z5781,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z6886,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z546,Z3884,Z546,Z546⟩,⟨(R u57 Z1239 57),(R Z5215 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R Z6090 u111 111),Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z7131,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z707,Z4352,Z707,Z707⟩,⟨Z1389,(R (R Z5434 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2248,(R Z6338 u111 111),Z2248,Z2248⟩,⟨(R Z3232 u64 64),Z7474,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43662 ok43662)
