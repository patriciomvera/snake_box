import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1040507) (lf 8560081961807954444302) (lf 90117)) (node (lf 86441664369572614550765582) (lf 1035922479140667397) (lf 8191291218610912624696) (lf 86441664369572614550765582)) (node (lf 12685058221) (lf 139646432968750) (lf 12685058221) (lf 12685058221)) (node (lf 119311441748167) (lf 1022425976460066828) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1646745) (lf 3227925) (lf 8560289130689348747284) (lf 1646745)) (node (lf 1368103) (lf 139646432968711) (lf 1368103) (lf 1368103)) (node (lf 55530505150531) (lf 1144016568389681206) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825364451407) (lf 1022421579353014298) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11879456909) (lf 3359035) (lf 8191291202118238208026) (lf 11879456909)) (node (lf 130304812884133) (lf 9297969747952281223198) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107521035) (lf 1035940071326974016) (lf 6107521035) (lf 6107521035)) (node (lf 1892455) (lf 1022425979412856888) (lf 1892455) (lf 1892455))) (node (node (lf 14563877015) (lf 3359079) (lf 855774095328395300) (lf 14563877015)) (node (lf 101716973625493) (lf 1135001672419295276) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843434573) (lf 8486457150283939741774) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676941) (lf 7674566187574735667212) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1335431) (lf 139105000063164) (lf 8560289127390813863950) (lf 1335431)) (node (lf 122606218076303) (lf 9060614190) (lf 936856480807256132) (lf 122606218076303)) (node (lf 34638576148527) (lf 138546787516462) (lf 34638576148527) (lf 34638576148527)) (node (lf 12691760790363645214744) (lf 1022424877082640398) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13624369291) (lf 3473695) (lf 6494001593950499291158) (lf 13624369291)) (node (lf 3825541159) (lf 1144027564110495822) (lf 3825541159) (lf 3825541159)) (node (lf 8412670170696942895236) (lf 113257214492726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1004422578034032798) (lf 1022424878290599968) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 14161191059) (lf 3227973) (lf 6789194540624220913696) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 927828389891932190) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132458639373) (lf 116555749425216) (lf 51132458639373) (lf 51132458639373)) (node (lf 1908841) (lf 124807186972732) (lf 1908841) (lf 1908841))) (node (node (lf 14698143899) (lf 3539307) (lf 7010591501604692099110) (lf 14698143899)) (node (lf 1515577) (lf 7822338316140471222316) (lf 1515577) (lf 1515577)) (node (lf 6107603027) (lf 963886876006727764) (lf 6107603027) (lf 6107603027)) (node (lf 7449731119) (lf 8560145011103226118156) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1613957) (lf 1024065) (lf 8191075026037589147668) (lf 1613957)) (node (lf 4362346513) (lf 1144013270325116980) (lf 4362346513) (lf 4362346513)) (node (lf 139650796044446) (lf 1026919677798383668) (lf 139650796044446) (lf 139650796044446)) (node (lf 104576584816600607743361050) (lf 1022424877485293588) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1171471) (lf 3211559) (lf 8191201127926667378710) (lf 1171471)) (node (lf 15637815465) (lf 1035953265466703877) (lf 15637815465) (lf 15637815465)) (node (lf 127008023109831) (lf 963872580610555962) (lf 127008023109831) (lf 127008023109831)) (node (lf 6241853473) (lf 1022435873675477028) (lf 6241853473) (lf 6241853473))) (node (node (lf 12147925139) (lf 3440975) (lf 846764697050382368) (lf 12147925139)) (node (lf 97318323159184) (lf 9298086841542593069086) (lf 97318323159184) (lf 97318323159184)) (node (lf 8707800064226900869260) (lf 1144039658134208576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 1022435875957178438) (lf 909355) (lf 909355))) (node (node (lf 12684845197) (lf 3219847) (lf 7010609521500759752752) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 963864885774172204) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133264076869) (lf 8486529212276024311894) (lf 51133264076869) (lf 51133264076869)) (node (lf 974931) (lf 7674512145478718750734) (lf 974931) (lf 974931)))) (node (node (node (lf 335897) (lf 3293449) (lf 8560081965106489327636) (lf 335897)) (node (lf 55528894308389) (lf 116553870213125) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737953509409) (lf 9298113875234985246772) (lf 35737953509409) (lf 35737953509409)) (node (lf 8389369941) (lf 1022420479572934678) (lf 8389369941) (lf 8389369941))) (node (node (lf 1187857) (lf 3244337) (lf 8560289131788860375062) (lf 1187857)) (node (lf 33538393350181) (lf 1144052852273938439) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047159881) (lf 963872582355566650) (lf 7047159881) (lf 7047159881)) (node (lf 1859779) (lf 1022418282294476848) (lf 1859779) (lf 1859779))) (node (node (lf 963857191877664902) (lf 3211609) (lf 8191327234213792120864) (lf 963857191877664902)) (node (lf 29140480991253) (lf 918828887084220460) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609573945547) (lf 9298113888429124780108) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056395) (lf 1044959923018727518) (lf 2056395) (lf 2056395))) (node (node (lf 18144022421519) (lf 86870478667806) (lf 7969930285327948841008) (lf 18144022421519)) (node (lf 35738222026797) (lf 4295409710) (lf 35738222026797) (lf 35738222026797)) (node (lf 1761367) (lf 9372081023002843512934) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 720654011879129102) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 155659) (lf 2089211) (lf 7674692289463813898254) (lf 155659)) (node (lf 105014166282395) (lf 1144008872278605868) (lf 855787289467928636) (lf 105014166282395)) (node (lf 1135011022429913260) (lf 1026933971449659438) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 119311441649815) (lf 1022439170599796748) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1006739467) (lf 3162391) (lf 693636812161368086) (lf 1006739467)) (node (lf 88858040197222780681601030) (lf 112159112429644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 117653516058678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364353055) (lf 1022435873004388378) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 14027202705) (lf 3506491) (lf 6493992592248802672672) (lf 14027202705)) (node (lf 8707709976289488486564) (lf 963857187447685150) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 954876376337989696) (lf 13758980235) (lf 13758980235)) (node (lf 65427989127239) (lf 1022439173552586808) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 12416458905) (lf 3506535) (lf 936838888621211684) (lf 12416458905)) (node (lf 828761849185206420) (lf 9297996777246626889772) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 7583965257) (lf 963883577471844430) (lf 7583965257) (lf 7583965257)) (node (lf 15906480301) (lf 6936768482219049484300) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1597579) (lf 115457101795695841518534718) (lf 7010438369321756573716) (lf 1597579)) (node (lf 122608365592727) (lf 98960341893125) (lf 936857580318883910) (lf 122608365592727)) (node (lf 69823216705583) (lf 98963563135028) (lf 69823216705583) (lf 69823216705583)) (node (lf 14564368585) (lf 1022435872199081998) (lf 14564368585) (lf 14564368585))) (node (node (lf 9887797105876965343236) (lf 3211553) (lf 6936768487716607623190) (lf 9887797105876965343236)) (node (lf 7046766629) (lf 1135023663390621780) (lf 7046766629) (lf 7046766629)) (node (lf 47834058006599) (lf 1144030862041055286) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376104025) (lf 124805307924512) (lf 6376104025) (lf 6376104025))) (node (node (lf 12013756563) (lf 3162439) (lf 7674638256163890004000) (lf 12013756563)) (node (lf 35737416622125) (lf 86868935311390) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 1035945568885194816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454227529) (lf 1022424880303865918) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14698111115) (lf 3441009) (lf 8560136018197622521894) (lf 14698111115)) (node (lf 94298575369917379513745432) (lf 918828889500385324) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14430150867) (lf 981901274516242516) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 936825694481678348) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 319495) (lf 3227907) (lf 7674584206371291693076) (lf 319495)) (node (lf 88521290481808) (lf 138547525812278) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738356228145) (lf 1144013269854847028) (lf 35738356228145) (lf 35738356228145)) (node (lf 1126021967331868874) (lf 124804502618132) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 81604190059559036492267526) (lf 3375405) (lf 7969876227838769135638) (lf 81604190059559036492267526)) (node (lf 3959791659) (lf 1144039658604183652) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489772093574) (lf 102262098100282) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 729169) (lf 1022413883576811558) (lf 729169) (lf 729169))) (node (node (lf 14295670933) (lf 3244369) (lf 8560145022098342395936) (lf 14295670933)) (node (lf 1466419) (lf 981871587702292510) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 138546787516480) (lf 1695823) (lf 1695823)) (node (lf 109412288176133264657432618) (lf 1022435876628267088) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12684796045) (lf 3441021) (lf 846773493143404592) (lf 12684796045)) (node (lf 105016045559963) (lf 9298140892434703007788) (lf 105016045559963) (lf 105016045559963)) (node (lf 102762974726248130400632900) (lf 8486529214475047567450) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 7305586271203111387150) (lf 679987) (lf 679987)))) (node (node (node (lf 1187975) (lf 3244301) (lf 846758099980615700) (lf 1187975)) (node (lf 88255274414891845003001860) (lf 125351036977157) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96716463925156082222497824) (lf 981883682330198068) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6376087639) (lf 936831194120192022) (lf 6376087639) (lf 6376087639))) (node (node (lf 5435957263) (lf 3424565) (lf 720660608948895770) (lf 5435957263)) (node (lf 90673421238059478307651620) (lf 774706004842872862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 8486529196882861523002) (lf 15638012103) (lf 15638012103)) (node (lf 57731139018789) (lf 1022425978875985968) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214797335) (lf 3440987) (lf 6789194542823244169252) (lf 2214797335)) (node (lf 33538661720085) (lf 6862999537914772619308) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609573945487) (lf 9371909871923351961676) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941613) (lf 8559928838321111941132) (lf 1941613) (lf 1941613))) (node (node (lf 52229017165839) (lf 981871589245796382) (lf 999895880608481328) (lf 52229017165839)) (node (lf 68723570860077) (lf 138546787041326) (lf 68723570860077) (lf 68723570860077)) (node (lf 65427317923927) (lf 1022398488668962828) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800663) (lf 8560027918612425900046) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 548899) (lf 8389566525) (lf 891790797719519246) (lf 548899)) (node (lf 122606352326807) (lf 9060139054) (lf 8560226102284798001212) (lf 122606352326807)) (node (lf 35738356244511) (lf 116555749425198) (lf 35738356244511) (lf 35738356244511)) (node (lf 122609976533143) (lf 1022401787338113038) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 5033385995) (lf 3293463) (lf 7305631311597431685142) (lf 5033385995)) (node (lf 92370185240710) (lf 1144026464464650316) (lf 92370185240710) (lf 92370185240710)) (node (lf 97926681115943860034904068) (lf 7516717110) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202699612367) (lf 1022407286104293408) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1812111379) (lf 3309885) (lf 8191093047033168429088) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 1134993975837900830) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 1035941170838618176) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 1022424880169648188) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 50031738740763) (lf 3228009) (lf 8191327236412815376420) (lf 50031738740763)) (node (lf 34638441930775) (lf 954857684640202796) (lf 34638441930775) (lf 34638441930775)) (node (lf 114912858316945) (lf 9371927887421373104206) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523751535) (lf 792710506405560332) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 7158066364012550996100) (lf 140204511576254) (lf 6051252713483388846100) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 954862086109429812) (lf 999913472794525776) (lf 8191210140627843104918)) (node (lf 69823216672799) (lf 7822257255745224917044) (lf 69823216672799) (lf 69823216672799)) (node (lf 52233044189267) (lf 1022399588717477908) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 9731940491) (lf 3424547) (lf 7969786155846221561878) (lf 9731940491)) (node (lf 11342766245) (lf 1144031962022789206) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 1035953265466703926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6376071249) (lf 1022413883442593828) (lf 6376071249) (lf 6376071249))) (node (node (lf 46732801122323) (lf 3293511) (lf 6936804522011184791584) (lf 46732801122323)) (node (lf 62126769446957) (lf 8043699237328807100446) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 1026940568519524416) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960214593576) (lf 1044959920871243838) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 120409073868947) (lf 3391859) (lf 936839988132839462) (lf 120409073868947)) (node (lf 12416622761) (lf 8486430109994477797420) (lf 12416622761) (lf 12416622761)) (node (lf 14698602707) (lf 9371972926716181774420) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 999876089399181324) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1368199) (lf 3416479) (lf 8560036929110215540756) (lf 1368199)) (node (lf 11476967587) (lf 102263641997370) (lf 11476967587) (lf 11476967587)) (node (lf 4362592305) (lf 9298077846437966217268) (lf 4362592305) (lf 4362592305)) (node (lf 9224371956382669815962) (lf 1022401787874983958) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 81605370723245044522893318) (lf 3522861) (lf 891795195766030358) (lf 81605370723245044522893318)) (node (lf 11611234467) (lf 1135033558995271782) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 918836586081779770) (lf 5436416071) (lf 5436416071)) (node (lf 12986931216839938277408) (lf 1022421580158320678) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 47832447049751) (lf 3473749) (lf 7674737335355692335136) (lf 47832447049751)) (node (lf 3959873587) (lf 1026907583976079390) (lf 3959873587) (lf 3959873587)) (node (lf 43435743043599) (lf 8043708269816829296716) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941707) (lf 1022439175163199568) (lf 1941707) (lf 1941707))) (node (node (lf 103364831690892) (lf 3383707) (lf 7674701315354766327856) (lf 103364831690892)) (node (lf 105015911211163) (lf 1135001672419770412) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311307530389) (lf 1135026961187209306) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 6493947546356924235790) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1187973) (lf 3162383) (lf 8560172037099036901396) (lf 1187973)) (node (lf 125906229436579) (lf 8926396480) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 9371972909123995729972) (lf 13356277955) (lf 13356277955)) (node (lf 6376054863) (lf 1022439171270885398) (lf 6376054863) (lf 6376054863))) (node (node (lf 3288604689) (lf 3424567) (lf 792718202986954778) (lf 3288604689)) (node (lf 103915460059301) (lf 86868935163934) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564335817) (lf 1135009369001164858) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076771388835266596) (lf 1022435874480783408) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3825410069) (lf 3318163) (lf 792723700545093668) (lf 3825410069)) (node (lf 103916265447603) (lf 7822230229749414133804) (lf 103916265447603) (lf 103916265447603)) (node (lf 8781650092566125297862) (lf 1026932872743518284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194605) (lf 8559955859918876213260) (lf 7584194605) (lf 7584194605))) (node (node (lf 52228882915351) (lf 1144001175831429150) (lf 7674692312553558081592) (lf 52228882915351)) (node (lf 68723570810925) (lf 1144016568389681198) (lf 68723570810925) (lf 68723570810925)) (node (lf 65427317907527) (lf 1022407284762116108) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986667575) (lf 747675609643401230) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1335429) (lf 16980590828) (lf 8191291195521168441358) (lf 1335429)) (node (lf 87421577519247) (lf 113258757996590) (lf 8191291221909447508030) (lf 87421577519247)) (node (lf 69823350956087) (lf 1135026961187029038) (lf 69823350956087) (lf 69823350956087)) (node (lf 999917878962077846) (lf 1022413881966198798) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 13624254603) (lf 3277083) (lf 8560009908611962896406) (lf 13624254603)) (node (lf 126455045701766) (lf 1035941173053407310) (lf 126455045701766) (lf 126455045701766)) (node (lf 117111747322053) (lf 1035940071326974006) (lf 117111747322053) (lf 117111747322053)) (node (lf 122609976598687) (lf 1022418281220735008) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 5570256915) (lf 3547567) (lf 7010510433512864399392) (lf 5570256915)) (node (lf 34637770711055) (lf 837756399626174494) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 963886874261880896) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071984270166999238) (lf 1022431477239513148) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10404368998033136959498) (lf 3391851) (lf 7010555472807673069606) (lf 10404368998033136959498)) (node (lf 65425170161703) (lf 94565516705836) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912791167120) (lf 1135020364117442638) (lf 114912791167120) (lf 114912791167120)) (node (lf 7449927759) (lf 828739303424589836) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 565253) (lf 1040497) (lf 7010483405318030360596) (lf 565253)) (node (lf 1318945) (lf 98964972896308) (lf 1044957166320730204) (lf 1318945)) (node (lf 17047216314) (lf 927840484519837748) (lf 17047216314) (lf 17047216314)) (node (lf 50033349713947) (lf 1022413882368851988) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 11611021453) (lf 3227941) (lf 7674674279463350894614) (lf 11611021453)) (node (lf 11879653541) (lf 119855828041818) (lf 11879653541) (lf 11879653541)) (node (lf 127008023060679) (lf 139646433361974) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376005665) (lf 1022421580024102948) (lf 6376005665) (lf 6376005665))) (node (node (lf 83418980840614172431630340) (lf 3457357) (lf 828750298540867616) (lf 83418980840614172431630340)) (node (lf 91882494649641645491159056) (lf 9371864810638310735902) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 130306155323533) (lf 1144034160575987776) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 124807723843652) (lf 15638241449) (lf 15638241449))) (node (node (lf 10805797005) (lf 3539315) (lf 7010591507102250238000) (lf 10805797005)) (node (lf 34638710399003) (lf 8043735273822407524396) (lf 34638710399003) (lf 34638710399003)) (node (lf 14698569875) (lf 1135023662652325972) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 5682263785514463297550) (lf 958563) (lf 958563)))) (node (node (node (lf 204805) (lf 3178761) (lf 7305703368091958116372) (lf 204805)) (node (lf 12013887651) (lf 112159112134720) (lf 12013887651) (lf 12013887651)) (node (lf 4362575929) (lf 9298086853637220974644) (lf 4362575929) (lf 4362575929)) (node (lf 51133398294605) (lf 792716004433461270) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 7600770206283894702214) (lf 3457327) (lf 8560226081394077073430) (lf 7600770206283894702214)) (node (lf 12550758539) (lf 138546787516423) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 927843785336537146) (lf 5973286981) (lf 5973286981)) (node (lf 811075) (lf 1022435873809694758) (lf 811075) (lf 811075))) (node (node (lf 84023517546408279848181766) (lf 3424599) (lf 936836689597956128) (lf 84023517546408279848181766)) (node (lf 12550824099) (lf 810742494416715820) (lf 12550824099) (lf 12550824099)) (node (lf 100949364644900102929465358) (lf 9371873843126332932172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 1022439175700070488) (lf 1958091) (lf 1958091))) (node (node (lf 18144022454295) (lf 3506559) (lf 882802290162434096) (lf 18144022454295)) (node (lf 9224218816401005428890) (lf 98960341893166) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 118761551708308) (lf 1135032458745348196) (lf 118761551708308) (lf 118761551708308)) (node (lf 137454121795762) (lf 6125039686479826386958) (lf 137454121795762) (lf 137454121795762)))) (node (node (node (lf 1253521) (lf 3293455) (lf 8560226080294565445652) (lf 1253521)) (node (lf 8412490009117514285188) (lf 138547391594560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 1144013269855240244) (lf 14161600707) (lf 14161600707)) (node (lf 6375989279) (lf 1022408385213284378) (lf 6375989279) (lf 6375989279))) (node (node (lf 10805715087) (lf 3211577) (lf 7674701303260138422298) (lf 10805715087)) (node (lf 97318390243469) (lf 810734798640676894) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996995) (lf 954875276826345536) (lf 5167996995) (lf 5167996995)) (node (lf 1062977070778040516) (lf 1044959919931719728) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 5973155865) (lf 3424613) (lf 7674692301558441803812) (lf 5973155865)) (node (lf 103915996995733) (lf 837764092583657516) (lf 103915996995733) (lf 103915996995733)) (node (lf 8781650092566125265038) (lf 9371981929517390020684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501005) (lf 8559964867118130970636) (lf 8389501005) (lf 8389501005))) (node (node (lf 52228882882575) (lf 810742499986800684) (lf 855785090444673080) (lf 52228882882575)) (node (lf 139100906021045) (lf 119852807749678) (lf 139100906021045) (lf 139100906021045)) (node (lf 103367511432038939215151126) (lf 846753702403866636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1769656) (lf 7010555459613533536270) (lf 1769656) (lf 1769656)))))) (node (node (node (node (node (lf 90119) (lf 1007707) (lf 7674674275065304383502) (lf 90119)) (node (lf 86441664369572064459407374) (lf 94566926385196) (lf 8191327247407931654200) (lf 86441664369572064459407374)) (node (lf 139100905971885) (lf 927853678659469358) (lf 139100905971885) (lf 139100905971885)) (node (lf 119311441748119) (lf 1022431474018287628) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 1646761) (lf 3277077) (lf 6493947550754970746902) (lf 1646761)) (node (lf 56627600613411) (lf 139647037456448) (lf 56627600613411) (lf 56627600613411)) (node (lf 55531042021443) (lf 112155286831158) (lf 55531042021443) (lf 55531042021443)) (node (lf 52232909873183) (lf 1022424877887946778) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 14026940557) (lf 3391803) (lf 8560226083593100328986) (lf 14026940557)) (node (lf 130303739076749) (lf 837756396002263070) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214411) (lf 112157702848576) (lf 13893214411) (lf 13893214411)) (node (lf 65428391796839) (lf 1022431476971077688) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 10805780629) (lf 3408231) (lf 7674728330355460833316) (lf 10805780629)) (node (lf 103915996881045) (lf 1144008871808253996) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465225) (lf 954876378217087054) (lf 5436465225) (lf 5436465225)) (node (lf 15906676909) (lf 8560009903114404757516) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597575) (lf 2089087) (lf 5682272796012252938260) (lf 1597575)) (node (lf 122608365592731) (lf 138547525812270) (lf 8191291225207982391364) (lf 122608365592731)) (node (lf 34638576148511) (lf 139646433361966) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564384981) (lf 1022425976594284558) (lf 14564384981) (lf 14564384981))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 7674593214670058078230) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 981901276059746388) (lf 7046766631) (lf 7046766631)) (node (lf 8412670172895966150788) (lf 1135020364117164086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1144036915530088606) (lf 1022425977802244128) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10403111059) (lf 3260741) (lf 6936768493214165762080) (lf 10403111059)) (node (lf 91277957943850287122137102) (lf 954849988058808350) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 1135023662652096576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243941) (lf 999902478013808700) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12550627475) (lf 3285391) (lf 7674674288259443916838) (lf 12550627475)) (node (lf 35737953558581) (lf 7896125292435443646508) (lf 35737953558581) (lf 35737953558581)) (node (lf 6107619411) (lf 9298122900026426048596) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 8191237151226128269324) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1105927) (lf 925761) (lf 8560009907512451268628) (lf 1105927)) (node (lf 10625612834976808763408) (lf 9060220982) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356260921) (lf 1035926877187342388) (lf 35738356260921) (lf 35738356260921)) (node (lf 104576584825607806998102042) (lf 1022425976996937748) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 25840603766799) (lf 3227943) (lf 7674701301061115166742) (lf 25840603766799)) (node (lf 15637881001) (lf 1035953267547095140) (lf 15637881001) (lf 15637881001)) (node (lf 7896134315035445444742) (lf 981886979388473402) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 761937) (lf 124805576359972) (lf 761937) (lf 761937))) (node (node (lf 14295408787) (lf 3457359) (lf 8191201133424225517600) (lf 14295408787)) (node (lf 11879678096) (lf 9371873817837565493278) (lf 11879678096) (lf 11879678096)) (node (lf 1062963875027697804) (lf 126451354222656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811083) (lf 124807858061382) (lf 811083) (lf 811083))) (node (node (lf 10805747853) (lf 3375485) (lf 7231970450385677025328) (lf 10805747853)) (node (lf 94905178124557991190806554) (lf 9298122878036193493036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133264076821) (lf 1026938370301657174) (lf 51133264076821) (lf 51133264076821)) (node (lf 974899) (lf 6124994650483552600078) (lf 974899) (lf 974899)))) (node (node (node (lf 598041) (lf 3326217) (lf 7674674278363839266836) (lf 598041)) (node (lf 55528894341157) (lf 117653516058629) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543153) (lf 9371900851529957670964) (lf 4362543153) (lf 4362543153)) (node (lf 8389369933) (lf 1022424877619511318) (lf 8389369933) (lf 8389369933))) (node (node (lf 1140973581) (lf 3260721) (lf 6493974574551758274586) (lf 1140973581)) (node (lf 26941055082509) (lf 1144052852877934716) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 9298122885732774887482) (lf 13490512069) (lf 13490512069)) (node (lf 1859747) (lf 846773493613166640) (lf 1859747) (lf 1859747))) (node (node (lf 963857191810515078) (lf 3227993) (lf 999887084515459104) (lf 963857191810515078)) (node (lf 33538930286629) (lf 981879282806931500) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609573945543) (lf 9371900864724097204300) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056363) (lf 5903597691702104670220) (lf 2056363) (lf 2056363))) (node (node (lf 34636831121431) (lf 86870478733342) (lf 936845485690978352) (lf 34636831121431)) (node (lf 68723839311931) (lf 112155286749230) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232775721043) (lf 1144052852273938544) (lf 52232775721043) (lf 52232775721043)) (node (lf 7852564533) (lf 8560009904213916385294) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 286731) (lf 2056411) (lf 846754801445732366) (lf 286731)) (node (lf 122606352326811) (lf 1144008871808172039) (lf 882808887232200764) (lf 122606352326811)) (node (lf 1564735) (lf 1035941170838618158) (lf 1564735) (lf 1564735)) (node (lf 122609976631495) (lf 1044959917515800588) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 1812045835) (lf 3211543) (lf 6493974572352735019030) (lf 1812045835)) (node (lf 88859811084653856798556166) (lf 112159246647372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 119852807749686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245099727) (lf 124804905271322) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 7674638256168252850316) (lf 3522875) (lf 6936714450018637217824) (lf 7674638256168252850316)) (node (lf 8707655931444491223180) (lf 1026907583170396190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198019) (lf 963883575726948416) (lf 13893198019) (lf 13893198019)) (node (lf 65427989127207) (lf 1044959920468590648) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14563942553) (lf 3539303) (lf 8191291207615796346916) (lf 14563942553)) (node (lf 846776247694688404) (lf 9371783753541599313964) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7583965201) (lf 9298122896727891165262) (lf 7583965201) (lf 7583965201)) (node (lf 1135037413527748780) (lf 7231916387398939181068) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1335443) (lf 140203773386943) (lf 7674521155976508391444) (lf 1335443)) (node (lf 122608365592719) (lf 98964972503092) (lf 999907975236386886) (lf 122608365592719)) (node (lf 69823216705567) (lf 1135006070465806388) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564368537) (lf 124804099964942) (lf 14564368537) (lf 14564368537))) (node (node (lf 81000834017446539126980612) (lf 3244321) (lf 7010555464011580047382) (lf 81000834017446539126980612)) (node (lf 3825606697) (lf 1144030862041055237) (lf 3825606697) (lf 3825606697)) (node (lf 56630687899719) (lf 117655261069366) (lf 56630687899719) (lf 56630687899719)) (node (lf 6376104017) (lf 1022439171941974048) (lf 6376104017) (lf 6376104017))) (node (node (lf 14161240211) (lf 3211591) (lf 792721501521838112) (lf 14161240211)) (node (lf 62125695688749) (lf 1134993975837982750) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939107644646129676) (lf 117655261069376) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807456308923179341512744) (lf 1022425979815510078) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14698373275) (lf 3457393) (lf 7305766428382346068006) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 9298077842039919706156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14698586323) (lf 9298140914424935563348) (lf 14698586323) (lf 14698586323)) (node (lf 7584194641) (lf 8191291194421656813580) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 581639) (lf 3260675) (lf 738671708923527188) (lf 581639)) (node (lf 2617548835) (lf 102258876825605) (lf 2617548835) (lf 2617548835)) (node (lf 35738356228129) (lf 7600977391653600460852) (lf 35738356228129) (lf 35738356228129)) (node (lf 1126021967331868826) (lf 1022439171136667668) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 81605370651179753903570950) (lf 3391789) (lf 882787996511272982) (lf 81605370651179753903570950)) (node (lf 3959808043) (lf 126451354222597) (lf 3959808043) (lf 3959808043)) (node (lf 8486466157489704943750) (lf 1135009369000771642) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 5973352481) (lf 1022418281623388198) (lf 5973352481) (lf 5973352481))) (node (node (lf 7822230218758660702340) (lf 3375445) (lf 7305793446681575456800) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 9298140884738121613342) (lf 3691421747) (lf 3691421747)) (node (lf 52232238784583) (lf 139646433361984) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958125) (lf 124808529150032) (lf 1958125) (lf 1958125))) (node (node (lf 846764701211852940) (lf 3473789) (lf 8191201142220318539824) (lf 846764701211852940)) (node (lf 103916399648923) (lf 9371927868729675431980) (lf 103916399648923) (lf 103916399648923)) (node (lf 102762974726248130400632852) (lf 1026940569324912730) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395718072385586) (lf 7674521152677973508110) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1253511) (lf 3260685) (lf 8191201126827155750932) (lf 1253511)) (node (lf 88255274414894044227608580) (lf 125353251864640) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4765294659) (lf 9298140896832749518900) (lf 4765294659) (lf 4765294659)) (node (lf 6376087631) (lf 1022435872735952918) (lf 6376087631) (lf 6376087631))) (node (node (lf 2214731789) (lf 3473717) (lf 8560009910810986151962) (lf 2214731789)) (node (lf 90673421238059478307651596) (lf 9297933719155262193694) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 1026922977138868282) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280644) (lf 1022431476434206768) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3825410071) (lf 3473755) (lf 6936768495413189017636) (lf 3825410071)) (node (lf 93091568025198314593337380) (lf 810742495222071340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609439695047) (lf 981896876469731404) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194661) (lf 5903624713299868942348) (lf 7584194661) (lf 7584194661))) (node (node (lf 52231030448159) (lf 1035914784774340638) (lf 1044931877553274928) (lf 52231030448159)) (node (lf 35738221977645) (lf 102258876825646) (lf 35738221977645) (lf 35738221977645)) (node (lf 52232775720983) (lf 1022399588180606988) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 6936723447322287325198) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389500989) (lf 8191246159524894654478) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 102263641554990) (lf 972880879779774524) (lf 105014166282383)) (node (lf 69823350956091) (lf 1144030862041055278) (lf 69823350956091) (lf 69823350956091)) (node (lf 999917878962176198) (lf 1022405085873045518) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 9597722763) (lf 3326231) (lf 7674566193072293806102) (lf 9597722763)) (node (lf 1035920284480454790) (lf 1144026463994478599) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111747289283) (lf 138546787123254) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245034143) (lf 1022408385615937568) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 5570207763) (lf 3350935) (lf 8560027928508030550048) (lf 5570207763)) (node (lf 34637904994343) (lf 1144001175226859550) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698504331) (lf 113257214492736) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563297027211302) (lf 891816086956720188) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 50031738707987) (lf 3309929) (lf 999889283538714660) (lf 50031738707987)) (node (lf 65425170178103) (lf 963864884029161516) (lf 65425170178103) (lf 65425170178103)) (node (lf 114912791199944) (lf 9298185947122674466894) (lf 114912791199944) (lf 114912791199944)) (node (lf 7584211023) (lf 8560081960708442816524) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 106501) (lf 1148555359906676926) (lf 6125039689778361270292) (lf 106501)) (node (lf 8191210140627843104910) (lf 1026919680147488820) (lf 1044949469739319376) (lf 8191210140627843104910)) (node (lf 69823216607263) (lf 837768494254080052) (lf 69823216607263) (lf 69823216607263)) (node (lf 52233044189211) (lf 1022405086275698708) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 11610988683) (lf 3457315) (lf 792716003963699222) (lf 11610988683)) (node (lf 11879653543) (lf 1026940570734198874) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 125351842578486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 778329) (lf 1022418281489170468) (lf 778329) (lf 778329))) (node (node (lf 46732801155093) (lf 3342663) (lf 7010591498306157215776) (lf 46732801155093)) (node (lf 62125695672337) (lf 8412634118803669221406) (lf 62125695672337) (lf 62125695672337)) (node (lf 112713566560397) (lf 1035947767908483136) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257893) (lf 1022425980218163268) (lf 15638257893) (lf 15638257893))) (node (node (lf 120409073868939) (lf 3424627) (lf 8191291208715307974694) (lf 120409073868939)) (node (lf 12416622745) (lf 927836088755142700) (lf 12416622745) (lf 12416622745)) (node (lf 14430134467) (lf 1035944470044786772) (lf 14430134467) (lf 14430134467)) (node (lf 7583965233) (lf 1044912086343974924) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1630343) (lf 3514795) (lf 6789194534027151147028) (lf 1630343)) (node (lf 12013838499) (lf 1135009369739460666) (lf 12013838499) (lf 12013838499)) (node (lf 4362592289) (lf 9371864822732938641460) (lf 4362592289) (lf 4362592289)) (node (lf 6241869909) (lf 1022405086409916438) (lf 6241869909) (lf 6241869909))) (node (node (lf 113810124972175) (lf 3359023) (lf 7969930271034297679894) (lf 113810124972175)) (node (lf 12550774955) (lf 1144040758115811430) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 9298077849736501100602) (lf 5973286983) (lf 5973286983)) (node (lf 1859683) (lf 1022424878693253158) (lf 1859683) (lf 1859683))) (node (node (lf 84022336846697872777953286) (lf 3490133) (lf 7969885240535582031904) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 9298185920734395400222) (lf 12550840499) (lf 12550840499)) (node (lf 52232104501263) (lf 8412643151291691417676) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941675) (lf 1044959922079203408) (lf 1941675) (lf 1941675))) (node (node (lf 103364428988556) (lf 3408255) (lf 855780692398161968) (lf 103364428988556)) (node (lf 9224227824150620029098) (lf 1144008871808729132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 117112149942421) (lf 1144034160576168026) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 7231817309306648477710) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1253509) (lf 3211535) (lf 8560181044298291658772) (lf 1253509)) (node (lf 125905692598437) (lf 7516717063) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624713411) (lf 1035926877858742324) (lf 13624713411) (lf 13624713411)) (node (lf 8523604055) (lf 1044959918186889238) (lf 8523604055) (lf 8523604055))) (node (node (lf 5436088337) (lf 3473719) (lf 8191147086930162090010) (lf 5436088337)) (node (lf 95119232770189) (lf 1134993975837835294) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 1144016568390123578) (lf 15638077641) (lf 15638077641)) (node (lf 130307766132933) (lf 124806381666352) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5972893717) (lf 3375457) (lf 8191147092427720228900) (lf 5972893717)) (node (lf 101716973740197) (lf 8043591158634331406380) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191291231262545068174) (lf 9298185946023162839116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501029) (lf 6493929530858903093260) (lf 8389501029) (lf 8389501029))) (node (node (lf 34636696870927) (lf 94567060062252) (lf 846777891189915704) (lf 34636696870927)) (node (lf 11658900736126696718380) (lf 112155286831150) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 52232641372183) (lf 1022408384273760268) (lf 52232641372183) (lf 52232641372183)) (node (lf 15638143161) (lf 8191102044336818536462) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 1597573) (lf 139105000063164) (lf 8560226076996030562318) (lf 1597573)) (node (lf 105014032031895) (lf 119855827861550) (lf 8560226103384309628990) (lf 105014032031895)) (node (lf 35738356146207) (lf 1135032458745249838) (lf 35738356146207) (lf 35738356146207)) (node (lf 999917328870719638) (lf 1022418280012775438) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 10403045515) (lf 3293467) (lf 7674584207470803320854) (lf 10403045515)) (node (lf 1384489) (lf 113258624057422) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 112157702848566) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202699579551) (lf 846764697520144416) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10134659219) (lf 3359043) (lf 7231871362397781671968) (lf 10134659219)) (node (lf 61027123585063) (lf 9297996769550045495326) (lf 61027123585063) (lf 61027123585063)) (node (lf 51132727140421) (lf 981901273039798336) (lf 51132727140421) (lf 51132727140421)) (node (lf 1071984270166999206) (lf 972880880249536572) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10671579283) (lf 3441003) (lf 7674638259462424887334) (lf 10671579283)) (node (lf 93696104730989123407855654) (lf 1135001672419377196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912656949392) (lf 1144027563506401358) (lf 114912656949392) (lf 114912656949392)) (node (lf 7449927727) (lf 7674692288364302270476) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1155205) (lf 1040449) (lf 7231844334202947633172) (lf 1155205)) (node (lf 2214846489) (lf 98963563118599) (lf 2214846489) (lf 2214846489)) (node (lf 139650796044446) (lf 954862082686713908) (lf 139650796044446) (lf 139650796044446)) (node (lf 104576584825608357357961290) (lf 1022418280415428628) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 13758505101) (lf 3260709) (lf 828744800982728726) (lf 13758505101)) (node (lf 12416524453) (lf 1135026961925505114) (lf 12416524453) (lf 12416524453)) (node (lf 118211393151171) (lf 918836583665762362) (lf 118211393151171) (lf 118211393151171)) (node (lf 778273) (lf 1022424878559035428) (lf 778273) (lf 778273))) (node (node (lf 10182981059645083369476) (lf 3490125) (lf 8191183119025716002848) (lf 10182981059645083369476)) (node (lf 91882494649641645356941328) (lf 8043708244528061857822) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 130305886822541) (lf 1035953265466703936) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 1022439174357893188) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12684894363) (lf 3252619) (lf 7674674293757002055728) (lf 12684894363)) (node (lf 94905178124558541550665770) (lf 954857686519414828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8043744303020015894674) (lf 1144030862041284692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 5903624714399380570126) (lf 958547) (lf 958547)))) (node (node (node (lf 204817) (lf 3211529) (lf 7674638249566820237332) (lf 204817)) (node (lf 8338730055520019054755) (lf 112159246352448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738221944865) (lf 8043735278220454035508) (lf 35738221944865) (lf 35738221944865)) (node (lf 68725718605909) (lf 1022413882503069718) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 927820697673220230) (lf 3506479) (lf 972859989058846742) (lf 927820697673220230)) (node (lf 837764100167843978) (lf 138547525812336) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7047028805) (lf 9298086856935755857978) (lf 7047028805) (lf 7047028805)) (node (lf 811043) (lf 124805710577702) (lf 811043) (lf 811043))) (node (node (lf 711652314142883974) (lf 3473751) (lf 8191291205416773091360) (lf 711652314142883974)) (node (lf 12550824083) (lf 94561624244268) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644900102929432590) (lf 7896161338824648720460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958059) (lf 1044959922616074328) (lf 1958059) (lf 1958059))) (node (node (lf 18144022454287) (lf 3539327) (lf 8560172052492199690288) (lf 18144022454287)) (node (lf 9224227823600260169882) (lf 1026919677798285358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 972894631594852500) (lf 1144039658134306916) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8389566565) (lf 6493974567954688507918) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1384593) (lf 3326223) (lf 8191327227616722354196) (lf 1384593)) (node (lf 8412526037914533249156) (lf 138547525812288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161633475) (lf 102258876825654) (lf 14161633475) (lf 14161633475)) (node (lf 8523603999) (lf 1022413882771505178) (lf 8523603999) (lf 8523603999))) (node (node (lf 11879456911) (lf 3227961) (lf 855768597770256410) (lf 11879456911)) (node (lf 103915728511117) (lf 7527082316872943042590) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107537483) (lf 963882476215304256) (lf 6107537483) (lf 6107537483)) (node (lf 1062977070778040484) (lf 846777891659677752) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10268893333) (lf 3457381) (lf 7969840206738331500580) (lf 10268893333)) (node (lf 99517816152213) (lf 94562295398444) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092016033906830) (lf 1135019264605814860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 6125039685380314759180) (lf 8389500973) (lf 8389500973))) (node (node (lf 52231030431767) (lf 94562295316485) (lf 7674728341350577111096) (lf 52231030431767)) (node (lf 12685107373) (lf 125351036977198) (lf 12685107373) (lf 12685107373)) (node (lf 103367511432038939215052822) (lf 1022420478901846028) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 15571026104) (lf 7674638246268285353998) (lf 15571026104) (lf 15571026104)))))) (node (node (node (node (node (lf 155655) (lf 1007675) (lf 7010609502809062080526) (lf 155655)) (node (lf 88521357615255) (lf 94567060602924) (lf 999900278654992440) (lf 88521357615255)) (node (lf 16980091061) (lf 112157702848558) (lf 16980091061) (lf 16980091061)) (node (lf 122610110881991) (lf 1022435872064864268) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 7379454317793767374980) (lf 3293461) (lf 7231817313704694988822) (lf 7379454317793767374980)) (node (lf 30239724216359) (lf 954875280248963148) (lf 30239724216359) (lf 30239724216359)) (node (lf 55530505183301) (lf 113254932676662) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364451359) (lf 1022425977399590938) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 11879587985) (lf 3440955) (lf 999883785980575770) (lf 11879587985)) (node (lf 130304812884109) (lf 918821190502891550) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980291) (lf 1135019264605519936) (lf 13758980291) (lf 13758980291)) (node (lf 61029942616135) (lf 1022435875017654328) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12416393365) (lf 3424615) (lf 7969885242734605287460) (lf 12416393365)) (node (lf 846777897163571364) (lf 837764092986343468) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7583965263) (lf 9371900865823608832078) (lf 7583965263) (lf 7583965263)) (node (lf 16980484301) (lf 7969732107153134878732) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1204363) (lf 8523604031) (lf 5903633724897170210836) (lf 1204363)) (node (lf 105014031999119) (lf 139646903238702) (lf 8191327254005001420868) (lf 105014031999119)) (node (lf 69823216705591) (lf 1144052852273938478) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564384969) (lf 891790799799894030) (lf 14564384969) (lf 14564384969))) (node (node (lf 1155085) (lf 3522847) (lf 747680007689912342) (lf 1155085)) (node (lf 3288670245) (lf 1026937272333533268) (lf 3288670245) (lf 3288670245)) (node (lf 8412670172896167501956) (lf 1035944469373550646) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1144036915530023070) (lf 1022431475360464928) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 12013723795) (lf 3293509) (lf 7010555469509138186272) (lf 12013723795)) (node (lf 91277957943849737030778894) (lf 963857187447767070) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344237589254090412032012) (lf 1144030862041055296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 57731273498697) (lf 1044938474623098940) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14698111123) (lf 3375473) (lf 828753597075750950) (lf 14698111123)) (node (lf 31339772813337) (lf 8043699245025388494892) (lf 31339772813337) (lf 31339772813337)) (node (lf 6107586627) (lf 8412697198885266473044) (lf 6107586627) (lf 6107586627)) (node (lf 16040911055) (lf 7969885229540465754124) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 122887) (lf 3162371) (lf 6493992585651732906004) (lf 122887)) (node (lf 10805829785) (lf 8926396470) (lf 10805829785) (lf 10805829785)) (node (lf 35738356260913) (lf 98963563216948) (lf 35738356260913) (lf 35738356260913)) (node (lf 122610245066907) (lf 1022431474555158548) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 43433863553039) (lf 3260711) (lf 855766398747000854) (lf 43433863553039)) (node (lf 1400875) (lf 1035953267681312868) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 1026922976333267002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6241787937) (lf 1022439172210409508) (lf 6241787937) (lf 6241787937))) (node (node (lf 12147957909) (lf 3490127) (lf 7674701306558673305632) (lf 12147957909)) (node (lf 11879645328) (lf 954849989938020382) (lf 11879645328) (lf 11879645328)) (node (lf 1062962225558880396) (lf 1135033558256894016) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811051) (lf 1022439174492110918) (lf 811051) (lf 811051))) (node (node (lf 12684894357) (lf 3391869) (lf 7674692308155511570480) (lf 12684894357)) (node (lf 105016045559987) (lf 9371909854331165917228) (lf 105016045559987) (lf 105016045559987)) (node (lf 48933972254741) (lf 1135024762163953750) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 6493929531958414721038) (lf 811091) (lf 811091)))) (node (node (node (lf 598057) (lf 3178765) (lf 828743701471100948) (lf 598057)) (node (lf 88253503491431971867082756) (lf 117656804573248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362543137) (lf 963869283820683316) (lf 4362543137) (lf 4362543137)) (node (lf 68725718556749) (lf 1022425977131155478) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 2214731791) (lf 3309873) (lf 7231844337501482516506) (lf 2214731791)) (node (lf 33538393350157) (lf 774706001621647390) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399367) (lf 981886980865081402) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 1022420481317765168) (lf 1876069) (lf 1876069))) (node (node (lf 1253401) (lf 3359067) (lf 8560289137286418513952) (lf 1253401)) (node (lf 33538930286613) (lf 1135001672419229740) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405666967751) (lf 963882477960216652) (lf 131405666967751) (lf 131405666967751)) (node (lf 1663147) (lf 6493893502061884063756) (lf 1663147) (lf 1663147))) (node (node (lf 52229017165847) (lf 86870478815262) (lf 8191291214212866113584) (lf 52229017165847)) (node (lf 33539064504365) (lf 126450682740782) (lf 33539064504365) (lf 33539064504365)) (node (lf 48934106587207) (lf 138001326563388) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 6493992582353198022670) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 548875) (lf 2056379) (lf 7674701296663068655630) (lf 548875)) (node (lf 88521357582479) (lf 1144008872412823596) (lf 936852082760745020) (lf 88521357582479)) (node (lf 35738356244535) (lf 113257214492718) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609976631447) (lf 1022398488803180558) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 2885787659) (lf 3227927) (lf 6789122477532624715798) (lf 2885787659)) (node (lf 88859811120682653817520134) (lf 1135019265344110668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 125351036977206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612375) (lf 1022439171539320858) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1204243) (lf 3244349) (lf 7010501426313609642016) (lf 1204243)) (node (lf 8707709976289488486540) (lf 1035914782559354910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698537163) (lf 981897974504865856) (lf 14698537163) (lf 14698537163)) (node (lf 57731273252903) (lf 855787289937690684) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14564139161) (lf 3178857) (lf 8560226089090658467876) (lf 14564139161)) (node (lf 846777897163456660) (lf 918828887084367916) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 101553901283135817486237712) (lf 9371909873022863589454) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 7674638245168773726220) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597587) (lf 140204511707358) (lf 8559964871516177481748) (lf 1597587)) (node (lf 7010483411371519295630) (lf 98965106720820) (lf 972891874896052304) (lf 7010483411371519295630)) (node (lf 34638307647519) (lf 837768491032854580) (lf 34638307647519) (lf 34638307647519)) (node (lf 977398781112287384) (lf 1022439170734014478) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 9887797121270128132100) (lf 3277089) (lf 7231916392896497319958) (lf 9887797121270128132100)) (node (lf 7046832169) (lf 1144030862511161428) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 1035947767908483126) (lf 56630687948871) (lf 56630687948871)) (node (lf 778333) (lf 1044959918857977888) (lf 778333) (lf 778333))) (node (node (lf 7748434236364146507923) (lf 3227975) (lf 8191147090228696973344) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 1144001175226941470) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939109294114897932) (lf 1135024762163740736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282128667113555558440) (lf 1022431477373730878) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 102815008776339) (lf 3482023) (lf 7674701309857208188966) (lf 102815008776339)) (node (lf 11511056563710617518104) (lf 9371864818334892130348) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14295916739) (lf 1026937270790029396) (lf 14295916739) (lf 14295916739)) (node (lf 7584161873) (lf 8560226075896518934540) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1171591) (lf 3293443) (lf 8560027921910960783380) (lf 1171591)) (node (lf 87650737709102135901454371) (lf 102263641604154) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4362592313) (lf 8043699249423435006004) (lf 4362592313) (lf 4362592313)) (node (lf 1126021967331803290) (lf 1044959918052671508) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 81605370723237347941498886) (lf 3440941) (lf 7674737329858134196246) (lf 81605370723237347941498886)) (node (lf 3959775267) (lf 126452897808486) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 1144016568389730362) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 846767996055027750) (lf 729121) (lf 729121))) (node (node (lf 1237015) (lf 3391829) (lf 7674728328156437577760) (lf 1237015)) (node (lf 3959857203) (lf 9371927861033094037534) (lf 3959857203) (lf 3959857203)) (node (lf 44535523106831) (lf 1144052852273938496) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941731) (lf 138002668683344) (lf 1941731) (lf 1941731))) (node (node (lf 87971266199692) (lf 3506557) (lf 8560136023695180660784) (lf 87971266199692)) (node (lf 105015911276715) (lf 1026915280557473836) (lf 105015911276715) (lf 105015911276715)) (node (lf 102762974726246480931749908) (lf 1035947768579670106) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056419) (lf 675618015605342222) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1384583) (lf 3293453) (lf 7674701299961603538964) (lf 1384583)) (node (lf 99517413499043) (lf 126452897726528) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570650179) (lf 8486529193584326639668) (lf 5570650179) (lf 5570650179)) (node (lf 8523604059) (lf 82470016614422) (lf 8523604059) (lf 8523604059))) (node (node (lf 3288473613) (lf 3522869) (lf 8560027925209495666714) (lf 3288473613)) (node (lf 90673421238057828838834188) (lf 837756396002197534) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270277) (lf 9298185936127558189114) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280612) (lf 936845487771353136) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5972893719) (lf 3490139) (lf 7674638258362913259556) (lf 5972893719)) (node (lf 93091568025198314593337364) (lf 7527082324569524437036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609439694991) (lf 9298140910026889052236) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389533805) (lf 6493920523659648335884) (lf 8389533805) (lf 8389533805))) (node (node (lf 17044242358287) (lf 86870479208478) (lf 8560289146082511536176) (lf 17044242358287)) (node (lf 68723839311925) (lf 102262098051118) (lf 68723839311925) (lf 68723839311925)) (node (lf 48934106488855) (lf 1022401787203895308) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 7010510423617259749390) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1138821) (lf 8389369917) (lf 7969930266636251168782) (lf 1138821)) (node (lf 122606352326799) (lf 8926003246) (lf 999902477678247996) (lf 122606352326799)) (node (lf 35738356211759) (lf 1135024762163740718) (lf 35738356211759) (lf 35738356211759)) (node (lf 999917878962176150) (lf 1022407284896333838) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 10403029131) (lf 3162395) (lf 7969714098252183502870) (lf 10403029131)) (node (lf 1035920284480454790) (lf 1144026464598868044) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907840311491) (lf 139646432968758) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612319) (lf 1022413883174158368) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1812127763) (lf 3375425) (lf 6494001599448057430048) (lf 1812127763)) (node (lf 26941189316623) (lf 837756396404949022) (lf 26941189316623) (lf 26941189316623)) (node (lf 8043708269824413548682) (lf 1135020364117164096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777095) (lf 1022425979681292348) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 50031738707979) (lf 3342697) (lf 1044925280483508260) (lf 50031738707979)) (node (lf 31339772698647) (lf 981879282807078956) (lf 31339772698647) (lf 31339772698647)) (node (lf 941365585509941392) (lf 1035941171509903438) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584210991) (lf 7231952416195958210572) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 172037) (lf 8523849841) (lf 6493974571253223391252) (lf 172037)) (node (lf 8191210140627843072142) (lf 1035926877187244037) (lf 8560289163674697580624) (lf 8191210140627843072142)) (node (lf 140200551866527) (lf 9297996781644673400884) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909905947) (lf 1022407285298987028) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 13758472331) (lf 3178789) (lf 8191147084731138834454) (lf 13758472331)) (node (lf 12416524455) (lf 1026940570868416602) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821735768226848774) (lf 126451354222646) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6376071201) (lf 846766896543399972) (lf 6376071201) (lf 6376071201))) (node (node (lf 10182836929063844724740) (lf 3375437) (lf 7231952427191074488352) (lf 10182836929063844724740)) (node (lf 91880723694654925561987088) (lf 918821192918990878) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130306155323589) (lf 119854284357696) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257833) (lf 1022431477776384068) (lf 15638257833) (lf 15638257833))) (node (node (lf 8043618172539877081226) (lf 3473779) (lf 8560226090190170095654) (lf 8043618172539877081226)) (node (lf 101716906541208) (lf 9298086849239174463532) (lf 101716906541208) (lf 101716906541208)) (node (lf 14430134419) (lf 9298194957620464107604) (lf 14430134419) (lf 14430134419)) (node (lf 111225344864161882050265136) (lf 8560289126291302236172) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 139271) (lf 3547567) (lf 6936768486617095995412) (lf 139271)) (node (lf 11476983971) (lf 1144016568860000314) (lf 11476983971) (lf 11476983971)) (node (lf 35738222010417) (lf 8486430114392524308532) (lf 35738222010417) (lf 35738222010417)) (node (lf 6241869901) (lf 1022407285433204758) (lf 6241869901) (lf 6241869901))) (node (node (lf 113810124955787) (lf 3408175) (lf 936831192039817238) (lf 113810124955787)) (node (lf 11611234443) (lf 138546787516421) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 9371864826031473524794) (lf 7047028807) (lf 7047028807)) (node (lf 827491) (lf 1022425978204897318) (lf 827491) (lf 827491))) (node (node (lf 84023517438318590189256710) (lf 3539285) (lf 8560181050895361425440) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 1134993975838375966) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929465414) (lf 927853680941187148) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958115) (lf 1130531063778312272) (lf 1958115) (lf 1958115))) (node (node (lf 103364831641740) (lf 3441023) (lf 8560145030894435418160) (lf 103364831641740)) (node (lf 9224227824150620029082) (lf 9372080991117006307372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311307415701) (lf 1035953266137808996) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 7674539167076483022862) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1384581) (lf 3244303) (lf 936830092528189460) (lf 1384581)) (node (lf 125906229502117) (lf 9060614208) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 9298194940028278063156) (lf 14161584323) (lf 14161584323)) (node (lf 6376054815) (lf 1022405086678351898) (lf 6376054815) (lf 6376054815))) (node (node (lf 5436219409) (lf 3522871) (lf 8560081968405024210970) (lf 5436219409)) (node (lf 103915460059277) (lf 1144001175226794014) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638143177) (lf 9372080998813587701818) (lf 15638143177) (lf 15638143177)) (node (lf 130307766132901) (lf 138000521199664) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3825475609) (lf 3514795) (lf 7674674287159932289060) (lf 3825475609)) (node (lf 101716973740181) (lf 810742498443296812) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781587041621250719886) (lf 9371972922318135263308) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315693645) (lf 7674521151578461880332) (lf 7315693645) (lf 7315693645))) (node (node (lf 52228882915343) (lf 810742499852582956) (lf 8191201146618365050936) (lf 52228882915343)) (node (lf 103916399665325) (lf 113254932676654) (lf 103916399665325) (lf 103916399665325)) (node (lf 65427317907479) (lf 1022413881831981068) (lf 65427317907479) (lf 65427317907479)) (node (lf 1900760) (lf 6789194530728616263694) (lf 1900760) (lf 1900760))))) (node (node (node (node (lf 1138823) (lf 16980590780) (lf 8560262105793049591822) (lf 1138823)) (node (lf 122606218076311) (lf 125353386082350) (lf 8560181070686570725444) (lf 122606218076311)) (node (lf 69823350956079) (lf 126451354222638) (lf 69823350956079) (lf 69823350956079)) (node (lf 1777753) (lf 846754801915494414) (lf 1777753) (lf 1777753))) (node (node (lf 13624270987) (lf 3408159) (lf 738672808435154966) (lf 13624270987)) (node (lf 2751782949) (lf 113258758275150) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 1135019264605519926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140202699514015) (lf 1022420480244023328) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10403094675) (lf 3178821) (lf 7674593220167616217120) (lf 10403094675)) (node (lf 91276186993368266130636814) (lf 9371783745845017919518) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 1026937269984591936) (lf 44535388872717) (lf 44535388872717)) (node (lf 1044962122311188646) (lf 1022435875286089788) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10671579275) (lf 3457387) (lf 792724800056721446) (lf 10671579275)) (node (lf 93696104730989123407855638) (lf 1144008871808335916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 8043744303011894837332) (lf 1728595) (lf 1728595)) (node (lf 8523735119) (lf 7969840193544191967244) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1220741) (lf 1024113) (lf 7674566191972782178324) (lf 1220741)) (node (lf 35736342749201) (lf 98965107114036) (lf 35736342749201) (lf 35736342749201)) (node (lf 139650796044446) (lf 963869282075672628) (lf 139650796044446) (lf 139650796044446)) (node (lf 104576584825608357357961242) (lf 846758100450377748) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 13758734477) (lf 3309861) (lf 7674692293861860409366) (lf 13758734477)) (node (lf 15637749925) (lf 1144034161046044762) (lf 15637749925) (lf 15637749925)) (node (lf 127007486173379) (lf 927843783054721082) (lf 127007486173379) (lf 127007486173379)) (node (lf 6241853521) (lf 1022425978070679588) (lf 6241853521) (lf 6241853521))) (node (node (lf 10182981059645284720644) (lf 3359055) (lf 7010609512704666730528) (lf 10182981059645284720644)) (node (lf 97318323159184) (lf 8486430102297896402974) (lf 97318323159184) (lf 97318323159184)) (node (lf 1062963875027697860) (lf 125351842578496) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 893003) (lf 1044959921273897028) (lf 893003) (lf 893003))) (node (node (lf 10403094669) (lf 3449251) (lf 828759094633889840) (lf 10403094669)) (node (lf 94905178124558541550665754) (lf 9298113870836938735660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 6493920524759159963662) (lf 958515) (lf 958515)))) (node (node (node (lf 335889) (lf 3227913) (lf 792714904452071444) (lf 335889)) (node (lf 1351717) (lf 113254932676613) (lf 1351717) (lf 1351717)) (node (lf 4362575921) (lf 8412670159695316156468) (lf 4362575921) (lf 4362575921)) (node (lf 68725718605901) (lf 792716006044074006) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 927828394321764486) (lf 3522863) (lf 8560262110191096102934) (lf 927828394321764486)) (node (lf 1417261) (lf 139646903238768) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 954865383100809274) (lf 5973352521) (lf 5973352521)) (node (lf 1876195) (lf 1022439172344627238) (lf 1876195) (lf 1876195))) (node (node (lf 7895918115861830975622) (lf 3490135) (lf 8560226086891635212320) (lf 7895918115861830975622)) (node (lf 837768498751226002) (lf 837764092583591980) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 100949364644899552838074382) (lf 8043735291414593568844) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859787) (lf 124809468690524) (lf 1859787) (lf 1859787))) (node (node (lf 34636831121435) (lf 9060220933) (lf 7674737344151785357360) (lf 34636831121435)) (node (lf 1548349) (lf 98963563118638) (lf 1548349) (lf 1548349)) (node (lf 117112082825364) (lf 1135033558256975974) (lf 117112082825364) (lf 117112082825364)) (node (lf 8389566549) (lf 7231844330904412749838) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1646737) (lf 3178773) (lf 8560262109091584475156) (lf 1646737)) (node (lf 8412526040113556504708) (lf 139646432968709) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 963872580610506806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909938767) (lf 846761398985261082) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 14026940559) (lf 3277113) (lf 7969930273233320935450) (lf 14026940559)) (node (lf 130304812916909) (lf 8412526032412612132894) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167996939) (lf 981896874993221696) (lf 5167996939) (lf 5167996939)) (node (lf 1044961022799544484) (lf 1022420481854636088) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10805780631) (lf 3506533) (lf 846766896073637924) (lf 10805780631)) (node (lf 103916265447589) (lf 918828887084285996) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 1144026463994773580) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 6493974566855176880140) (lf 7315497005) (lf 7315497005))) (node (node (lf 86441664369572614550798358) (lf 94566925991980) (lf 882806688208945208) (lf 86441664369572614550798358)) (node (lf 139100906021037) (lf 7516717102) (lf 139100906021037) (lf 139100906021037)) (node (lf 103367511432038389123694614) (lf 1022421578413490188) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 15571026104) (lf 792711605917188110) (lf 15571026104) (lf 15571026104)))))) (node (node (node (node (node (lf 548871) (lf 2072827) (lf 7231970431693979353102) (lf 548871)) (node (lf 88521357615247) (lf 1144008871808172037) (lf 7674701321951836094524) (lf 88521357615247)) (node (lf 16980091053) (lf 1144026463994478638) (lf 16980091053) (lf 16980091053)) (node (lf 122610110881943) (lf 124803965747212) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 1138699) (lf 3326229) (lf 7674539171474529533974) (lf 1138699)) (node (lf 56628540203047) (lf 981896878013235276) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 116553870213174) (lf 55531042086981) (lf 55531042086981)) (node (lf 52232641437727) (lf 1022431474957811738) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 14027071633) (lf 3473723) (lf 6125057710773940551712) (lf 14027071633)) (node (lf 6936768500368374268044) (lf 927828389891850270) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698520779) (lf 1144026463994478656) (lf 14698520779) (lf 14698520779)) (node (lf 61029942616103) (lf 124806918537272) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14563877013) (lf 3457383) (lf 891802892347424804) (lf 14563877013)) (node (lf 846777897163571348) (lf 837764096207568940) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 7583965261) (lf 8043744299713359953998) (lf 7583965261) (lf 7583965261)) (node (lf 16980484269) (lf 8560036924712169029644) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1335435) (lf 69826975227967) (lf 6789077440436839301140) (lf 1335435)) (node (lf 122606218043535) (lf 139647037456430) (lf 999906875724759108) (lf 122606218043535)) (node (lf 34638576082975) (lf 954862082686631988) (lf 34638576082975) (lf 34638576082975)) (node (lf 14564384921) (lf 1022431474152505358) (lf 14564384921) (lf 14564384921))) (node (node (lf 9887652990688889487364) (lf 3178785) (lf 6789194535126662774806) (lf 9887652990688889487364)) (node (lf 3825541157) (lf 116557293158484) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 116555749425206) (lf 1630279) (lf 1630279)) (node (lf 1144036915261587614) (lf 1022435873407041568) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 14161207443) (lf 3342661) (lf 7231916398394055458848) (lf 14161207443)) (node (lf 1450033) (lf 1026907583170478110) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 981902372551442496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 57731273498665) (lf 1044959920737026108) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12550627467) (lf 3408241) (lf 7010609516003201613862) (lf 12550627467)) (node (lf 35737953542169) (lf 8486421102795223040044) (lf 35737953542169) (lf 35737953542169)) (node (lf 6107586579) (lf 8486484175180238897236) (lf 6107586579) (lf 6107586579)) (node (lf 17114718415) (lf 8560181039900245147660) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 188423) (lf 3195139) (lf 7231862348601457147924) (lf 188423)) (node (lf 10805829777) (lf 9060614198) (lf 10805829777) (lf 10805829777)) (node (lf 35738356260897) (lf 1135006070465888308) (lf 35738356260897) (lf 35738356260897)) (node (lf 122610245001371) (lf 1022435872601735188) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 43433863667727) (lf 3309863) (lf 7674728322658879438870) (lf 43433863667727)) (node (lf 3154485291) (lf 125353251962980) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 1035930175722225722) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 761889) (lf 1044959919126413348) (lf 761889) (lf 761889))) (node (node (lf 14295441557) (lf 3178833) (lf 855771896305139744) (lf 14295441557)) (node (lf 97318323159184) (lf 8043744273325080887326) (lf 97318323159184) (lf 97318323159184)) (node (lf 1062963875027648652) (lf 1144040757645852736) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 614443) (lf 1044959921408114758) (lf 614443) (lf 614443))) (node (node (lf 12684894349) (lf 3416479) (lf 7969840213335401267248) (lf 12684894349)) (node (lf 105016045559979) (lf 981879284283686956) (lf 105016045559979) (lf 105016045559979)) (node (lf 51132995510293) (lf 1144031961552912470) (lf 51132995510293) (lf 51132995510293)) (node (lf 811059) (lf 7231799294908138962958) (lf 811059) (lf 811059)))) (node (node (node (lf 79791760605869320014184452) (lf 3195149) (lf 7674692292762348781588) (lf 79791760605869320014184452)) (node (lf 88255274378863047984037892) (lf 119852807749637) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362477601) (lf 9298122882434240004148) (lf 4362477601) (lf 4362477601)) (node (lf 1826911) (lf 1022431474689376278) (lf 1826911) (lf 1826911))) (node (node (lf 3288473615) (lf 3375413) (lf 7674566195271317061658) (lf 3288473615)) (node (lf 33538124849165) (lf 7527046288075924013086) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270279) (lf 9298140900131284402234) (lf 14564270279) (lf 14564270279)) (node (lf 59930430971941) (lf 1022424879364341808) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1677910037) (lf 3391835) (lf 8560036937906308562980) (lf 1677910037)) (node (lf 31339638464533) (lf 1144008871808188460) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858267791) (lf 9298122895628379537484) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023323630321834) (lf 7674485122781442850828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 34636831121423) (lf 927828393717252126) (lf 8560226095687728234544) (lf 34636831121423)) (node (lf 68723570860085) (lf 7516635182) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232775721031) (lf 1022395190134030348) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 7674584203072756809742) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 286739) (lf 2072701) (lf 855762000700489742) (lf 286739)) (node (lf 105014166282391) (lf 98965106622510) (lf 8191291220809935880252) (lf 105014166282391)) (node (lf 35738356244527) (lf 1135020364117164078) (lf 35738356244527) (lf 35738356244527)) (node (lf 118211661586583) (lf 1022399588314824718) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1812062219) (lf 3277079) (lf 7231844335302459260950) (lf 1812062219)) (node (lf 88859811120685952419553286) (lf 1144026463994478597) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681115943859833552900) (lf 126450682822710) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 122610245099679) (lf 1044959918455324698) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1543675923) (lf 3277117) (lf 7674584212968361459744) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 86868935229470) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197963) (lf 1026933971449659456) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798918) (lf 882808887701962812) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269787) (lf 3211625) (lf 972867685640241188) (lf 1269787)) (node (lf 34638441930791) (lf 927836086473326636) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 981897975981359182) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584211047) (lf 7969786150348663422988) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1597603) (lf 140204511707326) (lf 5903651739295679725588) (lf 1597603)) (node (lf 8191075032088930599054) (lf 927840488345157684) (lf 8191327260602071187536) (lf 8191075032088930599054)) (node (lf 69823216672815) (lf 7600896326860307644468) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794139) (lf 1044959917650018318) (lf 1794139) (lf 1794139))) (node (node (lf 9887797121270329483268) (lf 3359011) (lf 7674638250666331865110) (lf 9887797121270329483268)) (node (lf 7046897705) (lf 1144030862041055239) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 119854284357686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376103969) (lf 1022408385884373028) (lf 6376103969) (lf 6376103969))) (node (node (lf 1220629) (lf 3260743) (lf 8560081971703559094304) (lf 1220629)) (node (lf 62125695672361) (lf 7600977379558972555294) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912724082885) (lf 1144031961552699456) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282160193960348811304) (lf 1022435875420307518) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 102815008776331) (lf 3359091) (lf 855775194840023078) (lf 102815008776331)) (node (lf 11511056563710483300376) (lf 8412643133699505373228) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14295916691) (lf 9298185950421209350228) (lf 14295916691) (lf 14295916691)) (node (lf 7584161841) (lf 8560262104693537964044) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1237127) (lf 3326211) (lf 6494001592850987663380) (lf 1237127)) (node (lf 11208532131) (lf 102263507779642) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 918833287546896436) (lf 35738356162593) (lf 35738356162593)) (node (lf 1126020317460381850) (lf 1130531059751780372) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 81605370723245044590043142) (lf 3457325) (lf 7969885235038023893014) (lf 81605370723245044590043142)) (node (lf 3959775243) (lf 1135033558256893957) (lf 3959775243) (lf 3959775243)) (node (lf 4899528773) (lf 7600977394952135344186) (lf 4899528773) (lf 4899528773)) (node (lf 663585) (lf 1022420480646676518) (lf 663585) (lf 663585))) (node (node (lf 47832446984211) (lf 3424597) (lf 8560172043696106668064) (lf 47832446984211)) (node (lf 3557187603) (lf 8486529181489698734110) (lf 3557187603) (lf 3557187603)) (node (lf 52232238784527) (lf 7896134317226884448332) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056429) (lf 999913473130086480) (lf 2056429) (lf 2056429))) (node (node (lf 103364831690900) (lf 3359103) (lf 7231979457584931782704) (lf 103364831690900)) (node (lf 105015911276699) (lf 9298194935630231552044) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311307530437) (lf 9298194960918998990938) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056403) (lf 8559964868217642598414) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1646727) (lf 3326221) (lf 855765299235373076) (lf 1646727)) (node (lf 125905692565667) (lf 7516717061) (lf 125905692565667) (lf 125905692565667)) (node (lf 97322144410151951708749891) (lf 1026919678603984948) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6376087583) (lf 124804636835862) (lf 6376087583) (lf 6376087583))) (node (node (lf 5435957261) (lf 3408183) (lf 7674638252865355120666) (lf 5435957261)) (node (lf 103915728511147) (lf 86865713938462) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012101) (lf 1035930176393625658) (lf 15638012101) (lf 15638012101)) (node (lf 107598382910851810972958756) (lf 1130517867491098672) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 2214797333) (lf 3539291) (lf 7969786163542802956324) (lf 2214797333)) (node (lf 93091568025196665124454420) (lf 7600869300864496861228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609439662223) (lf 9371927886321861476428) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194637) (lf 7231790286609372577804) (lf 7584194637) (lf 7584194637))) (node (node (lf 34636696870935) (lf 1134993976576671774) (lf 7010609525898806263864) (lf 34636696870935)) (node (lf 68723839311917) (lf 1135009369000722478) (lf 68723839311917) (lf 68723839311917)) (node (lf 47834326425623) (lf 1022405085738827788) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 7305658328797149446158) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1204357) (lf 114852565098911132447113276) (lf 936826793993306126) (lf 1204357)) (node (lf 122608365609119) (lf 9060220974) (lf 936853182272372798) (lf 122608365609119)) (node (lf 35738356211743) (lf 119854284357678) (lf 35738356211743) (lf 35738356211743)) (node (lf 972895731106496662) (lf 1022408384407977998) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 11476770955) (lf 3244315) (lf 720658409925640214) (lf 11476770955)) (node (lf 126455112851590) (lf 981897977524863054) (lf 126455112851590) (lf 126455112851590)) (node (lf 125908377182403) (lf 927853678659469366) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202699579599) (lf 1130500274231050272) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 5570224147) (lf 3522881) (lf 6936723457217891975200) (lf 5570224147)) (node (lf 34637904994319) (lf 7527109338470707314718) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679437) (lf 1144027563506122816) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 936852083230507068) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10404224882845061103626) (lf 3359083) (lf 6936768496512700645414) (lf 10404224882845061103626)) (node (lf 34638307581975) (lf 1026915279751872556) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912791199888) (lf 9298194954321929224270) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523735143) (lf 7674674273965792755724) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 303109) (lf 1040509) (lf 6789122476433113088020) (lf 303109)) (node (lf 8191210140077751713934) (lf 1035926879402246196) (lf 999917870841036888) (lf 8191210140077751713934)) (node (lf 12819316894) (lf 918833285130879028) (lf 12819316894) (lf 12819316894)) (node (lf 52232909840411) (lf 1022408384810631188) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112711552835723) (lf 3195173) (lf 8560081966206000955414) (lf 112711552835723)) (node (lf 15637749927) (lf 1035947770123173978) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821735768159698950) (lf 138546787516470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 778321) (lf 1022420480512458788) (lf 778321) (lf 778321))) (node (node (lf 10182981044251920580612) (lf 3440973) (lf 7674674284960909033504) (lf 10182981044251920580612)) (node (lf 91882494582086001678942224) (lf 9298077834343338311710) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724033677) (lf 1135026961187029056) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 1022435875822960708) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805797013) (lf 3506547) (lf 6936804530807277813808) (lf 10805797013)) (node (lf 1531963) (lf 9371873825534146887724) (lf 1531963) (lf 1531963)) (node (lf 14698569923) (lf 9371981933915436531796) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 5534689832924518449166) (lf 974965) (lf 974965)))) (node (node (node (lf 204807) (lf 3383707) (lf 7010555462912068419604) (lf 204807)) (node (lf 12013854883) (lf 112155286831109) (lf 12013854883) (lf 12013854883)) (node (lf 35738222010401) (lf 927840486801653812) (lf 35738222010401) (lf 35738222010401)) (node (lf 8389369947) (lf 1022408384944848918) (lf 8389369947) (lf 8389369947))) (node (node (lf 711647915559436422) (lf 3440943) (lf 8191291199919214952470) (lf 711647915559436422)) (node (lf 12550758563) (lf 138547391594608) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 8412643141396086767674) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 1022431475763118118) (lf 843875) (lf 843875))) (node (node (lf 84023517546404981246148614) (lf 3408215) (lf 7969930276531855818784) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 1144001175227334686) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 9298086866831360507980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056431) (lf 124809066020952) (lf 2056431) (lf 2056431))) (node (node (lf 1302559) (lf 3473791) (lf 7674728336952530599984) (lf 1302559)) (node (lf 9224227824150619963546) (lf 98959670804526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 118761551708356) (lf 9298194966416557129828) (lf 118761551708356) (lf 118761551708356)) (node (lf 1728691) (lf 693632414114856974) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1646725) (lf 3260687) (lf 8191291198819703324692) (lf 1646725)) (node (lf 6641602578041397330052) (lf 138546787123205) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 1135006070466281524) (lf 13624729795) (lf 13624729795)) (node (lf 8523604047) (lf 1022407285701640218) (lf 8523604047) (lf 8523604047))) (node (node (lf 9731956877) (lf 3178809) (lf 7674692296060883664922) (lf 9731956877)) (node (lf 103915728511141) (lf 6862999530218191224862) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 927853678659469376) (lf 5302231115) (lf 5302231115)) (node (lf 128108474179749) (lf 1022439173015715888) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5972959257) (lf 3375461) (lf 828752497564123172) (lf 5972959257)) (node (lf 103915996995749) (lf 9297969755648862617644) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125297806) (lf 9298194953222417596492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315693613) (lf 675616916093714444) (lf 7315693613) (lf 7315693613))) (node (node (lf 34636696838159) (lf 810742494416699399) (lf 7674701319752812838968) (lf 34636696838159)) (node (lf 12685107381) (lf 116553870213166) (lf 12685107381) (lf 12685107381)) (node (lf 103367511432038939215151174) (lf 1022418279878557708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1900728) (lf 6936768483318561112078) (lf 1900728) (lf 1900728))))) (node (node (node (node (lf 1204359) (lf 139105000063164) (lf 999877188910809102) (lf 1204359)) (node (lf 105014032031887) (lf 8926396462) (lf 7969930296323065118788) (lf 105014032031887)) (node (lf 69823350956063) (lf 1135033558256893998) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973401685) (lf 1022420479036063758) (lf 5973401685) (lf 5973401685))) (node (node (lf 11476885643) (lf 3440927) (lf 8560027923010472411158) (lf 11476885643)) (node (lf 3288670247) (lf 1144027563976278094) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 1144026463994478646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144036915530088654) (lf 1022421579755667488) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 12013707411) (lf 3195205) (lf 8560036935707285307424) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 918821190502973470) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140365) (lf 1035944469373550656) (lf 51132727140365) (lf 51132727140365)) (node (lf 1071983720075411622) (lf 103360737542204) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12550660251) (lf 3506539) (lf 8560081975002093977638) (lf 12550660251)) (node (lf 93696104730988573316399126) (lf 7600977387255553949740) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839167571) (lf 8412679184486756958292) (lf 5839167571) (lf 5839167571)) (node (lf 8523735087) (lf 7674701295563557027852) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1351813) (lf 8389533761) (lf 7969714097152671875092) (lf 1351813)) (node (lf 4362346527) (lf 1135006071204577332) (lf 4362346527) (lf 4362346527)) (node (lf 17047216286) (lf 981883680853590068) (lf 17047216286) (lf 17047216286)) (node (lf 104576584825608357357895706) (lf 1022420479438716948) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 7527046280383705464964) (lf 3162407) (lf 846759199492243478) (lf 7527046280383705464964)) (node (lf 12416589993) (lf 1144034161180262490) (lf 12416589993) (lf 12416589993)) (node (lf 127008023044291) (lf 954865381221597242) (lf 127008023044291) (lf 127008023044291)) (node (lf 761945) (lf 1022431475628900388) (lf 761945) (lf 761945))) (node (node (lf 10268876947) (lf 3408207) (lf 7674692299359418548256) (lf 10268876947)) (node (lf 11879678120) (lf 927828392173748254) (lf 11879678120) (lf 11879678120)) (node (lf 936861435992506508) (lf 1135032458745249856) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 892971) (lf 1022431477910601798) (lf 892971) (lf 892971))) (node (node (lf 12684845205) (lf 3187075) (lf 8191183127821809025072) (lf 12684845205)) (node (lf 94905178124558541550600218) (lf 9371900847131911159852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 46734814781461) (lf 981902374027870294) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 7010429358823966933006) (lf 974947) (lf 974947)))) (node (node (node (lf 598033) (lf 3260681) (lf 8191147083631627206676) (lf 598033)) (node (lf 55528894275619) (lf 113258757996608) (lf 55528894275619) (lf 55528894275619)) (node (lf 4362575905) (lf 954862084565925940) (lf 4362575905) (lf 4362575905)) (node (lf 6241820749) (lf 846759199962005526) (lf 6241820749) (lf 6241820749))) (node (node (lf 927828394254614662) (lf 3211569) (lf 999881586957320214) (lf 927828394254614662)) (node (lf 24741897609229) (lf 139647037456496) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094345) (lf 9371900854828492554298) (lf 7047094345) (lf 7047094345)) (node (lf 1892579) (lf 1044959919260631078) (lf 1892579) (lf 1892579))) (node (node (lf 963853893275631750) (lf 3539287) (lf 972865486616985632) (lf 963853893275631750)) (node (lf 1482805) (lf 94562295332908) (lf 1482805) (lf 1482805)) (node (lf 114912858300615) (lf 954875278705459276) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 127558583386204) (lf 1859755) (lf 1859755))) (node (node (lf 52229017165851) (lf 774706006386376734) (lf 891809489417191472) (lf 52229017165851)) (node (lf 35738222026805) (lf 1135006070465789998) (lf 35738222026805) (lf 35738222026805)) (node (lf 118761551593620) (lf 1144040757645934694) (lf 118761551593620) (lf 118761551593620)) (node (lf 8389566517) (lf 7674566188674247294990) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1384601) (lf 3195157) (lf 1044916484390486036) (lf 1384601)) (node (lf 8412526040113757855876) (lf 139646903238720) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 102262098051126) (lf 1613893) (lf 1613893)) (node (lf 52232909938719) (lf 1022420479841370138) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 10805715085) (lf 3309881) (lf 936833391063072794) (lf 10805715085)) (node (lf 103915460010125) (lf 810734801861902366) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107553867) (lf 1026932871938015296) (lf 6107553867) (lf 6107553867)) (node (lf 1062975421309026468) (lf 1022424879901212728) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 12416393367) (lf 3539301) (lf 7674701308757696561188) (lf 12416393367)) (node (lf 103916265447573) (lf 94565516623916) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436465229) (lf 9372081008709192351820) (lf 5436465229) (lf 5436465229)) (node (lf 16980484325) (lf 6789122472035066576908) (lf 16980484325) (lf 16980484325))) (node (node (lf 86441664369572614550798350) (lf 94567060209708) (lf 936849883737489464) (lf 86441664369572614550798350)) (node (lf 16980091067) (lf 138546787123246) (lf 16980091067) (lf 16980091067)) (node (lf 122610110882003) (lf 1022424876948422668) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 8191147080333092323342) (lf 1024123) (lf 1024123)))))))
set_option maxRecDepth 524288 in
private def p39040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234e234891511a549561659254a71b14549c5c2ef0ecd250e4d68942a71318043ec538184c64e029c3c35d0fb14e1640282cb08420eea9bed32926f94e0e1b5897b92f626b4475532385920f8499153818fc61b543bb8329058e0fac37682e926ff25e44de88cca6ef0ca49bb537d86960e8c1cd537b91b2241a93ad2750f954de614e8edea6cb019c9b280aea6ef0b1c18f5375a58a148a4c2c985137a25029b9c6230c254dc64d6897a90bb26ec42e806692932524033534b80ce4d2c132536f92f226f44e4536d82fe02129b5c6050c1208d2444c9bf11114d4e0c493529363271c4d887caa6d34d6c5c283e716d54d6e1f483f118594a5e9ad888c90ff270443f486790ce4a5c19d536780ce029c9b2d35710b54d8e08781549b5719a4335866d1b19361e33986771b0d35866d586530caa35826d5cd6d0cbe36aa9b0c18102b54d7e19c83ad11f62382478c9bd11e14d763f189b3937a26cc3e549639376258a438c9bf10e14d6e4dd88aaa6b3261c48353579382219a9aac18b26a70414042535189e21fd29a7c10701094d360c687f6956b011c445815495672ad45598084a69722dc42d5349a4ae23ba4a4c85d1376252245cc9bb11714d1e07e8084a68b06340424821900e20829a1c3bf113e190a9a0c80b0c9a1d64419533fa62e193c3b385b90b6e0b5499ec2d100614cee23c84710bad4ce6083824901021662928c19f07f649424acc35b06b24bb2485c80306a20644931863d113f242c48c896e8bf74ce42ad86c90d9e17ec1008959137a227a99cc941128626f44d68959114217ec3668200a66f20243d1882ea62b1fc498a48199016206299ac80710314cce0828248a66326f44ac532f8b5619224a2c97512894cb60848084a6572464485532991e6261e4d68986a59f201421292cea64f0ca419053258b2e270a991c805081a4b3a990c5a30cd218ea98fc805032219bc31f531d8822492298dd2e90ecd24f64e8893ca5ab1b5c96a531981f6036298bc75d0fa6193a98ac151073d4c4e256870ea623124c018491593a22452987c5030a794c362778084a5df141c2d5864e933320344cc83d9248a0d641ad92eea617229c44ac9bf11294906456885f90be019a4ccc80d0eca0b5c16c924091f726ec47d493f9332271c49f48ff92e223fa4e2c5a30bf1215e42b88c8933b26743a4485190a22712984c49b0a794c163c49304a60f0b4c1fd9305817a0c324b2c9d112c94c0e0918162a603187c2fc52ff8b5a16bc01852fd901a10d4419434381a60cf219fc34300f60cfa97dc80d086a20c2389c6d70e254be636f87a509821c7a97bc50325c94bd615b82b10df50a4e36f86e3052525b64b68748932f215c4cb8748a5e71d2418f8999138e23524b6c99f0c76214e429896ca5e302f41874967938e259a977c5130a2200c2976c5090a0a00c2975c3fd0f0e0c22974c6e10dc600c2973c5b10d1e194249cc9ad12714b963c4929aa5c7168432c863aa5c31b743bf86fa91bb1b743c1929a90ab215446e52df88aa0e6a96ec8d725b726f44c252d985960c7a96bc2c706560c7a926d24d0e914b562568712a5a704041a252d18e9225ac4d6899ca59f0d441dd52cd8b0a0c943a38558a5970b2c1a883c2a593167c2fb52c78c7614a4962c96513a224d28f6c7b30f5a47b2961c96513a2270a46cc9ad11b14b0606f80dd004a01e40ae52bf8236052a148c05105214af61d6806711fa217e4d1885ea57711c426252b9807e0ac4127827aa56f01441598290a56b21fc4e088a8a56716c432552b181d6090a08fc121023e1f62957c35307a54ab63eb8612a55717fc3ec52a98256173c32285baa54f00f40c28084a52b1c5c2749294a54b093c13c52a380a611dc28184c2a5431b74370849ea53f4a6c3b3880b0369452e8a584d1099e45328a5d15109ae452a8aac7810e75453e94f9155099e453a94fc4d509b6452a2b5c56b08ee130a94ec3d104aa0b6a94dc80d05a61d9a88fc5030ecd441e883911f053a444a883c2a30552441a94ac05125294a6602882b501094a5e4e088dea52b0a5401784c68c17182c3ec529389ca4a462b18598a51f014c2748084a2bb1ebc3d9915ca51b0bec1a3528b8dbe4a243ec880d08754a2636f928790121f62942c38b07694a0e1be83b4a503070c0e3838a916f270445b527f8202040c894527d80a20acc14b4929937e24a2481c3c30406240c4e3889ca4f71ffc480890910ae214c4e1896d0c7a18fc3dd873d102d49e621380c703fd206e403877f103510c640087eb086220a293bc4f3010949d64d989bd120949ce03c862ca4e324ec3a48853133d165e4e889008b27164c03e8596a47f48fc32852538daa1f8c3bb9252a4df0d4c1c5526d92ca1684243885712961722935c8070f0e101c40d4ddf9bbe20ec6a152698dba1be2933c80b0a0e193a40fc8070f0a207a40ec8071039245e42a8916a4cb13b43fa526383220f0a930c4950061497e40585b10d161434324525d901616c4345850d0ca1496e36e849b0dfd49664e99257938e240a92ac34d0775494e13186f0a4a30b4c1eb524f83220b2c31e87c9078549364e38998a497200c2d0865b0c7549264018191077d273e4e889cea48f05241c352458c9e1f5c1ec52438cbe1722920c64f247f16dc2dc8030a47b19c427b84ad0aa948ee03c807f068d) (ReplayFast.packedGroup 6 0x4bc465c53538f4e20b29a1c941266217da99fc0fb01b94c8616389948ae71d642b94e25a7a63894965531388e2131a712ccab161e1fdc71286670d0e4bc641687a7194138963908cab196a2f9c3cd86d7161e4cd43a587690efe1e143c3882d0e76326c5bf807b058e25b42648ca101ba12b4063924509ee3894971d24d130525b63488caf1006168c27d865512d94b5e422884ea59732e441d8c90933f13ec4cf52c78fc64e622fdc6790bf54b060199364a553202c99f5283900a4d0a931c803258d240e4028902a49f109c92752558dba4eea485c423121548fe405923e8df31b7437c52458fda4c4a91ec80d248927464029262938f1e6491e49c190024ef24dfc3ef26b526f640593a49377201492a49b9808e4d8a4dbc2bf26a526d64019320935f05fc1da49ad8f2a4b5a4d5c04f2581268e3c492f093431084965499f90064b8a4cec5ff2551264615d92829303040494643bf900a0efa375c6d50dd504d601a81348e1f1b5c3874267806e099a134c03704d1099601b8264891f00e4247448b8072122a244c0390911123601c848c815700cc05540ad806602b2053c033014d02a601980a8815f00cc0574157808e055a0aac04702a90566023815882a7011c0a94139806a04e2064c0450191033602280cc8197011406540d1808a0342067c045019d0a2e024828a851b0124146428980920a2209ec0350279124601c849084d700dc135428f80920a3a09dc035027504de01a81368963012c25844b3809612ca257c04b095d12de02584b6896b012c25a47118dae1c42465c9c7119525364e3894c91672744459446f93a211ba430c9d110c125d64e889809097268c42549239346248a462c9a3118922ee4d188ba90d7268c43548e39346238a43bc9a310ed24be4d1892e909326ec424492d93762642490c9bb1241230e4dd88c2911b26ec44648819376220248cc9bb125923d648c88f491db246447648d192322342452c919114925764ba895c92a725d44a9493b92ea24ea451c975114526564d6899c849b26b41264979935a26aa431c9bd10c523a64de88e8929f26f44a74927937a25e2489c913124d264e48989949267244c499497192e2264a488c971122123964b888e4918f25c446348bd92e222f2423c9c1108d247e4e0891e908b26fc42248bf937e22fa3e5c9b90f95266e4db87ca923726d43e548b3935e1f2a3a4c9a10e9122c64cf8748915f266c3a4446f923611ba126c8b30499218e458824c90c322bc126406790c6019a42dc86100cd216642d8066909f21640334013909e004a425c84b002521364268012909321240094847908e004a9ecc4870eea1f8429580a5061e097437853d793b620a21ddc80507750f0e40283c2877b20141de43c1900a0f0240bc7ff102d20a640088288c7f200c31f46439006190a31dc8030c7518f6401863c8c83200c32046ed8daa1bb2377c6d50ddd1bc636a86f08abf014c2af53c3809a4f0a9b0c04f26c14c660269318a60f1e249835251901a49429eac2b105214bd636e92f4a57f00f495f52bb80a64aea975c2d325d54c0e0279302a5cf202c97352b390164aca957c80d255d15ae029856aa54b0ac4952529d813e4a7294ac2b7252949fe07f927e852b014414a429980a20a62263c053098d132e02984ca898b014c26244c380a6130a264c053099120c64048830905f2024417482d901220b2419c80910650a5e028829684f300fc13c464d90161932325c80b0c950f6e40683da8ca3202c328464990161922327c80b0c9d4cbe405932e84b71b8c12d447d8dc211f206dc04d01b5037e02680de8e3f1b7c38f415d809e05720afc04f02bd058e027816282c3013c0b040dd809a037206bc04d01ad036602680d8817f00ec05f414b807a052a0adc04f02b51bee36e86fa8dfb1b7437e471d8dbe1c7238dc6df0e351c6636f871884ef00fc13b427f807e09fa13dc03f04f509f601f827c893f010424f449d80821272251c0410945128602084a0894b010425243d3901a0f4a1eac80d07a90f5e40683d687b320341ec46ff8dba1bfa9e0c7ff27814bbe40592eea1cb00fc872531790164c5a149c05105254a8602092a0927f24fc3a453d3996e4f464208c90908b211400953cfa6f60c925b2d3cf16ca2ffc1958b9a96cb0cb41988b64a79f3524610832917a14f3626386e108f21f629e5c7d9025a4f1a16cc75f05b20b5c3ec93c98b6616d401853c78ebe1d7405192e8a78b4f14898846322454f162328467236d157e2af847709894f0e04e80d8a783200c4028ce6a77f1b7437d87f705764eaa8d0c77704c60ba288cd11908ca46829d8d3b100a618629dec79b0fce20a29ddc6e30ebe09ec18553b98daa1b5c6eb53b789ee15fc2ac53b588c6119c89d46f9a4ca1be29d9c6230ff14ec630c861508f213129d7c50f01aa028a9d6c18102fe1fe29d5c7f50fee4ea60c683b4a74f189c30c53a58b561f629d1cd45095a34b2820d11120820d9c89d50e580da008413d4fdd9fba423c0f690e4a1d343a484b81ed1fc14e8631487f4a73f1b5c3cd87ef050e1c42480c1712579215e42b8900a73b180c3fc539ba5ba0c7a9ccc6d512ee239c376836b272f1c849cac3a10fed4e4e3ed87730daa1ffc4bb88e713861bc41b785c7102d4e4647588cf935a233a9c7c4ff2495245601e803f24dd)) (q (ReplayFast.packedGroup 6 0x52ac62f54af8f4a130438c54ad84c61f8c37654ab8fc231ba3e1c7c3105152a61f389baa94f1e1c41054a5a8ae2082a51c42705962742a50c0eb015d527e0c883c0a93b1dec5cc549b84c60daaa4cc5a10c79525e24386f0a92b09d41c5549387421fe2957c3f7255d5246627857f18ad0f561fb83d4a91f129c30b548d85720d12a45c4ff0f421572a44c151047e07f2a43c3cb0fb152164208bfca90713ec98f548190aa1d22a3fc8fb075d51f616c83d8a8e31f7c3bd9470a8f7024c018547984ea0e32a3bc17b02b551d613a86faa8e70a1c18f53298fde0a1c9cf9329073551c61f88816a8df1b5c3f789b287ab0d4c1ea53218f424c82a36c0c70f420c82920d241048551ae1a89314a76f031c3d093b6a8d34fd42fc54678e661c6a980c1510fe2167c98054658eca0c32a31c1510fe22712a30c4ff018e1e842ac545f86a20ef2a2ec18102c1516e28186a0a8b30ad414b54578e9620ba98dc1b303620f4498d545582921762a29c4930bad514603c859aa89f0d4c1c3541d87f65072180c3010ecd51360be815aa89709d4a24c7830dfd511e3c084a0a88b141c9e852cb86a61f624a4c9490b19182e39993fc88d311a430594272595510e3ec944188ea1272a13c7a310594f463c480bd0a85326e1a487e51365182e3058c9b259532ae013835c99374f4465b93df19361a5c3488cab195e50144b293dd1966509c40e840507fe30a41a68c7ea84f4f7c64d8775103a10142039426a84b1ccc38c871d0e964bd697a9424a87f06ac4cc460b8c164b2aa1ec25304ed5096148824f0df54f862fb8281094e1c7a9e9c4710985182e305868d195611a499b8ca10dbe4f84659942527a54c460a4835526221772a12c40b27be326c2bf84f70eea50ec6538819137a1e1c40e834916fe0f741e28c7f05920eec2cb8405284950ee3ba861f0fc2167c32f9439890e1724291893912a14f8639993e127e61fd29fac95d13354fce3d184e709ea1c629f0c7a30e661fdc38c871b056a4e06261802f05214bc62d485d6a517127c2eb460b8d4a1a843058ca0a0271c64587c71f04ae291615b82908c1711a499b88090dbe29149e88cb70fea1c843998cb3161e182c6488be7086e0f141a9882118521e1c9c08b7e961f11a49e88cb7148a1fd439a87a30e3e11a499b8667161e2f9c14887a104ae4f8494585a9194d29163d188090dbe18144b6c5ff0e321c7c15b87d904ae0a42234c46912da4fca234ca4508d232aa65ac61f245d11a665a8ca1095a2c3c978896d08d201f45f380dd018e4fd48094a4592da11a40408625148a4e62a19c4891226019a9fac4e7148b13a43fa46f98e6e1be24b6c96d2595271e429899a92db32d45228cab0cce11a40418081161e271c3d38691105e32bc9e88cb7286650e465393df2742326c39b8cb30eea0ed433386d717ce10dc3cd83f912da208416393f4a873168c04180810c3e194ca1c83dd19220ed41fc840318fe2dfc0c882c90c7a227c98e54399036208465987850fc2326ca1bc487277550d604d80d6a8671fdca0cc4f50ff1271e65a8cab0fda199c23486d719421e6425693d1196e4f7c64d857f138e250499892db248a1c849d087f5194e18749644a45996a1a5c650879908d2020c040807d148a18949e88cb70fea4a3c2779419194e16a42ed86170236056aa0cc66728322c3aa18c3f9086d50be091942d82fe056a234c469259620b43a593d1266a32daa15c2c30e75507616983d8a7e30fdc1ec52eb857e0ed2712c4ff0b46260c4c48967128a2574321855d03da17f249ec5f7266225a248bc2a310b918fe961863e88d33894234818d00fe32444208cb7283a1fd2234c93d1c4a4fc49e88cb708d238943fa82c30e76206c20283b488d332ac9e88cb725964f7c64d8b0f0d221e9c657882f280a25bc48b8c91047e2f9c648840b0fe60e8421b942918524eac15d82bf25d62dfc1f5832908d150a61fc881ca8371d343ec493d8cce506c3508cb5194232ac25687ed09921e6471286d727a232dc9ef8593193615fc4e38f3f128224f499892db248a1c843fa861d0c5a17dc40c89bd27ba1f243b48787103a0dc4659942796fe0f74a12cc292847098c96354218e421fd2a0fc09b01bd506e65a8e2527a232dca0d87f5058650769ee873aa83732843cc941b195e1a34965541b8c46329c3338b0f0c5e1a94a0cd3e117cd504e2d49412a6cb1dd49b253bb8cb24eec4cf541793a6259c4cf52c3a586205aa0ac5ab2827126c2eb5243890e187c2cf87e1248550464238872a81f0ffc21b540d9112213aa05c6270ff14c263c09308a813026c06c54078ea24cd2a02c65509f626d2a01c65527dd500637593ff8b92254c4be53fd8f02126c93453fb8afe271a978c6670cf619e497853f981fa03729f5c4ff27d6492a9fbc94312d54fd63c38b7ea7e74d4c96553f18d2e4b2a9f7c4fb0c754fb63ac882ca7d725ac4a185589c4b2c3c9658e250cce20b43d3867919414fa615592bca7cf0b0439d4e2597ce389496593d1196e32d43cd8b0f2766329c9f093e5905a4f8e3a59334a7c31a5c3468ca1195e031c32993db12d6250c9db8c9b27bf1e1499a53dd8efe4cd29edc5a1277b13fc31d53bb8b92253c4b453a58246056a19dc85b11ca0cea9ccc6190c2616d40ad5365890e1baa9b1c773102d4d6e16583c2a5e3) (q (ReplayFast.packedGroup 6 0xcdab11c4e72c453d667ac8f490d6a3d427acc6cb0d723d62b2bc88f02a9595672185ed1c61594e4ca8907078159463198e6eac9f30ec6208487186d5936453888902a5583e36e86e32c1d592e2cb88e6ac93159c26256478dd23a82b22c16902a9590e078833aac83012c0238e64ac7f1f4c36f86e10c2e18542b184c4ac7b171c62e562bac4258aab1dc6dd0dc60af413d5639857a0c2aa00c775090e5002b18d6311d4158de2b49512ac6b19a4b19c5a30c794a869ef92a0ac631b3c79a562f8d9e3d4ab16c6cf1d7d4956038807b0206042492a562b9d4a58a63648ea6ac4f1b7436f942b27ce5822b12c97110b5588e36f86e10c0a131a19bc315066d588636686cf1e914df63f78415273e0a1c9be561f872a394ab02c03d2c09587627584a0ac37019c4898490ac3313ac08185370b35585e36e86df00de01b439d56159d523c1c2308ef2ac273d4c3d98ef8ac23063404282bf05760c2ab07c2bb04f558360b782a32b01582e74c8e9106ce38cab04d6091d32118c74a560988ca119c77056079e8a3d642f68e70ac0b047404a92e8ac071b7436f9601810201fc39d55ff92de4cac1de55fd89e657ee0848598abf306a40d28030abef095c1ae55f58f0649a2a9dc1812a7557ce23884a08c1f183c3ec55f1856a0a5295fc17b257d57be1278276abdb0c648cb55eb86b20b5c1e955e98e3e291438c55e78dfe0af49344c038b0e161460155e58f02125437f55e38f120c3aaf0c10102121502aefc0f928695776027804d046d576e24395c2abb3141c32455d7857609faaeac02b04f5574e1fc8820aba316a43ec52458dae4912ae7c34b0fe222caae6c78d105d572e8949145089244daae4c17f02c1571e2608612aa3b13dc2aa544385a20b54a8e53b1932e23229d6c7f50e661cdc3fc82c30dba4d4c9d893ad135e26441b894430dfd57169b8896aab871bac29195c1927625f2932c4a509de49923dec2bd04fd1eee27784a48f6f13bc24f45f9928615521cec7bd0f6e1eec4789331073a17e41d0861d0ff156fe12e86feab7b0b241dd55bb831656e60838248ab6f0d5c0a08386ab6b1e0429e854524d2040c39c8737010956ce188830d04da0b5401855b18b565152ad7c1ab25dd56b624d85dca8eb1e0ca3a55aba73e0a1c4c588f5073d2ef60939360977356ac5dc8657177956ae3298661179156a62c9859b01fa15eaad3c1ed2a2d0eae03180650756564c09c54dd86ce0992951c4c709864a8ca6e55a582fe568e0af8127824e04943ec55a1895e21ee499887aab3f1d2c3ac8540ab3b1c7c39d45478a8e1d4429f559b86aa0ed2accc35905ae0f62acbc1352b2b0ea4ac9c8ff1109558e267846b026e558c24455918e1a0a2aac7c027005e127c05f826f2b1b1e0c37d558b800602a288fc4a1093a1e0488f55899112054cac3c1d701ad561601980ef109d560e3798535093d56060758033008e043cabfd52d10b155f63a987650a8555ee0c480f9261955e6279859aaaef0e040a545799266224a2b9c5730af10cde42d88e5066d320620e840f082a3202aa5d54b116955d6244891310dd4d462799350aae704242cd557182061662aabd5570b35532603f94c8aadf054c0078288aadb558c09b556b868a0afc16087fcaad316ac0d0864aaacf141c99755658e961d642a155639226221aab0c08300f61662aafc34505720c3aaaec4d510b9556e084859901060d12aacc7510eca0c22aabc5310a721d9aaaac173021e17b40ab555391fe0eaaaa8c5cf0fb1553e2b380daaa9b261c48d554b917e0a2aa7ec0f729f9552637b84a0aa8f04a43ec5545821e04daaa1c25304f55506031805f00ca099445e888510da54fe09a953d8012029aa9bc06300be002c0079536aa7718240af553988c60ebaa9bc0a7299a04daa9ac111026d54ce2b18611098554c64dc952f911654b643f8136aa5718cca8c552980c6019413495250279549e45f88b4aa4b22f44425523872a092c14655178112545aa90d35710e5547e09a94df02a954761ab8030aa37022406655178196545c4395519822a06640aa888d112d545e9ab80a8aa2b022c0538199112a2192a89c09301ee0362a88c50d0d261942a87c2b904f554360a4950b870e0e2ca84c2bb04f1541e1a583a306d5541608294eca61b010498655038dee1292a80cc4717360f946654c35986a0f845bb54ff87d60f7c5c454fd812602fa6d3c6610cae369aa7dc5bb0fb153e608a8152a9ef0a7c14e916ca9eb039c0729128a9e7023c06554f181e603a47ed5047806a00e401b9046a9df0a7c14754ed83120922398c85b12e21cc2a75c2cb06414c4e2719312a6d3092c13242f985f209e25b4c0fb067926fe9b489bf07c60fb45b454e9907620dc6a454e7a972352a2e5c59f0b9553960be8160a9c703e406e54d3a9a634d2a70c13529bf21fc44554dd8f4a1d9aa6dc43329b31e7c41454c3882e530aa6bc34b28dd53562bf8d64a9a720ec6e954d187ae1d6c41754cf907633caa4bc775292d53364358882a9970d341ef83bca99301e41a254c789f614aaa61c1510fe2530a1fec78707fa2082a62c12302b9530e1d1834b0739530620d94bf858e51b2a5ec2d307f60f4aa5dccd90afe3342a5cc8411bc549261659248a96f210467854b5886e20baa59c42b199152c63648522a8431874a1054ab8fca) (ReplayFast.packedGroup 6 0x3a40555369853a4da2bd0c16f026d545e0719516aaf70b0cabd559185465642a6ec2a729b952ae2de94aaa9d320e4a7453b78cf24eda237c6d908dd218e36d8862849b1b6c12648618db62182bc8c5692f215e0615e9780aecb13ccbb2558389e6560a2b2c4e90ac95e7e2028820ad9b0aecb6656ed82f65bb2b60c4ef2d815c6615b9718a4ab1d3492a56798e9a59e2b45c2212d1555de0c29576a48b1e64922553389ca54caa8dc0e32a350be615c82f8a9eb03a4a7a54f181ea53c24dcc16713715e761598294934320144d0499d88ea26724c0c2bf130157ce27195f2acb303dcb2c53d389c64f4a2afc4e50abd4aee27192baa54b00fc952579b859210941dd5763825602840da533d86ae5d8a4acd2ed12b2068c1ec52a9817a1b7428392a90a8a1d9c0d281a9092a4cf2a30c68328c1091612382450109579613a89a32bca0b54168803106ae05041c557998a0e1932bcbc89f07814d1615f934491df26c4477839aae671274b9984a0af2b13942b184c8af27179c2a584aeaf23089c9fc578f81060204148802b02bd5e36023816d10b95e2e9348278af130a8c374824b04cd5e1e041807d06895e1607e85692f070884a04550389de540abc0c6f704f55dfe157977d82f22172003c039124221740038488aef703eca1a57798eb61d942bd5537aa6e5502bbbc36702795dd62909516aee7119c12157718a2e1652bb7c56927f15db60ed9684aed71d2c3ad8308ad9f018c02f96ceaed3238c45642db84b20b6abb3c18b020e4c32bb2c5350de61292b9ec1032e7949de1609276813f028404f87668ba7174c3ec4715820e166a2b2c7150aca1312bb1c35500615d8608381d4aebf00bc13c53d5849e4f52baec56901fa1652badc77909f61974291534f82fa4d3a9a4c351073e4d241dd52cb901a4b2a94dd41d25365d660d381a325d15d5e27b8522aeab1b8436f87d30c265d4e27284c486431e5419057518c9a193c2d886a6ae9f4cdc39d574d84de096aa23d4470a8514fe29f85430f0257caba5c6e10dba1282ba4c0f928115d1e2d8868d0c915d16327820b0c915d0e131916aaa5f043ca9757418412085c32656ef89ae11ac2a596eeaa8b059caa24d9f8dd2367ab9fd5510c595cf629b80beaa6b130ca9a84c6ae77147cb9ac0892e69496e3c0925aae730adc3fb57378ace186ab9ac0e301515cce3c086fa85e70bcc3b357038a965c0ab98c03909ae217ab97c01f002e061c2788084ae5b139c04256b9811e5ae2b95c20d01ad5ca60f996b8ac6f089cb1b57278ade0854a8957259266019aaa7c0fd2a9d5c8e09a9547ab260eba188c367075d0c1e1838753062104ae0959546ae4314748e2571f8af212cab8ec18b2d515c6e25996a509195c6638b8294ae2f13bc250571589d2131ab26c2772bea09eaa96d64d04852586310952d12c15c4e09a92b504855c4623884e309395c3e0c5970d89da18b2b85c0ef0a3a02a2b84c21102c15c1e04580a8ae0b1a5cb51570389a212bab80c2c301095bfe2d5864eadfb03e4b3ac56901b9472636191c8aa5f059ca979674adf71d442bd56f981c614742a79516a98b0814a6256f78112038c06556f581fa1662b79d6e127555bc627384c2addf17cc25756ed823608940ae56eb857a4a3ab74c11b02bd192e2d5864aaabb012caae56e7802e007c04256e584a60d72b71c015003a0212b70c3730fb15b1e10e96c6aa7f4d5ca9f56df8a4202a2b6ec07900f60dc41da56db808e076492056d989e2041c2ca56d788e6127ab6ac4f10b315b4e27885630c0a130ab68c04b08d650cab67c06505c654dc13388b9117621a444180a7001204dab66c37304f55b2e0a583750fb15b262389313098654d63d2871a813305bca9a4097812e02643b356c78c0e5aaab62c10f110204d41af835cad8713c40c086070c595b0637b849ead7f153c0f480caaa9313bcaa456bd86320322af7c2b12bdd5aee4558242ad73153406556b783da0c5406456b580f6020c05f802909395ace0f694f2aaff00d4abf56b188d61c3425856af843e50d2b56c2fd067d02ae044851d01555aae0c094c4ad5300ec07f8084ad4f133c23584af09125a9648f892aad471e9c41956a187be103c4dd569f8d2e4d4a6b0c47509453576b4f8d610cc2198c6ae569f8cae3582b4ec1110b8e558ab4dc5ed02a95a660888367026959ce1509672ad2f0604303815cad2b092c024885910b622dc46388ff04ca0a2419483a8a78700bc01584a10102052a2b6c56d27855a4e0919360a4e701f49395691804e035ab47c29d049609a2b46c2c305761beab45c56f28115a262d486230bb55a1e0b3810f03e254c293bc10924ed5a1604780c8ad0738dc3868e42ad035a0477284611df95a0622b845b1dc159fe04d92e8acf31d7cb3c567d80d20d1271fc04f02464ba40ce815a9c7738fc7598efd06d238eab3dc0e51c4d59e61879667061959de0b39675821e054ab39c38f075159c609692e8acc3597c79e84d71ea54de6b3093791d8d4da61b49368acdf220c09b566d81ee024c06b566b81d659a604580a6accf1b74371950eaccb03d40738e26acc70da462e4c27872a309a71fd6631c7e0d8c71a566386ca0d9c75b566185520a8c757565f89be136c79a534b84964d2ab2ec0eb01e6380aa9fc87f2a7d596e1c0960eacb3024c06d43378f62)))) (q (q (ReplayFast.packedGroup 6 0x9a2c61d3dd1a7963062028c44b17f130430d58bda80e1932c5dc11d2fa5553636b954d273d62e64c3939e93371b54243899aa97f0caca5f58b7816a14242a158b58f024bb401884950a7961aec359856a637191c98d58b385964c92c58c6df301562be2cb89bab15b0d441e158a7803e629a992c3bb264a205ac4dc67f313561fec3f92a8affb1e8cbfe583d82c64c0cc1e58ab85a25e02c54c74b2aca15142758598b14f01ac0a558a58dae1e6c96844bb897611f2c51c04f009a08b2c50c287120a23c41cd589f824e058abe0d7c112b54d664d09359273d1a4e0d0869287af0ffc0cf83d6afdb13dcbf6589d856e0a5ac4dc42306a220142d08191312e190cc4cc7470e8649d44e8589788460d440c8980491631ddc45858958ed60caca569893a6fe4682c48c34d06dd623e13194ad311b25ec1b7564b869a0b2413183c12c960dbaa6dc42b2b79505e342941729b5622e1ff881cb113165c4bb5887880a2072c15c4ff305562164178831252f1e9c3504159a52e0562c41c75b061962060d485130ca161fe3ad93048e271e5c38957478a0e5d1ac3ec76b132961ee2cb949eb0f3073c0ea8095036961de07c80d8a493109c924587583421a3ac36d86d30e7615c0d0986ab0e31e1c2018820b0df6184c2b83c930d71d64c35586d886e6182349c50d0d261932347c68f25650dde1bb87d8a8e70b1c1949472b0d716c43468650b0d35d1c3ac9856b0cf165cade57b782f65edac32d125215607847fc54c186525302979c6d70f360a1c979581988226062c31c853133d06ce1438712836306cc0d892e8b0c31a34418585f8d224d4ac2ec69b1061616e0cf86a0b0b31e14bcf58578d1a20b297ec69b25f9615634a985383425e62c28c89f2931613e80790c503c2451a941c4ff032210443419282a53710041a982d32536268c1368958a9c3043c0b394e0a81b50340aa584d8d3a5a8ac25c18b0491610632998408e331e8c38c584989da1292938d2712ead2ad642381671569611e020803f0dfd611636e92cb06a616cca3e97fb034e09c49e45843886a4942c20c66b27b550de2d09436b07f02e40ea583d8b72499ac1dc5070a85183e02993c90c1e04b26b7c19f087d0f560cf83d48ccb199432d8d6eb0731d743ec42d986a60b649f85837a67a1f62c1ac59f25b91d163a287c7077560ce286864c8bd317a44d95831b02646f2c17c6e909155f3e32d97cea7e30d4c9f8582d817a0cfac0ac487302960ae3d08994b0530144029871eb04f1d941855825851223144474bdd97ba0ca45ba58038b42600ac09d81323a5608e14389acb043063cbd5581f889211848a354e1a9c2054ac0ec03500721732c0dc1912fc94b7636b92dcb0330644bee889f2995605e016802f270d60562e694c7025e02940e547a9890e1f8436a84fb0cb21dbc9b88939132a4d943d48522b027112c8955811880202f4abe9304b01f1034a2f499b8b92254c4cd580d8dae1e644ca43bf913e0efac05c5b10fb1531e32c94c6b01312842a34f959f2e146c7ca5797af2e5f7296ec7ed13651c4618f92dd0e215eb61aa97acb00f1e8c38d5805900a25a44b789b326561d141e157dd8cb25f72712c4ad1c4a4912c01c4ff0c8160068b28fe303f24262bd6c2d12f595f16be281b4afff00fc01d8306affb0a0438d57fb8dfe1bec277849caff31dbc3b58d72afef140c2a157f5805a06d2bf9c12b03693e668ff851d1f315f6e32c97daafe3040405f57efa25a438c0f8908aafdb1df44ca57eb857e0cf2bf4c26d061d5f9e7f0909703f2458abf2c5a10d0613fc32157e38d06267a29dc1e91f8914ce299853b0ecd5f8636b87ef050e23babedc7e1090e5f6cbeec5a12fb95f7e0638ffaa7b34dc449c93d8afbb13ec32051efa3de46e422d9132afb7571437857d98e961d6429e57d789da12828a0d00b2282078485f52618f0249a493086faaf935f0cbe4849cafab076489557d18df61bf427184710f021272be5d7d12f962f4abe9c18702955d0e1f59742afa30cc41948c22af9f168432057cd82120d1a23dc47b0b755f2e1968b66a55b4ab49b0861aaf935f0c04184ef04ee1bea588cb11082a105c5794b119622106c5f457c78a8e150c02092ecaf8b00a42dd526184e24982be1c6ff2bce09dabe0c9870e255efe1658351050e5ef61cd831f2f77236447957b981a615cabdbc11b02b95ed62db85110c915ece28380bd2f631e242a252e58a0e4b92bd7c02f08f25e8abd6c26d04b55eae1a9941ca90313fca40946ca7370a1c9cd97a8aca72014b2955e387d60ca416391a0aa1f13a426153b18f12578ca87830c8c7f13ec32e863e85d70cac16393b105d55ea6391939eab7b0d341f295bcad8b059cb6256db82d25b6aaabc1032aad51f6406947ca637203498d57638ec25d8a4b0c17312c15b4626796d0ad970614b65567d80da59f2bd3c4e50c59565e0b89596ab4b1b7cad24e258d06389216cc80d05b14f3602993cca4c713ec931524f900a493aaf2c4012bc95dfe270977eaeeb038cbba572981d25ca2b5bc08f2d6d569e07195a6ab0305a4ac055ab8fde56aabd2c4eb0b294eee2d093baa86f1f84a1b579b86a25e6abd1c7a32bd15e4e2699792aeef05c4bbb534f809e4d3ab4cc1712d315ae607496b8ad7f03a4b5f56b189b65ac2b64c4e32d915a6e0b6969a8157) (q (ReplayFast.packedGroup 6 0x3ce2cc9c75d0fa61b743a686e109d613b42a185d90945664600497a0b31f152406e567f824659facc6c4f50e755066a0c873a9dbf38bc79883191dbd662e03d873ab3130d941b3917cb12b0b1cc4a5987b30e1b3c366922cb30f457c3649158b30b05bc121598389f613fc67b5981820a5faa9a3c4f1268d65fe5fc832b172965f64218ddab2f7210c6f14a1f86520cc450f59798c461fd2cbbc34d12d225bc474932b31ba11341dd597590862f4acb9d3fb130a4912b7dc74b2df548ae918901f0a9a48aacb8c5b132d165be5288843149925763d198288bef168c4c1898912ce25749de86bf0bed65b6649842117fd5bae01f96ea827304e40078268b2d719cc3368dbea64f0b1c9935969809e014c30d4a9b953a2a6c0185411a822032acb3c66726a54bd6a3387830e664bd2be8c7332fa16596594884116a962c602985b110161f64c5886e125d201dc26259638c0e057acb0c54f2a2d657e1ca828ca8ef046ca3b572d80a65cb296fc7a106a210343f8828725aa260c4c5925710aa23d49c292df25b161fe32f987e93371f8432f899aaf771524338857f0b2648ba9afd3152f760c92481c3511205215e10d96928e830aac9af4323ad42215caf1431d86461d0418e595d86961f94477c3a311dd654e3cd9952a8d7108ca35595b8b5664aacacc4e5098d4c961a687df26494b563f692d4b2af165c9c2583790161d742899836b073202cc1c865090531f9c41458a18fde6282caac6df09821e94c5f87d90e3e049cafb587d8daa61f2296c0b50a891496296873d0a490c7e3ca939f050e1ebc18f48b18daa201416488b088ef1c7c38d84772a1d654e2109385050e4dec18f5951857a09e216bc35905ae0f6aca7d0a903c23fdaca6c4950a89652e24b85dca5ab1e6496a58eb812a00c27f9c2871fe5602e405980aafa31e8c38c97d10e35590e34d9426ac4b1b54b1252fb8d364bea9a5c049269549e64029278a8db1004c7546438b46064432152798d06064427f9945120e25ac2c1c583294508ee2138679047608fc44e423b884e064427f889d0476241c4b5994a8b071f24321423b8476031c3d084ff084e0b2c40286d511b2250cca2994728da0c94a30876b053e160cb21489d832213fc93c889d12ce495cca5c6430f924d6a101c8a50405651e36a9946ae93081cba44d918cf2364263dc429085e31eaca4c2ed01da0ba2ca3c7772641172e30f85ca85bf1d1c16f5271890e49c2ca2c2cb3055650e9c7865b25856016c028642ac4b121c3ba865f2c49626e3f8989ab28301f40408248af83167cbe0593f8b42121c32c85ccaf83187c2e447c390021e7427b8995120e275c3e183baac4b15fc93852cf89f619642d08775090e200436a9931133e50dc4b5896926e224e44ca894f26ca14ac29187970b9a0aa426f80ef02e658922fed7c10bf949d6400835124ea4b3a9bac76b0ca6121c27d899f0b0e4dd2c9cc59f0c3e51a6402835102a21fc4a34490382a2240a712c7ed1c495f8ec9c97e2ae2705bcb8958158b42605225ec4bd2bd164f624393650f5a5d6a2adc795018e52fc2c2855a8e27012c0248712b2771614c209939a7ee5182c9bd23b266564d642f88fd07512bae579832b15d50b7e16f852ab26715fc27b943aa963267c4b5893909f6121c3ba94b1286d5896b12872eb263267cae29496b25f1e9c2b8592d89ce131ac95c50d0d221922c94c64b265e06fcc7059278c461a82bf9c09f2fe564960828346b2475334aa25921813606d2b80c1470bbd33be2799700998f33bc4218cc6b23f1a749a9591d8afe19c42a485170b7a187c32f9237246249cc2ca551183425442c8dc25906b964661a587e51361645e2d486230c29645634d882c8abb250c2ae534b853a4d2aab7c88d118655bac89c089019164462768041009a03ec9a2590f8c061f62c86c35b07b5642e0808346a5c74b8c9cf5909900650142d189c6b20f212c44c8196b20b1e2416983fb134602f424d826f12b21512a5ec149071535bea5e8d6f2839640e1fb8149289d4ef62d1867d2779640623f812f0bb963e695a813ca88710040a4944b31f2525424b9442b1ff043cabf58fd89f62652c7dd2e12bde1c6aaa5c29d2a9560be26d982eadfb0854b7e5729811e5ca2b5bc0e72d6d525e3f094968e271f9c38953658fc24d92bfcc76d2ff152b63bb94acaaf70134abd56cd84a65b3291ec3ff0356638491e5695806e5a52c7cc78308020524a258275061e525424b80b3267914a627d86550a514e0e3bb94ad04c64e0ac3fc77530fd62861a898a1270963dea3788ae95eb108c57a58f581be4062985c111011605bc0cc930b256116562788594b1e716c4aec58f1886e20c2be8d3d52fa163be3308d04b08f1dfcc23587f890e63babffd7ff101661fa938c4f724e163be2bf9756b1db24141e0455b8ab6251446d58eb817a0c1ac74c12702b5639e6228bd906562daa9c2c3512709547e087951eb1cb0b2c1dd58e3978e61c463458e18ea22082c6fc66d1ba163761ef836aa8f30524a3c58db88e2127ac6cc76f1755635e2c28d7aaa3b15fca8e58d58cae198c5d25769aed2090ac69c049008e0e7a60dc32b1835634624f85dcb19f1d642a24d538b0a161c6a94c4b8b0e312ac66c4ed0bb9632e23f85dcb193311c2008b9ab18f19b4a0158c58bc25462aa5c24b2a96) (ReplayFast.packedGroup 6 0x178479d8e2103f226e2255c4cd0faa1f3436f88df1e6d07ee769843f1cc6059cd188049006a1f543e686df095607ec040818d03123cdc75080eb10b20a2446fc4d32c7e686a255c87301c2216414480fd020e388475081e132250a26d1b8f3483f73b4c21f8e6302ce68c40878049111600d40fd8ee7051238842558f29072e59dc0eb81ef286a3a0a255c2891c4203b442c84cd11161f543e686df11be05542f09a41279a3cec799822b09a212ac2548f350ad22cf246fc0ed11be68b479d81f103ca3a0c75081bb1e220b9422e8334851303b4439991303f268b479d41fb887e398c43981fb1c42038cd1e991283f710fc731810f02ce222c0fd8f29347e26040aa822b34823cea0fdced3087e398c0b39a31009223044458035072e0a24b3b824b03de07ec75d8e831e7600fcb2f9785345e21624c0c2bf076a2da421b96af2f5510fe439817f32c63ca49a8843f1dce546c4c08dff33ce388411280d7004a056a4c0c43f1dce0afc0bf812f0faa1b7437182f913024a12cf3c87332c63ca49a8843f1dce679c266817f1da6012401a80e33226075c0b086251e6e05ccd2259e7aa360afc0bf804f33ce02140eb820f044a00ec7508e211bfe68acc89551b8dbe1b8403e80fb021204047108f351bfe546c2a4854d33d568e607882491d4110fecb18f29087e038407680f101ce37fc7508e210126083c06b443f9da60a7ccb18f2902fe012401a843f347221640b799991d4168e636e86df099a68a4d1c443f9da6658c794817f006a1d54cd48f3d345268ec0b781731d423cdc1078161087e181c4165351b2c63ca40bf8ed3009200d49a88ee7053e0c54710822502b6009406b80e101f203f47508f3502de2164d1bc4dd2cc21fcc79b5351b2c63ca44399a3726a2691e3aa882cb46f52e421f81d7346e0894114821b1d42388479d8e83345619dca7959639da6658cd0783131c423b9c07d9a11857e0d12cb1ced311be658c773829f34223cd407a84510f660ce2d08ced332c63b9c3aa840b02fe1b7436f882f2972209479d9a1133ba3cf2d21c20d04916846d1488c110e624ac37095332f223ccc710870d2b22039c0058011342212cc0eb85e102c1658e205875532c620bca5c5963904a3cec9a8c2bf02fe3b4c024898f006a0ed49a88f353486658c79b817309ba6916d188858b2c73cd4b1187f31e663cf4b30870d05461eb4397535182fe0afccef935102121fd4b739962b4871f5436e86e301e603bc7508dff05f24a02d18c2a31e7a677cd185a2d83ae68b41248e2103c23a82d16c1d704923a8407881d910b23a0cbc28f352d1668b2d20c5e10dbe1b842f585f31e6e64b47995a3f83ae68f471080fb2d5e3a0c0ec94ed1d4168f60eb81e12a0a3a82d1dc04905462162d18cf350fe668c2b2fc6dd05761b7c266965f347350ac79e565fb3de597c26a81092e5a3cca615c9bf185568de107820d1e52683c7105a33874268cc3fb5a3583161fead19c6dd0dbe4f9c27984f51e6a68c63648f36b45f03bc79a5a2d89a23ccad15c0e501d638846ff82250126038406b5a29899a67bc26a9a27b37e3ccad12c7d5333e0e1cb335a23838e3c42d10c75d0e9a687e29e94fcb43b667416e80a6b4374f347995a1985420e541445a17833a4ba2d0ac83334272094a5c5a0f8dbe1b8c18c9a0eb4231b7c37196bd341f0a647695a0d9a62098c5ca576981e25da419a5a0b81ca03c470c59bb807a66ead04d9ed340d6816d0281d903b6383a58ec417081a2c72b0fd61f1d31681ecd687f6b40b394c0f68e12b40700f437186e1013604740185a018b2e4b1acffc0e533fa0322a3fc17128fd67f643888a70485395e72b8e730e1a3992b0fd61f1d253ace1d182631d6567ee3fb87f909ea67e636f86dd27cd5efe3f7879b08425efa612c83d184967de3668f36b347020404183b4ad075a0c72657cbaf96668c6a559f3b3e63cfacf8d9f11d4567d626a84d31eb567ce7a9870d1dad67c6749870d1d5967be26d84e11e6d67b636f86e32be167ae2628f32b35f3ccc3748ebcb2f737fc70285c51bd1539ea73997b335d52e63a694b91a9620f499a8d4ca973210ca5c99e98e9a4cd2b23d6471d5906b60d681af25d166cecd98ef0b337376cccd8c78b39b1d7c3ea99ccb3cf05fcb73942cb3cb084ca7659e3908632e2cbdc84132f5678636e86df2855677e36e86df33bb13cca155889a95a6224ade599d8dba1b8ccce59db9d7e37c428e8ebab3b337fc28f8f34b3af3a541708e9cb3ab37bc74a82e31d21674e13c837d061967467288e1103c239d2149c2b30525673e03a807106796736bac83d8b39701ec03f8248b39305f4ccc59c79de63b0c1718e06b38b622437559c38a6e127ace0cf430d8a3cfacdfc6df0dc218242634eaf9d5e1ba476959bd8baa6692b23d6471d2166ee0e181b7278d5a5607696948a5b1d743a6852cb3730af4b7599b789ea5672cd3c6e30dc2669ab4bc2272d2d66d61a683e706d566ce71c85c51dcd66c63a681c7104166be41e8d4cb35b0adc14959ab8fa61f543e6820f04124f2acd4c6dd0dbe662e03e998ab34f57e498b59a589da5d2acd1cc0106562e72cd0c1bf028607249e35681ad023a7474c84551d29667e36e86e305ee667615c8278b337098c5e95999841e0922ccbc34d0fc60b2413191a127220daaccacec30dd2))) (q (ReplayFast.packedGroup 6 0x4bc3ae87d30faa1d3437186e103d637fc2558ebb07120cd4788967905ce27e44fa95f91e7217742a28b7316e219645b644ab81863a840f58011025e1d7c36e874d0dc66894255827d03760c32255c0110faa04bc1c38335818612aa0f5c0c303723a82061c0111dfe05c409780c301e203ac0728ee71bfe3884d12803b03820134bc2967f1c763cec7319a4103ca547a061c0111dfe11940088eff11c605c436e86e31156090c0f58f29066a0d7c1b383651d763c4413d827d05fe01ec16e8dff018621a443688e511bd238e36e86df05360abc79e84f30e750cd60088eff02e222ac12181eb1e52075c4718869121a238419a8b3d2ef638840f481e11e76398cb6399f6967b004409787d507123aec77f81710fa63b9c59e89f71bfe070479c85dd1e220b841f9866116e127de01a82e3014e54fc4fb800b2a82216259ec75f0e9a0c2c0e08308866b004409786dd0dc668947738b3d04fa4ae416e92551da60cd418a94351c412cf6008812f0faa0e1c4c0c3c9086d238e008947f1dfd22ae0088eff02e204bc45588ad11f6238c1888ebb344a3b9c15588df06be0eba46fc0111dfe04bcd128ee7055605c401a86dd0dbe1b8c370963b04fa4ae413d8f3d05ba3b4c041955d066a3ccc18a84c50ace3882188c8ab11f605c4153831083d707ac0f38f3b2f0a3882008c011087f3a843638f388513152425740c3814e0224b578e20802310fc7738289018600449ab812f0eba1f4c3a681bb03723c446ff85451e72177441082e501da029c0448e212f0a19246ae443f8512004443f86dd0dc610fc6ff803b012a0be40e08ebb1e220da40dc8ea102de04d4086810f25d2013c731443f930200449ab843f1c42022405382dd01860424bf5443f887e0a24008887f009a026c46f8ea102de04d4086810f25d2398c4d7c0730432056a4c0c28901d6038c7508e2111bf06241039332895706ec750443f86be26bc061428991be12ac750801126ae3a0c21f8dff05123b9c088887f026a016cb3482dd3301237e00893571d0610fc6ff828911be3b9a144c0ed051259a246fc4ab1d420d7c0c492ea89573a0c21f8dff0222030c008887f26ae05bcb35813505120d7c59e443f9d0604444c080c3002221fc9468ea102de04d41af960f1d7612ac21f82a933be3cf2255c0c30dbe1b84266805f09561fcc79e9a2909aa398c46f8f33111e131443b85490ace5acc71044ab820600ec79b99ef0956134c79e817f1e660b0c947498180922602946d28d1dce5424d118111002221fc09a835f06d2583c75d55098312030c081803b002222dc0b981671e6e398c2789299269e3b4c15d8ebb038e3c441709368a51b030c01d8111002221fc15f928d026a05cc0b38f371cc613c49a7528d8dc61b7417c8ebb06d2688a21fc0c31d060444008887f1d4205bc09a835f087e2cf677389af857e677c9d5443f9d4205bc741803501e2217443a843f1c425db418a8981b3da3b4a21fc0351d4205bc0788e830076030c09787d30faa1b8c370804d012600c409696371e76077c2339240818758c40618ee7002222dccf68ed303f63cd49ab843f1bfe66c40e38f111e7211743d988151a9110fe052828926a202ba144c6dd0dc60b7417195091d75030e00888b733da3b4c0fd9357018638844c08dff01120a2475080a705ba667421f8eba8513030c71089811bfe022400888b733da3b4c0fd804905123cd49ab803502de687475d9735053a217443a8b3d03ce26bc7944b3d8afe032a4d7c1d7347e076c731942f1d05260615f8101251a1b8c36e82f91d760afccf68ed3002222dc43f812f0faa3c441c5836926d20b744c080951d06044409a8167135e398a4c0c75d0e9a14f4bf840c3802222dccf68ed303f621fc02689811d76030c750816f167a00ec04992e9021a5284788951b86d204d2a50c75d0e9a0becd0f4b3db3da3b4c00888b703f626040618ea126ae37fc59e82dd29424d46cec8f38967b03ecbf54981809a0afc00893570dba1b8c01f960f04f20be41af82dd1bfe54fcb3481671d0659fc73140c3802222dccf68ed31d76030c6ff843f887e3c441739368887f37fc00888b733da3b4c0fd935703763a0c79c99d92e0d030e0e39a2101863c420fdcf350dba1b8c07a80e901de03cc7738e211bfe3a840e382f934423c4475d80c385ba4da2008d9ed111604bc01a8ed3009210fc73181673462237c42c80111e6a03bc59e8dfe80230044769843f1cc6059cd1880350092222c46f885901c2043c06189811bfe03b4d088ee681870384445892b09e213942798f371e663cf4b4d85ed0e1a075c06184b5331e3882008ced3087e398c0b39a31006a012444588df10b2038409781fb1bfe2cf40088f34967b1f5436e86e301ea03cc7738ea1057e0be40e38189250900460fd8dff111610fc46f8e631da62304495898109e213942798f371e663cf42f695910e1a0044259498180763b4c21f8e6302ce68c401a80491116237c42c810f025e1f4c3ea87cd0dbe260479b963f279a3cccaaa969b072e3ca4d1f8ee701e2039c7508e21009a024c0dc967093033b4c21f8e6302ce68c401a80491116237c42c812f0fa606344c085e10bba18b24c0c18d021e059c4dc815703ae0e5c7949a3f34723b9a46fce630dbe1b84266828909561fcc79e84d51e66131426385630ace) (q (ReplayFast.packedGroup 6 0x398e5b988810dc21b74b8b85bd09de1b7c39d942b05360af46fb8df1006e5ddc7318de91d9366f47024ebb8dba1b84277849f1d431d543ae8e838aea380c3ae875f0faa1b7437193d1037266c40e381c332a23a0a749c4ef33f13a0e1ec838b1e3239145b78ebe9c831b7437084ef093e66b47208ed7062a3bac160875d0e9a150c07f93d106793906cd684ef16e667e472080331be60c546fa4e419c82041ccd680451d923a0c76582ab1cc6612c76c4e83820e53b2720c881062a3902731c4d32ef9390637086dd2e2e16f427786df0e7650ac9f382bd1dc23ac4bbb8e39337a1fe2710c6dd0dbe1b8475284eb16e65d2c24f8def0a2e00cc04480e30152545c434886503ae21c40668e21335a3a4c18a93e71d29388644089190b7a011475684d51c423a9ccde8e332a8a394c7208e9902e20abc42e4e41b3da3ab426a84a733e212d42f095c89c43135402287d30c3a5dfc2ec8e992cb63a44154978d28ee394a6ffc6c31d521b0c002875d094e1d54060857d0aea30bc6c34dcf852a4de26dac0c11b0d30be3ae875f0faa1b7437181b93362071c0e183d91e4239246d393d12a161b74371827d1d862dbe1b48c2f18b20fa45b74da78fa61b7437084a3093e13b42ec4d878eba1b743a686e10a86128c24f806f3326050ccdd4ab7902a3a72559c6070d41286eb0b805100da1b7436f8ab914362acc55b87231dbd2dce36e86e109d6670a5b8cf5d1e8617cc7374b3da9721f4c36f92bb0c3636ac6c349f59ea215347a249dfac0e277c2f385eb1cc9277e7a085f31cd526be0be94c491fb013c0918336887f51dc30b41eb8a9e154c79f400faa42029a002c1eb087e003c79c80051c821d743e981b70c9e188c45548e3b1aa2eaa455c75d0e9a238a255cda71b6a194c6e7400f83d600147208187001d07ae0028e411e723cdc47e9317036e1b04750400f800a390445597b71cc600f40f599a7262e01bc0df81bd036e18b47888dff1d42052400784ab2cf2277a0f5c1eb2c463cccd048ed31e721d3436f89f5135e4cd4568870d2c2e3cf2568cab70cae2b424fac75d0e9a18b4278853d266a35724d7c0051c82050c0028e411e7207ac36386c31d423cd4b7e99ba91fb00147208f390eba1f4c3a685d733ee3a84471c1c3038a15144108d5c9157001472088ab11bf05ecb7448ab9cc6237c4558e8291bf07ac0028e41007a0474061819d04464ba47108f2900a23b4cd078397142122ae45581eb000a390401e875d0ebe1f543a6818f087e070c0e28215042e3ce42a28f1107b220847948d5d0772050ccb793c6918b0134a3d48ab83424c5a255c0051c8207640f08e830186388219dc11b25d109960b5839534320eb446288fc83f7046cb4b41eb9e763ce40028e410e9a07ec0f5882083f71d743a682650a8a37fc79d8f3903f63a0c31987d30c92001472086dd0dc635740a4833b04fa3aec3578ea1038a3c4417398d517910cee0028e4102923ce41328f3b2cf207ae0e281ea84cb3cec79c80051c82070c0f541fb800a390479c8f3b036e07ae3578ea081870134d0140118dbe1b84cac400f85ba0b9c1728ebb333a3b9a002c00500223bfc09782ab054e3b9cd128eba800b030c79a80111dfe05c40028e63021e07ac6ff8265026a220c00788bb03f509960088eff0dba1b8c1af836706ca3aec78882ff04f907ae0028e63021e011c0618f3500223bfc0b8812f006a1b7437180ef001e04d41af83671d766894b1d827d1dce3cf4b3082dd0f62118c19d400f821e011c79a80111dfe05c401a86df0dc221f4441888910be1334b3084d11e66131c2f08157072a66b4769400581863cd40088eff02e200d402781eb0956220c45580051c42011442c9357001e3aec1b39699026a3a0c0868265066f1b8c370803b31d5003e0618f35115600d40f580111dfe05c40028e21008a21649ab84ab1106013c37186e1007e003c1af8135021a04440188e83012a09966ff93512e69003e008812f344a3b9c0228eff02e200d436e86e3257258ec13e8ed31e7a0b7419b400581863cd445584ab110607ac02780111dfe05c401a86dd0dc6237c77380051d7600fcb3f8e83022204d41af8365257258ec13e8f111da63cf416e82ff347637fc9ab8334800b12ac44188df1dce030c79a88ab03d6013c0088eff02e200d41b39699026a3a0c002800f2cfe216401d88b71bfe0b8c13248df809e004477f8171025e689475d83672d3204d4741810d135e59fa455c0e101d203bc0798e211bfe3a84436c0932e5512ae0618f35117621b40fdc0f503f612ac773486d81863cd40f580111dfe05c401a885f00963ccc43684e709d21fea436c03501863cd40f580111dfe05c442f80451c42012c79986df0dc21314cdf856f1e6e1ac479d41eb899a13742689a271e6d030e008812f0faa07ac1c49a251dce3bfc23180c31d0604440088eff03d60d7c47181712e4507ae0088eff346607aa255c2931da507ae77380c31d0604440088eff02e207ac09a888511fe238c0088eff02e254e219ac08b01da029a0f5c0c31d06004477f88e302e204bc01a87d30faa1f3436e86df0dc61b841b383651d763c4401f9a2504f658ec872827d25720bfc77380831e7a0b747698dff01da0124b34886910ba5574d148f332c924f2a061c0111dfe030c75081eb06ca06ec78841eb8022) (ReplayFast.packedGroup 6 0x252675286c31d510eae3d6961283d74ebc97440d1800a01043ae87d30ebe1f543a686df0dc61b844a499bd09da66940c592a1075603440838b730c461fdc989859904925d140f580852c222acc1d881d3275e102401883db136e66aa4fac567257526de02687d30faa0924559820d025903463a699bd1b4e1d742a180ff031666943aa86df0c46034498985750ae21b4e10a8248875766f46d399a50eaa1d743a686df075603442a1862301fe4c4c2ba85710126085406b43ab8fe666f427699f916e666942de80410ebe1f5436e874d0dbe188cb0b873b340e669c14d82bd07120c2c36996fd07560834a7243ab875639c43568e6e875726dc1d58f070d5a3c221d5c755105a52e41d5883932d50eae1ca816b1c96382477b8ec506ce043c1d59694936f3b6c3568edc929300143fa87f92af638a435f8e2a8da738346f38e1b1c3238540b8977706ce03b4a6689f685d74d143fb41eb8dbe01340288e231c5e38ac70b870d15a103463a699bd1b4e1d742a196591c4e1b0c71540cd800a0334068800503d61b8436e9717334a1fd20f5c00501822ebc4db87d30bb21b7c2a492bb03d627d4020875d0dba1d3437084ed093e150c0dc87d30faa15243ae864f129204b43a6854301fe02940c580c10ebe1b7437186e1316e4f440e399b1006254341ec93c132de2ec4371806d0dba09ec3698217143613fc1da8e3b141e27e451e8a33145a1e843bb83e105d52ec62a49926975f152400284eb020e16625b7c425297128761ca952e9423059ca8f4a0f8dba27cc50e8a17141e3acc5084ab38b1a09224b1ce010aa638224a4c2111565188610b882e81a31b7c2a492bb1d4615342a98ea51d561b7437084eb093e145c5b98def2e6a21a4440974b0b7a1f4c0688e330bb20734aa296c71ca503464b18b7309d65d2c2de8041337a3a9c26980d11ca617b40b6862081a3050c0a380c1009e38fc9e340cd800a1b7436f86e1019a034475192bb09c6127c28b894916e6158c7548def1d56545c0fc8e53337e1aa475349498dbe4aec06087550eba3a942bb96232c51034600286dd0dc203442758b732e96127c28b89491c02545c0eb85bd020e2dbc732817d04912dbeb9a88691102569caa28e85036e390a4a4c4eb2e962dcc06080410dbe4c4c4a480530fa61f543e693c702861764cdf93ca92931f4c0db89478c4617622c6c19b342d034606080050eaa1d743e986dd0dbe1b842c69717128e034495d4947800a1634060875d0eaa15d436e86e109de127c3af87d50dc626dc9e88d871c8665440dc81c733623af49408f1507b22dba2c6c0c1136e302406087550eba1f4c3af87d50dba1b7c61785751e8e390c6da8da70a2e06e405e81c73362193c7428f1507b2251c2c68d97198e0fa45d849479b262ebc1f48cd68b1b00d426f80e9008a1c8c393858d1292251c0b3817310e239947a094f303ae07d45598f44985f1d543ae87d30dba1b7c95d95f30aee588c2ec4c0981821d543ae87d30dba1b7c79f92bb2be603462bb9623136e1762066c0c1000a37fc7108e41019a03444dbc1c31b0d034672080cd1ea613543ae84a70eaa03042ba86df01a23cb44db829333e63b5c18c8c0a936f3cb47a986dd0dbe3bac18b8c0918161c8c60640d19c8a1d743aa80c10aea1f5436f86e301a25e74cf989b71e06689475f838906ce31524dbc6df153204147228041136e13b47a48ed31b02170c6178eba9da71f4c2ec4ebbb35653b2068cf53008a03047759665055a034475d8f4902e63b4c749957f1cce043476cc20f28593b4e2e18f4a9d7706243ae86dd0e9a1b8427699a5093e16f42a18e9301fe666473340d19ea63c0c3d784631a2503363e986dd0dc213ac083974b093e145c066951703ae0344c2585d881a366f43fa40cd96e6011470584d501a237d407382ad019a3aec764c17d024608140ad4ebb89d65d2c2de8b731bd606dc6f48e9382ce63fa066c0e709d65d2c2de8b73008237b40668deb03da5acc43a8881111a3a4a066cded011e0ab407384d5020e0114060804f269e05f49e3810d023637a4abf81711bee4a6415d8df31be20c5412580cd2b222cf6463887881a32dcc70584eb2e9616f40608041167a37b40478e8301a2016c0658875110222347498deb009e4f1c4db811b1bee05c46f440d196e6381c083804101a20a4c6f9870d063237f4ce48ded1d06023c06087d30faa1f3436f8deb1d42382410b89eb2666060c9e54ea18c66398e2f99518967b2dcc25387550eba1f4c7319745040a082c104857b1c1220cc59e40d189d65d2c2de8b73018201046f68e83011e034443a8881111a3a4c6f5804f278e043408d81371bd13a0e08381f303da37f4ce48dea9cc713acba581071d41390625384ef1c82038c0738e6316e667e46fa4e418dba1b84277849f0a2e5c5c2538e4110d221d4b9a8e63020e2dcccfc8df51d060334067808f03ae37b4750c7d3049206dc0c585d89d070c54cd68df29cc71b7437084ef093e03047504e418dba1b84277849f0a2e129c02280c10eaa1d7472081d72a2e398c7414e93aa8a04546f4969b1d91390644086e10dba5c5c2de84a701821f4c3af874d0dc63a4c72080090112023c75d8b731bda06dc0dd85d91bd20c343f9813b32a238ea720c0c1094e390436e86e109de127c28b8045019a21cc9ab80a91d76))))) (q (q (q (ReplayFast.packedGroup 6 0x12224fac0e11d16076412080da936f60940a94241829a016c02f80050a9215a42b38b711e86055423580d1911e24bc25740ad81e23bcc0788c09341603cc77580e101261abc77b856901b5001600280ad01a209046048b7313f10906056824102de03446c98a2f1de65dcc5178005136e02b4cd285bd337a369c28b82411b2e381c5078e8b008227d4737804f2d8e59fc7ae81e91c5527d600289b7145e31547af8c2f1b2e381c12099a50b7a02b4ac081e509aa27d262aca2f000a26dc05699a50b7a66f46d385170482365c7038a0f1d161d343ae85431b2605bc06882390fe6585495886bb1eba5e14b638e2b03c239ba617c9b701a228bc7798d97185e31543f98f5e985f0a6c15682af055230bc77049f59b2e090400289b7337a369c28b99a50b7a02b44fa8a0f1c12588c70049f5815a00144db99bd1b2e335c445874d1b4e1d742a182410a2e66942de86df13ea373c087954503c2220cb22886b0bc25cd49898e009b9f00144db84ed1b9e3d14cdf8e709b9f588c73296c71d0936d67478e2f2f0a3d826cbc00516e602b451786cf1e95364e4548cd7800a26dccd285bd048202b443f8099337a369c28b8cd72a8a364c5b98d9711fa399c3628e6e9b2f02b474386c51d15364e4db80ad1c0e37b46f586af2d8e382266bd35710fe66440544c55853600144db99a505560a7c7858ecb33520144315930c93f3034405680f301e23baa4fac9b7000a1b7c51b89f513f23a1251bce232c4638b24fcc6df13ea5e147a240d181a200144db99bd1b4e145ccd285bd015a09045178e0701d631547a18a3713f23a2a62ac005136e0344703874d337a369c3ae85430a2e13b436f92bb13ea588ccdf85491c563d7473781f92a2d28de0568005136e03445178e0701d613b4cde8da733f23d7c120816f006a145c26a8a371c565cd443493572aba68ec1578edb33da3c1a51bc005136e13b406899f9145e3d7c7038241334a16f40568041009a0a4cb3f8edb2c1a39ba517c6c70159283e07589f981325334b834241800a26dccde80ad0d8e3922068c005136e66f40568b7318aa03440e0800516e626dccd285bd015a09046c986c50d7238ac7458f5d0132588c43e99c110e227e2120c0ad02de03440e08101000a2dcc4db99a50b7a13b4cde80410fa61f54026809305264ba4086812d030266fc0428a0f33820a6c16082412afe134426a8f52848302b40b78005136e66942de804d0082024c974810d026e221447f99110dc61b7417c8b7301e6090475f83671e05034608086e30dba0be40028b73136e13b40208cd701a264449a2875d0eaa014c2ba80510086013c056894902de00144db99bd0faa0e2c36f99c11b2e3afc78c8e271cce0da40f0951f146e12b45174d97800a26dccd285bd015a1b142688ec31cde3b6c14e8e9281a302b466b816f000a26dccde86e30dba0be406899a50b7a38ec09e8883110a23fc1208d930d8a1ae47618f071eba0a9cb118f430096134442f4d93815a00145b986c71e95361e26a885e848304040028b73136e02b402e80f3129209047a58f0301260a4c1d486af1dae0e3c7a88f2d2c4603326c0cf0308ae3c6266bc005136e66f45b980ad18ab39243628e44985f1d7c36e874d0dc63ac4ce9960e976303ecb574baf822255fa568c2c326190cee027833a94671f8cc4749f983b65ae24dbc0ad000a26dc5b99620936f26dc00284ef015a67e44fc8ef10d823bca4fcc9b7000a13bc3a686dd0dc2127c3ae85430fa65c5c2ec8143028e01045688005136e13bc36e86e1093e1f4cb8b94552c761d343ae8543176227e405699f91812145c36f963f14664c4c5d78e6b1d820b8c0579357115267847828461256207840ec81e3335238a474496af1e5d2ec636e86df05361cea5d7cbaf05c61b047614bafac824b042698bb093f32ebc05649b7800a01043e989f909d62dccba585d9028e050c56889b697631b047a14ad18dc21b8c02780311c7e056c0af93c701aa089cbaa49b7800a27e4275974b0fa61764a2a86dd0dc2127c5b980410ebe1b8c5d880c1136e09f487299a1276126de05686df000a13acb1f931315a228ccb208b73175e00145b989b7015a039436e86e109d6127c28b86df0dc65cd4434885d0536373a5d8c00513f213acba587d30bb2050c0a380ad000a2dcc27586df2c7e4c4c5688baf143602b407580330dbe0014275963f2626590436e86e1093e145c5b980410dc6013407e8031010a021c14d8bb0981303c40758df4976328cc42c935701522ebe70286c11c0d2b46cfa8f4109c23d1a519c17702d239aa50dce290d8238aa507c04b00923b524fcd621015926de01b80331be12526079967a81a300d401b8e34819b1d543ae965901ae08ac2b840ad819a00140688e13009a25242758b7301fa3aa44db80ad13f2283c020875f0e9a58443fb4a0f8dba1b8c13c82bb0fed02b64a489b709d62dcc7488a0f015a6754c8887f6815b66f471986dd0dc2127c28b974b0b7a37bc0208a1b110621ac45d80af015a03b40058e9529ba644474c4a1b9c660134aa28e532cfe0732507c9f91d5126de75489b713f31afc75349f785864a9a1c1c3832c7526de5b984eb33f226dc6f78e9501da1b74370849f0a2e5d2c2de99bd0fe638cc74c8171015e21a4440813d06be58ecb0549b78dba1b8c16e995133a9) (ReplayFast.packedGroup 6 0x1b7c6f68153007a05ec0ee8dfb07b2331c1dc8dfd044a5bb4bc886131c124d1c0ef82b9169e08e63748df083bb04fc07580ad01ca379c1498df32cba277c70582411c021c3400286dd0dbe667c6f886e903ba08945a7823d1a7507766f687550ebe1f5436e86df03b9054e075813f1bda02b40728de7052637ccb2e89df1c160904700870d01c200143aa875f0faa1b7436f8153333e37c4374823916e207766fe83db03ba331c5a7822710662dbc6584239827e03ac05680e51bce0a4c6f98df104960014b2e89df1c161ba46f4811104823804386846b00aa017c01c86dd0dbe009404382391bfa0774009884b169e24cc44c82272d6212cc0cc867d1c1108e600289df1c1637c43748de90faa1b741129791285a38246fb838903be0d9c57e41538472072a09fc0ad01e6016c070800508fe1d7c3ea86dd0dc600ec17c81531292528475f804d01260a4c78c92e91dae04341d486e91ea6124445a8e8707b204fc19d8b7107a60e2c7228f2d110a0da422383b903ba23fc57b9673044e3c0c3f98f58916b1b8c36e82f91d7e001423f875d0e9a5814722936905ba14f405f413f81e6054c05680050dc61b7417c8ebf07521ba47a982c11292013401d809325d203843e987d5025a04fc04284f52c410336160809300761f4c36f86e101ae03341159715251e061c30a449181e6054c00286e3015a1b7417c8ebf12920a4c76b804d0076024c974810d08fe528402d80e10ebe1f5445a88bb11060f4c73388f91e5a5abc06b80db323e0f6421c43d39e3200ec50743a981e61b8c05686dd05f2054c75f894905263b5c026803b01264ba4086800508fe528478c805b0ebe1f541d48f2d07a6124445a88bb110623e47338a0f8676546c72248f980b603841cb95888923092c02e80e10dba5a3c13382dd07e20f9405f881f19d90ea605683a9057e03cc37186dd05f2054c75f894905263b5c125804d0076024c974810d00b6017407087d30faa2dc45b496af01ae0334733812d05ba075c11592a704ce3d4427388b51e9222242f581548753054c07980ad12920a4c76b800508fe528478c86e30dba0be475f805b00ba1f5436f8f031b020e141b18c6d2d1e22dc47c83a9050e2f6a0a9c153015a0cde4ef87f482a703940a983371c46001405689df1c5e1b8c36e82f91c2a1ba401d80e10dbe13c42488e0f0526385c3868ac5268a386c1ca8cb0892313c4248800501ca054c19b8e2308d602b44ef8e2f0dc61b7417c8e150dd200ec070804f030202141598e170e1a23f44929771305d23f602f805d12e21cb2248c00501ca054c19b8e2308d602b44ef8e2f0dc61b7417c8e150dd200ec02f80e10eaa1d742a4857b0922013c47e84f12d8606042de8085091a0acc48e8e1712525ac247ec0e502a6286a248c54901ca388c00280ad13be38bc37487d30dba1b7c3718e0f092213c471486170bda3704386979d1c2d12460728e0f000a02b44ef8e2f0dd21b7436f84911c5258fc2f68dc10e1a0a4c70b449181ca383c00286e9015a017407086dd0dbe0a4c70b96b10e1a24c456288c7268a548c70d40d180b6017c0684337800a02b44ef80e502a638bc37186dd05f2385437480e100a6004427289f50ac60cdc072815309ca27d42b18e2d337e1ad471443379c5a00ec11c87d30dba383c30a81e5268a386c1498e17072a2c2c117819b066d054e0a982418ace27d20a9c74d015a054c0e08821000a11fc02696050fa617743ae97850c9223f40c7803b01264ba4086829313be1b8c36e82f901ca016c36f861b141e15245b98241092238c47258e351c6e390c374870d0be63702120ce6f1eba0794120449180b6017c00286dd0b8e04dc43e88831252248c5f28da51b5e19742484be5800a11fccd796b11d5d2dce7398ec71b6a39347938f4703ca17cc517c3692a3d283e056804d0076024c974819b2631054e04980e102a6036a4fac6df0dc25d4a0a9c153009a00ec04992e9021a02b44ef86e30dba0be407087550a9215a42b389f5141e39cc5b8883334263cc2507c6e3015a1b7417c809302a615242b4856701c2283c14980050eaa1d7c3ea86df1cf239dc7288e852d62092c5b8870d126220cc1ed8e81198e231ca5c84292b21283e37180ad0dba0be44ef8093009a00ec974810d02a615242b4856713ea1f543e99839052603845178a0f16e3089406b4a2f800a1b7436f8e551cae1ba4b288dc8941f1b8c05686dd05f2277c049804d00764ba408681530a9215a42b389f50faa1f4cc1c87550ebe20cc1ed94b9141e20947954a0f809a00ec04992e9021a02b414986e30dba0be402a8a0f104a3b42507c00508d61b7c38696b1198e24ac5078eb9085210945f24a0f800a00e436e86df04961ba442381951b9127d63ea87d3307202b4149805501c2001401c875f0dba1b7c76e8ec51d1a39c47a28f610496561c23586e90e1a5ac45a78dc91256089442383db032a33a24efc4f333f1054e0a981d703b20794a8985691d19054e0568093009a00ec974810d13ea0a4c02d805f01c2001406d85490ad2159c0a98edd1daa11ac2f980d181a205520a9c7d30faa0534096810d015a016c0708a0f2c8a054c4ef83952e5e0afc78485f31e01283e056805f111e24bc50786af1e89283e0a6800508d612bcb5885f313be3d8427899f893f311ac2574489801a)) (q (ReplayFast.packedGroup 6 0x1b7417c87d3000a11fc2ed81dd0022277c09f8e491c6a595472685c11b3d04fe002847f0dba171409f8f471e2a3af4cd79662827f043c09f4337815a016c0028ea71c66384c73a85c5021e03a4d0281371d4a21f40ee801111125a6c751423d8dc61b7417c87d3000a11fc2ed80ad0faa06e40e08ea71c663a447098e9d0716171411cc36901d2317475289df2c8d07ae00a803b01c21f4c3ea804d02a604b42c6943481a302b40688e951d4e38cc07380f5021e384c75282411d4604fe2f6813e81a300543ae87d30faa06e4cd8864f025a054c06882391c5217b40f542398bc203a40738eeb1de200442f68ee881a308e40f580e901ce3bac0ee80d083d7386471181eb2cc908e63e984a70c2e03440738e0d021e04fc714415380761b8c37088c4827f017c00285c512c103463e9800508fe176ccd98ef31b46195c6ce4015800a11fc3e980d101da00540a981dd002208e47748e5b1de217b42eb800508fe1d743a68545027e3bca11cc153002a0cda0eec7d303ba185a0a9c01501a203b407180ef015a03847528e271dd61fe41498ed71e92399c3aa87d30ebe1f540c499e504923cb410a8207072e3d4430a883307b617ac6448c7d082652e200ac0d101da038c07780ad01c21f540a98ea51c4e3bac0c5804d002a08e4273823d057e4d149538249007e4a141a18401076908f611c84e701a203bc0a980ed1dd667e43fb4239802a034407180ef02a6389c0568ea5031603b477587550eba15c410a9332802b054c06880ef01da3bac0718e2705263b5c02680ad1d4a062c73380e10eaa1f4c3ea86df002a01dc27a84e71ea667cc11c99e504922acc796821530720e5c7a8861b105a36ac656423981a203bc0768eeb05263b5c733800508fe1d743a685410dba1b7c781839519623264374848733b63294b338149344900561498ed7009a062c73380050dba1b7c37084c5002a4d140428f0305720b041ca8ebf1ea667cc3748cb082a7038427881530b31005600a80da82a7001411c80d101da038c70c82411dd2396c0a9818b09e21f4c2a485690c363bdc31685f30b7a5a9c2908ef284730384d0889df0fed054e27880d101da038c05680e1000a11fc36e86df1c263a54026824113be0a4ccf887f7268a00fcb238ac2827f14842e08d5a81a3034470080ad1bde04fc0a99623042a379c0748e0303d700440eec4e52c7d054e09f81d701a238040298deb015a37bc07080050eaa1d743e986df0dc61b840ee85e10c2a054c2738de9098a26e444888bd0472379c2bb80e71bea277c70581eb33565e7403a803f1be637c4bc482dd067907ae704875503d508e670480ad1bde1d5410981ebb42a37f20eece090faa1f3436f8011279a380c27386b11c09054e0568def000a11fc3e987d502a606dcc1c88ab1c0d054e36f80d11c021b843e9861509ce13140568def027e014c01e875f036e050c0f5413f81a238040298deb015a37bc02d800508fe1d743e986df0dc204fc01e81b71c0e193c6f688ab0bae050cb1184e725d2382426380870c6607c4c62413f81a2380436f86e1027e38240a9801103ba132a0a9c7d3000a11fc0688e01027e3824b1185db32f637a40a98dea83bb15bc70180e91bcd054e2f0810f015a37bc02d800508fe1d743ea874d2a8a21f4444815502a637b40dd85451c0e20846ae81a50352497cc58415381c207b46f3856f01b904fe0688e011bd602b46f7805f01c21f4c333813f3096185209fcde9021e001423f87d50f9a1b7c9e684e732f638142f5896081a337ac00287d3094e11ac09f8de9021e054c33385f30c36077411c823d1bce07e42a980d0847b02b4aef8dee847307742f98667000a11ac3e987d51bda60e40f880d10cd62d1a0eec5f30cce001423584a7015a37bc3aa81d701a2258c6f38213106619dca5c4153827e02b46f78e0902a6379c10a81dd1c0603d46fa82931be608e46f48deb000a11fc3e987d50312062cd128df732f6176c6f8838906ce309a11cc0ad1bde038412441dd9c1202b46f781531bce0854070967482a704fc6f4800508d637ac0568def00be038423f875d0fa61d3407480e71c0637d44ef8e0b02a617742a28e0703ba1ba46f8999d333e49ac1248d5d0342074a0eec0050b8e123448988872a89054e4ef8189346904fe6f580e1000a11fc3ae874d027e17cc2f68e091c0a054c6f380e91c0613c42a2859a82a702b46f7818301c21b4a09fc13f1c061b0c703413f815a37bc002846b1bd6016c02f813f1bce039c6fa89df1c1606dc6f681151d060554447892f09661c341498df2827f02b46f7800508d6129c6f580e10fa61f540618ded022a04fc068854902a6382430d9839000a11fc3ae87d30e9a151470396d90c6638142eb85c11b39054e026803d0fa608542cc99a709e2185c350413f818637b40eb81f12cea3822056c05f01c2001407580e5015a04fcb2e8de713be0a4c7058df304823804235870d02a637ac0ee8ded022a076411c84b30af2591211cc2411c0217cc2f68e091c0a15a4b6a41dd800a0904700846b01865e146f48e0903ca17ccb8f89b882a703ac09f80ad2cba277c70580e51bce0a4c6f982411c021c340ee804d2cfe054a0eec0050dba1b7c01f82391585054e09f80eb015a03946f382931be659744ef8e0b04823804386804d000a1f4c3af87d50dba) (q (ReplayFast.packedGroup 6 0x5c042934505821fda175c017021249dc1754a1b838a06fc1164a15802e013c9b64a0981d215340674a03872259da32dc7dd0cb64b0cbe749fda8c24fdcbf2490bac3a151247fc0390a3a135ca1944ab8e961d6c18743fd9fb60c6488a43f9a002475418c919e80eb1f7c03a407787ce52a400d89070f5e62e203ac3e7316500fe3b28540802f00fc538883d002d01c63d3882e8083079c0fb908a802f00fc00b8a78807f210400b884315ad00f62059336807756f41319a00802f01c400b80411455005e00b83fd10421d2c417882d007a00fc937803b140501c60388077002e20843c2859b00ea1e1c1a08041308e00fc50a8a6b14e227f452c82630656286a020c07100ea0d1400b8071007600fc02080770956287c4859743108623fc1fc8821149e1e141f0859b15123e24b9091c2940710dc11182170395242ec238843158d23fe4218a388957005c01d803f060e210c5014017880a005a039c34d0322168c32a86d280370b2cca9401787fe005a00cc7e32935005e1fe984700ea01dc9d58017086e5d3a00bc3fd00ea01cc1da87f92756006400b835d308e01dcc8f873b07fa201c00c801b00ee1b7c3d194272bd24aac26143fd94620ff4c438a4087fb28c453f8a3109562ab447f8abd27be2a44020803d2d122ac4a02896f265625ac467984715922894b5095e314aa0ff450444ab9462611c5648a25007e16f42558abd12162a4451b865f153e290453f8ab714aa0ff450499cf04c60ca48b84ab79462611c56485bd09562af44858a37153e29045128a7f064649ac5044a9f94622894020987107f2282453f99cf0872320419491ce895728c425593df152112ae2d08a310ca6611c56487e10eea121c27d8ab7280612ac39094010d62570a255ca310ca613ecc238ac9156e26d45588aa5153e16843f094af0fea18742559400956f121c2d086530fc225ac4b49371129e4d94559d4210b912a96c3f92c530812a5e14392d4946f28c45488487155928c641d8a3089971ddc2654a31907229c2517c4ff25a2610250dc58722d9283e28f91d693eb0d2c47c49e98cb61f743bc92c3133d258e2a9951692c31f849674949808e3a4a48ac7eb24e9242e3c2803b0082141c2a248ff8b5600f402085dc8bb7176c2a248f98daa4d72462c5a327ea518a31fc7790c7d22d628e973491571f5c2ee46d3abfe18f2344c5bb270d1a063c4830a8bb7140c2cc43f987f22452274c6531215139604480e3001e644a265c6d5132e23248d044c78fc25002255cadd0e462b4a248c2e31f650fa6a5683e531250f4e243925287530ea43428689152d0ea64f3868113d10d0e15b84e90e2e1cea19bc4e331b50a4e19c88e1125a1cba144d4dd04835494b4c423d83e65a1211cc1eb180210445f841eb8856077620f8bea82a707340e78305017d04fe9a99427099103460ec81692a5903363f7954c802b1dd4aed4011815a001423f87d30faa1b7437180150022394c0e181b9038e39bc71885dd025a39842e381531c1e039c0668e5b1ce60be472a92810dd2598a066c01101d2039c73389df1cb5004600a80ad01c2001423f875d0ebe1f5436e874d0dc603440e181bd039239d475488211d3a0f6409f82f900223a9429e80e90a36384c55b8cd31ae60ee4b2380cd1d3d0046056801501a2070c37186dd027e0be40de8e7503923a743a688211d52001423f89df2c8e07747099a05011e004440a86dd0dbe1b8c6eb979d33e10046056805b002227d42b185e12a563aaa0eec6e30dba0be4002847f0386277cb2387d5037a1d7c0e483d91d3a1d3441086df0526054c12099f10282331c63683e71bad04fe00a80d1037a02b40e181c90fa61d743278e9501ce384c0a98143028204fcb2d963b0fed04fe3a688211d521d7c1848e9133ae2ee2068c015007602b402d805f000a11fc3e980d1037207047198ea90bba043c2e3813710fa24a409f8e9501ce03d47098ea5009a0904bc2858d1d463aaca89846b0be60a2209fc0ad1d3a38cc00a800508fe1f5436e86e305f207ac748838b0472384a068c0d1002a02b4002847f0fa61f5436e86e3025a054c09f8e131cea03a40739a051d4a3a5427882f913be591c070801500760a4c0568e33000a11fc3e986dd1d5217742e38aa52a5e4d14b0f413f8fa61f5409680d1002a00ec02d800508fe1d7436e86e30316071ccd885dd0c9e04fc07480e703ba13c431685e1047a0be44ef829325020cdc7248e8b1e423b0c0f68a2e866f001423f87d30bba1b7c2558d5d0a2e14b497480532d06014c002810f0b8e558c5188f1506d23af211ec0051cf63bcc71c811503da171ca98413f8faa1d7c0e383d90fa61d74327800508fe1774cd8818b02a6016c36e86e31c1a38ac708810f0b8e04fc17c8e192cca13c46ae862d0a2e1784ab19687146d04fe00281531c56171c0e38e1f336200ec3ea86e30dc24a041a18e1481a3005401d800508fe1d743e9875f0faa1b7437186e10bb6034417c81eb047a04b419b81c733624a0432783d9027e38a47068e2b1c3e38542e2834386d228c46188c5b18c200c41f4865d016602d45d0413f8faa005406881eb047a0cdc0e387d30dc61b7417c92813362001423f85db01d207744ef813f1eb6391c7608f1d1eae1ba41b4963c83bb1f4c3ae864f000a11fc3a6853d1aba3d2a09fc6e3002a) (ReplayFast.packedGroup 6 0x14926c0c83d14dd2b3e15d83b495971dcc7178d808ddf1dac3774ac1823e5f4a4e3c7ff0b42271c9c74a35806e00d41f398908ddf00dc01c87230ddd14962c3852494032b2c567881d15962b3c5008405146928065658acf14021f8c5604a0187ba2b2c5678037006a28041b7834d07fe331a500cacb159e23ac9b88ac115962b3c01c9253080e280271ad88d24a52b069ee8ac09c6757049294e3186de4e441764e2fa6de38ba565c83d159538be01b80390fb61bc2613c317184d38b61ca94e09c5303c422780d09c4f05fc10798e885330a5c14c8083005e1312712c7ed095a1e6433e84ff0b464d0c2aa4017802e66822c6c0170b190cee00b833a9c47005c9a341ad802e06b2710c0172eb1387e00b99cc9c37005ccd34e19802e60da122c0170489385e00b972c9c2b005cc824e13802e510a708c0173169383e00b931a8c1f005c3074e0d802e611216cc01705b1382e00b929a9c13005c9304e05802e4d3a4acc01712b1380600b95e49bff005c99e4dfd802e4d126fbc017255137ce00b943e9be3005cafc4ded802e49da6f5c0172c2137a600b95b29bcf005cada4dcf802e51f26e4c0172791370600b93109b6b005c9e54db1802e4f1a6d7c01726a9266600b89989b57005c9764da7802e4bfa6d2c01725d1368e00b923e9b3f005c94c4031802e00c2042c0170109283e6cf8a0f23c614748ec4a0f8a42283a6cfcf911f1a146c7c54d9d8a3a3dda6cbc18b0ff1028605085149b271f4cc6580049b031f6c9b149d58daa1f8c1a589b087eb005c1fa99cd06a620344ea87d89ae71e8c14a4d5b802e13c49964cef810614dcb5a82730949240e211890299d3145cbdd4cd78cea64e22adc6790ab5034608a80d080eb0d3403a426585420992658c3e7264932b63eb92ac913b109c44e4ca5806e4d2a16fc73f05bd326e2f0991c9933200cca24c818ca652c2548c7dd328528ce3bb8a32886766f454841eb886607aa1f4c2c907d131f61f2999698f71f7ccda43ab8afa0eaa58ec419163931b607c99e488ef1d6423b4c618fc264fa62dc7991c49315633f946298631084c504ab987ca2ae2617c7752fb523fe0b388fe953f03f454f49f9899e27e2613c0e52ed912ee2d984ba9813038cc894be5840e577a5edc68d32e12e8640493ac96e7200ca404b718f025ffa5b7c75931512da63c7939a95c75d2c88f4add869a637255fc7e327052ae63f1964a954f200cc1547a990061ea2550d81f302528fe3ae9762947b13cc9484a0d80725b42502c01709ea0b049aa48ff821e04d2001c51d000e21a40548003001a23fa257c1f902ce043c2f984af2cad27be4f78b2d0cf2345a4f7c67b0cee2c824eac0172f560fd40a481a724de09b497f40b7802e126c2d792ff25da02dc2a249c18fd632420d8c01703624c5a1d4c04d00a60ea42b9866713e22a844ea86a30a1a15d43ad87a5147e27bc5108ddf086627044e99257106e2b6c410923d2f3e101c5288a3d2b7a28124f7c83915412756550804d00a60ea44f889d5106e4cd44f749d593aa0ea45508ab9157e497c026805313e228345538adc941b497c00f801d036a497c5068add906e2aea55cc9d5157e0ea492f8aa1009a014c4f8801f003a2b740da8ab9141b01ac034801f2f3e2084124814b141a073256ec3a913aa2afc550804d00a627c45538add106e2aa452487eb282e288a56ec83715192ae641b8adc954f0ffc4104a9583b63f324eacabf13a928fe41c89ec93ab2a541d48053009a140c2ba87a50eb627c42a1853d24be2a8440085730cce008c03784a110722ae44f68a211bbe2a9c2d084330dae1f9c4e0883713aa274c4b392572932493c0c78a51009a013c9f88a3f038e0ffc874823f14f528fe40d83d9193628fa54ac3a924be2a545518abf8b522afa551caa30cae194c5544aa39546198455d49478b52251a550cadf144e2a560268053075227c499a4a27907a2b8a506c069003a101c05f49f18e961d442ba43a980d201b45b489f115420ea454a857f16de2b8c56f93350f0e0d040268787141a289c19597de96df2da455083a9152a15fc4f8804d0cc6405c0638a2687532da41d485072ea22dbc571883d15bd2dbe3c2881f038260ea5b4c839169f20ec53a4b4d8cbe121c9104b4783ce07dc8494b0b8efe5e7a57ec41d18f52b7641c8ada957f014c02786230c2d279e80b81e121a91af635e915a875301ac03482490d4a2afc1d48afd15ba279a57ec04d009e2bf491886cf2fcd2afe55f8aa10cd62b7656e8afd8d8e1b0c8ad4add80a601349154ad7933e57149b24ad3a80a4fdc9fd4ac9871e112c5f0428984960a22563c60728b92b162a2854309d65bd219ac2e506692b0e33b866b169924be00b8cee90ef07640aa431182e20c4495844af90ee24bc065800d095d2af623584cf09192ade01980ef10b52ac615d83812baa55da556c03301c6213a54fc56701b12a462ea818709da18b43f9811f2d9655dc2d99732930b16a49b9470f8e1e26142aa4a8989ae137c90e4a7f806a00cc7b54a798e425ff2538c317062a46ba535cffd1fe20c4c8074a598ee20b1c19582e894ab541c6544a4f87ca36c4131877719520d349639957182529063f183e505920fa49c18449311128e63c482d5016e0c2a51bc17f31d128c610d942e945705b40aa4a25860e0c34128827a943f)))) (q (q (ReplayFast.packedGroup 6 0x3c2e0a4910d03a6041c0c495b128aa177c3eb85af0b5213ac785838b1b3e16649fe853505765b24b718085009a008413c9307061a06d41059778906b2d9441a97ca93e70cc419689f2a21b041c0c48149221a13c42cd961927fa02f42ee87d70716543415d80212e3944360a494550bbe1f5c2d684eb0a6e0e2c24f82bb28ea438eb71973ca0df1fdc0a481d50206438c278818d20de166c3eb93fd017a0e2ca8682bb00420212871c14903aa073c04a94550bbe1f5c2d684eb0a6e5cf4a4a849e9b0f012c6c350d18292364c404812b0b5626f40d4992b0b2616640348dc0a19f03f478550818246057a7dfc1e31f7d41be0a481d52c32177281cc6af21013fc6081859a9fcb086c9814f019e0220b27e8c61102c53eb63d98fac9f3b0524720971d28a93e2e41e8c929f131ecc83c4f7f82fa03e4d214f7b94ee30027bbc1712a8e04f27b9c869110204ea7b0c1712b2a04f27aed043129242627adcdab1bcd36464dc94df2a892d0e3378d9095872b0c5a14f598a9a5ae443d89f89ea30dec3ec4f49809201147ec4f459ef60a847bf4a69811229a27a0c7670c8e5fca79ec35b19593cee01797c280130c540044f398426538a79bc2e71fc93cd679a8bb30afe2ea26cbd4ed1b2e092279ac8430b0e2e32799d6ff324d3cc6681857f1a253cbec9180a69e5b05c4abf4f2ba66a20743a5882f0c42503a794c1ed2a5d12be2a984ae8c4318844164f1d88fa37fa757c6531d5d3c5632a94829e23124c018455d850e1a1c256855c9e1713ac2cd47378fee1cdc39c80849e1311f40184f059086360a49ec5a3127a4ef2781d427266e3c0611184369dff332c4d08c92925f0624083892e9def1b743c187668abb031c3d0931526be23cc3a3855c9c47013471144af81c612ba778c4ed2d9a1f64aa88d809dd313b40c692ab2e7d3b9e3ae87550ae93b862a6972910f612c209cc17106ce04e276fc6f72ebe5b0276ec6f72d9a1f642d48e2e90df133c235854d015612c4499886e9daf062c3164ed5a7aa0adc5f04ed38dba1bfcbe1802b04a653ea768cfd121c607848414ecb84c646849bf94969d7746048fc836720dd26c636b87ed0c3e167c25689b112ae4b22553caa7120d2d760138eba96b72d6c5ae4ec784ae0a520a6c14d21d207640f08fd69d8b3f7c88e8315225135d685790cd218e40ac078804b099e2eba5c5cd7d180e2eb462998951ae9206640c87512dfd2d765ae8b8a9d8303ec0424ebf8b26042a75ed5dd046e08c407c80849d7700941ae4eb984c6121c8c14eb38f4a3a02757c66f03226144a4f4e8580a20adc04240cd8696033224ece772f9212747424eab8fc249b4bee4ea784a609f201dc34d07ca00ea655ccab03691a2601386889c6761fc2438e329d470b24c564c0b8f2a1e4c3c78c0a9d3f5a2419b898498e31f843f28c708ddb1f843764e998fe26422749cc33084a30a24bdc01912f6494a747c2e71d1b1ba45cb4e89a976333e2c38585199d3a1e74387b30f5e440a743d0ef0f5a43d25f8c2e31f392de63d791e496cf318c5df8a4f19bd2d765ae842f16f12d6e5ad8b6695db2bb490786bb227d2bb635b86cf228507765f881dd15d92bd62128af49d0b094c37f4e838eee508a740c73331f52e8e5cf8ba7248a2e8a73dc2a7120139e6899910d06ce40e273bc02d005e0d7259dc6770cda19ec59d4e7581b608ba5c1c08300fe18b2132c24b04c92d9e5c1842116cd2d6e214842516b539ce2888513006139c61aa82789cd709643b349d1850e1e6c21682cb06a24f3c4e84bcd8fe20a1c25685f725a92e5e5e68b969ccf0d341ef83ba979b210c5e64e658fb2175c23f80049cb701e41da4e579ee607847b241b38f3606ca72acbd30b0e2eb2729c291056a5ce2728c5a109f6121ca4b99311ca225f4358893b0a45394624393ff292d393699b94190fed392e04094509c8f0af416183889c8b108403a4e43869a23e271fce3f1c82369c0ce80b303a53906c6685d89c7f0914c1f80849c730ffc40d4e3785a25d32717c4ef1b0311d42504d61857e0aec1834be1870a0d541484afd8a6e127253ec0e32cd129de57e8be1084a2faa534d70b0a3a55d2533c11503da0662531cb61173e031c5734a6194c20cc41958bf294c3340c1948c0493831b743ec49b7938219b4c31400b806a05bc078884e80130a7cab788750192002400589b694bb061c2ea970c94af181c525c2112f6d28d610b9332819f153c0674a2988525362500c7330fed276641d8d209383276441d866d10722ff44e094d890531e5c4144613866e3584c248612877f0efcc0149fb8292251a4eec80331f9234686886c1219d1bbe02680f713ed149e01582768a4b0e54068443f94022774531843f0a4a360453b452594de4f7c52b85250ddd10fe500852714ee195c3308a6714c216c492f8623128e61d42eb92bb087d149e29386efa7ba29a2293ca6f006600dc01c876b0dde25f44bf893b11a24cd440e87870f0a0f744fd8a5705da161c3a3852693bb38bc5348e3713ba1bbc53749dd94ba295c4ee8039000a25fc47693df14ee1f6c32b866114ce298497785ab2b5e06940d48a4b146a28a46e089bc94bb195432f8a6714c216ac537872332e6297441c992b14f938de5348e3714ae29bc292c6ef2b82149271bcd8127be29da717cd8127ba29da292c0330072) (q (ReplayFast.packedGroup 6 0x18ac27a8f69080a05246c98739067e473c7c18809010a125c2ee87d70b5a16bc1c486f504e200c47ad80b1039a027c04d87a71d7d125e404862b320605244a38d930b9e125caa883551ee63704c788e191be21a827b9cdff0e6e02c47b94f6982920e3492387d706aa177437b9950812f25743d1809700613d8682783191f7902be19380af1ed20b0c3f98f611f6b10040a494550bbe1f5c2d685af09de0e2ca4a96c10e7602f498287890eb660a46f44b63b2fe0cc41968b629f670a0441e88431a6e341432a8d2d165634dc6498d05199613ec98f946b11ea25ba7d2c83d108634dc6828655330d3b7e0ea838b01763b7a7d0c10321c53da67b487d7248e10047b04f97810a3e0e4218f828bb7176c2cd4097812e027c0e64f69b10e3da42008d749c333ccc35084731c313e1e3a787610a853de6107861a9b831e9cc8f94b4816b0d541ab81491b8202d401481cd1be206744ff4b6194c22d841968b8c9ee706740e64f71a07a40ac0f08fc09ed7161c2c28b9e9ed302bc3fc84f53206621c1938149071a0af47b48f6128f21cec7ae8245086e39348e74f5d8292008cc14875b260a63424ffc4371eb927ce4f98a17065627fa7b4c7f9015e05241c682bd09ea640cc438f6128f21cec7b481cb1e06473a7b4c0af0ff213d40a4838d057a3d84a3c873b0c56491c1aa98870172385cbd191ce9ec3621c6ba4f5d905e4a5cc784f55a0c63e5c801918121713d4e22e93c49e1720f45954d75907a2d9253ecfb9205e07848114a6594da296c532997314bd28360738fde92232524849908702de35d2487c90f171a16045c7490f86562984486c58117e902d61ab87d7016a3702297c3951ec10fce29b96c0815f0c9c0a485bd0fee02bc4868e8707e61ebc1af8fad1f1203b4088813b110621acb34833505c614bc1be87b324210fce3d78a0d038e02bc48683271d0e1fdc0a4835f0b7a3e24088813b10fa220c44288711222243c3d980352466484486c881508ba059c1f9833314f9243e3d9835f0b7a05240578f89121a0c9c7438111027622144888a0d038e48cc908881508ba0fcc199890e9d1b6164935881b017e009c13c4ca580a6138c0424a7d808e03fc0c4832f05c2217c8c684cd0576367cb5491b5009a5adc80d490f809e02bc50681c724220d7c2de814920f224348818111027621f44388f551ea61fdc0c4832b05c2463415d8e271f3a486c2d785a9047a0574106901a921b28340578149037606e43d7835f0b7a3eb47c487b301da4844919881508ba0b941f9890d121e2204435953d027528c67ba82e521792836057915d11771ebc3d986c7246520d67ea81e1210d209615d838a8a5f1ecc8c6449184426482135c051230502be2488107015e13c42cc87f71e1653b42028401323e20d2057cf0b092206ec0e381070fee06241be81490b7a51542ef85ad0b5e16a4275815f1b3e5b243d78107031213ac6cf835f0a5e09ac05780e701da3da2135c1070312013474640af941a220c45d887d10e202bc28b8825093e0a94372826b2d1e0b8c7c34a0d827a23fc0b990dc815f21f4441887110d6209405782a51ef102be17180ae904b3fa484f90ed2d6e459a297d02d20fa3dc4826905120e605b407682e309a63292248c7f71e160df40a4835f0b7a12448e18f5d141a3d740a487f71e16101429787f50922470c1be835f0b7a3dcc3d78a7d14625b1cb51914922ca2094a734f5d82921fdc78587f5031a13c4248837d0b7a040cb0c8f6b1b3e177488385ad0b5254d41d8914f1c461ebc7ae449186be3e843fb8f0b080a0df43d78467107a1b1cc64849123293e863fb8f0b080a1fd40c684f102060ec404284671f0720f453d4f73831a0ec47114f6b809e063427881031d1b0ec40424a7da1d6444c7c18fe302220b8c7b98a7c9c9f01147e44ac585c63a32506c7af1f0603b484c48d181ce03b47b1400f801e5bda297c7f71e160dc41be814906be16f42c985170a5e13c42cc80e10206073456288d122a616f41af816f027a21fc454888310d603846c987af128e26f47d086bb0d8e48e2468ca0d11a2470a562c18d158928364a3847891a303846c985bd0f5e40b47279073209a23440b482a5141a3ba48384ac5928e4202468d03920fd14be2c985170fee3c2c1be814906be16f4ad894550bbe16bc2d484eb2c3214bc29a93d30b320734562807901c2057c7b588d1223e426409e90911105234601a816f027a220c43f886b11523ecc1568d8711a2252427087291f4a5b3c8c24fb39f4240741218331015e3ecc3578fb49f431a840eb822304860cc422780af1f413dae0a487f728aa16bc2d4807902be03841be919f2062409481f8f6b20860aa4171804709c205b4960519f82921ebc83f86c120f9454e3d79099a22642647c182a505c654dc4a45091a23e00d41568d8722a6467c8484faf862e13927d3c25b1b4d11e69e984c308f217727bccfaf1f4e3de42698948a43b2e5c198832b17f5473ea7494e6a3871ebc821519f89c225228c0c0891e5d40768709181203943860f481e121c1460e6ff8031049e0e2a8c0c6b52041447e0b981672129032ecfe80caa05307840f39028a0df5eb40598da69ebb3f8c0738f5c9e171fdc193814920de621c8868f0b020e13c42cc81d3064e166ca76820904165a8c0c482070762385cbbc93051069) (ReplayFast.packedGroup 6 0xe5426b82a1326904f672b813d1106248c244911d212644dc150852e9247423c89a911b021e0e5415095968913248c43584d72e6212247a24e5782e205bc0b3908c9c7f395c7be4a0389ae12324b1ca0320b5000e0b58002904b013476044898a3a1224b85426dadc602fa122d1e709b6475a058c0b103b607647db40b1a04a07b47dd40af816204ec2008e8d015e3a5c3fb8d6112c502be74680b1027651d42008149015e51542ef87d70b5a20941c59247031209b42008149048a604424f806f00fa38fc124424584da052420093332cfa38fa057ce8d031602c409d84010292364c0578f691eda09140e98f931faa092407080f91f7e5a4c7774fd5815e02c47b482451f26052409d840103a63db47468d93040e08146c3902c848b408c746813b24d603fc1224f69a0463a3408283449d1b02c409d9475080205240ea8e8d1ed13e76278859a9ed302cc05e8401029251542ef85ad0b5e09ac24f806f20dd3a3609d84010292075405c80b124d63f547df818d1f063a3274bc1c71f3904ee05887f51d2e04ec07c804d0316408c746c6290109280e8dd90af1c5a466a4d7c1f11d4125267fd900112923f1209dce97204604ec4b1cf69020e062c278859b010a61647c1413b9ed23a5c0a48e8d0276074c4b18947135d258e0578e97204664940a480b11d1a04ec0e98f931b0e062c6c9835f0b7a413c0eb82470416082470b89631dde280a6c3c0e301de3fea501d03f1b0e21f47e28ff51ff222245014d87a07e40e46c391e7055e46ea827c149015e02c474b8e8d2046649409d8f930316364c12480e11eda40b67df8eefa0620d7c2de8089205a42bc8e288ff1e5e220c173886b22da5cd41b98a0f1dde5542816d02d10d22204aa2904d8f5a42da09dce97204664947468f690276091c2028244827706ec05880af02923e4c09d894729c904ee20280b1015e05241af85bd1d0e3db4088813b110621ac7859031205a410e0f690ae92c7416c82e851f12c5361e441803301c640e46c3503faa8a04f40b890a6a07321f4441887110d65bdc2c09734a0633fec3d690009b0f42bc0b38d86a05b1eb4b9d91ea9f273e4c3d68f8c9f3b44343fb4e8d9d2e03fc0e38149204640b4c2c8e8d017e0e2c00e87d71f3940b674b902301fe02c43fa8245831609247c18629048940a681480eb01e63e32814cf7d01de44a2564cac91fb6038c7be4f63a0523d8c816502f8b0e16145975019a0323f7a7b1c0ef01d23d8a816cf8101c63f7a814c0eb01e603947b35027a376112c8e8502381623f5274bc0b11d2e3f561d887f69d2f02c40a48d931faa07540e6840507ee3a5c04d91cf10121fdc0958371137a12440da821f1061361e8f38d8723b93a5e0a48fd503aa10147b48e970c5618a419f810b1f2d3c2e4218f0a9d2f05247ea81d5080a3da40588d932f9a3a5c8e7880926a620b43fb85930e961d641b895510a893a5e1af8149015e02c40e681d52046409c6c990291fb644ac7be8e972116038c04488ff11061fdc43583712dbe3ba489350298c5602c4cbc84f107ee10141af85bd239e3e0c868808501c240a40eb89fea053210c7d25027829202bc82e86c72069408e0c0812332f2057a4a4c4df1291407684981f922b540665a39144a007400c7e58a0320193ffe0f081e51ffd3fa680b86af20313f8e0ba8169204d3f560578f69310e642c7df818d1faa040c2788f969fab3e0c314808501763f2641e88431a0a161c8f18fc18d8e44a27dfc0b10fed3ef67de91e90d72478a7dec6c50d5e47927dcd05d20b61aac82f4fb5a9ea53c47fd4fa582de63e41214fa1a2521eb48974f6da0c21eb482d4f6981621fd27b2d0291f7e3eda412c149104a491a7b0cfdb211607e48964f5d808207848554f01a06a40a47de4ac981d603947b24963a0be3db47de896320b102d6827905320ae40d47b08ac8816302bc0a48947016249ac20080b503aa074c4d78f010fe613d4315990328f20e3492395b7057a09b43eb873b0bba3d7471f8a052ece60443db8029239e20f40da985f108634147858d15192634b42c08151215d3d762008069068a3d72780c401029202d40ea94550fae391c7da83b3820a55aa05ac401029202f405c80b50fe613d43159479071a491c15e87d7010a177401187b6816b0524a2a85df0fae16b4b60838a816305244a380af01620b0c1d987f3310e51542ef85af09de057c05a99251f06091441e8843192634b478581511dbf42c435f90b29c33145cb9a40b58292251c05883b30fe651542ef84ef0fae56c4c4382c3239e3e0c5688edf07ee0df44ff80b5039a3e8405d8fa4816b1f5c781819d052e369c12d875b1e0220ba058c149128e02bcc818f69080a1fe427a80b1037602d43eb83550bba473c7c18a051b8211e4bd18e19048e18842cc87592e8a221435686b723c5386670c98f0816b3da405887f909ea1014c818149128e364c72389bd239e3e0c12289fe81633da420299030292251c39091cf1f0602c472387350fae02d46e08f73907a210c68a8d051a5a65cc6a24885907a210c68a8c9317fe34b469b8bcd1a8902c67b484050ff23e0c8e780b109ea640c0a489470e761e8c44287d706aa1774af480b5066d3d6e4218cca9d7f168ca34488589ea1cec3d199030292251c1c492a50e3e370423c4497910a0e54aa940b18ff2))) (q (ReplayFast.packedGroup 6 0x3c4486851139b26444a738ce710719470e18c919ca36b49a437d943d2aa104b63ea87d3025924366ff838680ef423403b890ca2d3440c1b4836522d146968d298ef19f1469632f86631a45468e037806b0c59467e1c3838d0faa0bca8a6d1b123c6453418a901680130e5400450f3868a446a78ec1a90c8a3c743ec486f9aa6300c5358a7107f23e448ef91d90e4621ba2c4c58921e546560ea81d3231b062c10582489c9f011c727502183ca40828c2c3550711460e0a69088a2f313b423a9732a2eb06048405167a7e61c649c09806a2cb113c8fc4d73849e35ca879c43f2481400680081e503b243ca8a9d6d50a81453e17e938aa29b3ea42729016a2931d2c3ad875506ee0c2a81fc2c1104929c65388a6a9dcf588c7734fd98a065ec27e1c313062e3f626f4cfc3207d328e2108ca284a355842cc85932ae201a43c48307223a0c342a282512aa2124c13d83571bd112be404843521e9091612291e520b63fec7c691dd095e42ba89ac02704f544be3a6875f061d449e2d597b52ace634288fc74d0ebe0c3288ec75128c9446e3a598829917369c6454e57886a08d2506ca0d1cad132627384c886030bc41805113aaa2151a17fc2f50a660bfa887c461089e47da886c7890a852c761649652962731246668b9d07d23502581cb1d1606104c5894c8bb29600c2628d6e72dc606d25b6c58707df322c61b8b6d07de3142676c9bf220e33b45c497431995322e6458c1f07d62eaa645c3ed07e22e32615cc8b209230aa645d0bd2012481c0fb8c8aa20f26fc1ef83e51735440e8b591b706ce4152821c58718a13ca632a8d36989b314432b8c4c97c7161c5f14e25a1de410c7fd4b5986620cb45ac4ca38b0e320a64bc58519452dee1f883ed16f5323e81696e51381322e833952f21790c0e2c28587192d0bce18182f29913416c8778ffb1e5242ba642cc8f191632247128c84a2031d44c134fb9a1de3fec0478fb923c643bc8ee90af237647940b88ea0a1f3300c1968076a1eb173c82b849ea1db161461c50eb8eda1dac69f50e38fc61bacc57897683eb43e490c81f5201943768eb91e323ba3fec8f28f8d0aa65dd212dc25b21a300c46d3847ca187240489b4fbf9f7e44a285bc9bf182942b60e681cf01721022853d3a31a29339e122905b23ba339c8775063b30a4ad404c5049a092418c833836722f1428e1b391fea133073417d81ce98cf319c81e5091a2b63f7c2a99150a093418c1b28363209131d682d91bb06ce45b2635c76d0ee2636260dcc1b172d319e89b8367221d307e2c38d049833151429e80bb0b31305662c8c7518d638946334c0f981e305460f8e251831339e0258baf82de2eba671ccc719c6336c7128ce68a5f44747c091450a5e3f7a831d17520c60da48f84fef809601240228fee85ef599c15c82f7287a1f6283cc02720f13dbe01a803900663dba811d64d2a86408a81bc19f033610241378030a0534264848415982b240960f181e12019001e8a691591f0244dc84980071e1344dc153910e8adb20240708f630ada64acbc1456d81c200447b187d902560134110809b2d1612441ac856d1e11393e0258e4e9caf395c812816b206d3f8eafb90829efb428c8a59151229a45647c09137212611ac29082ab02d650ca001d029224244247be908b224e452c15380029f4b3f8c7d290b906ce426a5bec58716f9428e02580472199312e2c28c4a9f7f47148b68fbf2375427e404833f07f60744b3c8df4800f05ac2908006a13303c48145091a05203d40768f80a11f00a4bfa4ef99806243e196890e9dcb283c8948f7d225a65847ed4eb187fe20840ea81d10e9a17446fac3cf0fb12bbe577832b15c934465308b8c997b00141838df51dca3be47478eb080ef42342c08c851a22345461c8077197942365f98d05190632ec61b80771a01421e2c2858719ed2a262688a88a10b40f48a6915921ce454472b969ca107420c8fb90c3072a46b2841d08321720e3c851508387220e5c8d1507f87220e5c8d2507dacda1a74b2c5079805606d2839d01d1fd20784838c1e921ad407680e8fdea0df16bc2d59878a0c341b4a9790c2a0b3435c90091010a4a46ca5a5c6550cc62d2a065c08f019504b60968da4a0af1b84c0b5051988e0cc45bb5039a07207640ef90d6943b44848459115143a40d27a2c0471e893f4e7e981e121093f0e7e191f108b646ea827d12b0d5644b281fd129226e115489f503b9f962d1c8614fe7a13607847f35039a2020794843503381e23ed2801c9bf186a311a006c00d1f69400684181df21693f8eaa2887d10fe2224454824301e603948014a0d82de3f8a0acc16902b2090a17fc47f000a0bfc18282f50df65b5c3b3400d81ea2832003c007206600e442e88690a425b7c0069432848b4004122503390d2562a816cea704fa408e37187d8a003135c26f91da9feb161c5994fd585c22e5a7bbc2a706ce3dda7e1c45708c247127dfc45706c626fc6234fbb806e1ba426d961a9f6f069c0184f6986ce38b27a4c33708e24a8a7a2c049008a3f0a79bc05105660212777c2f7067d3b0689490ef03b242ba74bd0ad0a3a42ba746cf371fed29fe36691e094fb13bc19b959c816302c453e49238136087c0da43b9a1ea47341dc91d48a5f0c64272448981125afa09ecf6314fe3d2409e9025207a40dc81d903302d6) (q (ReplayFast.packedGroup 6 0x1a265828d1110690fe63d98e9484db2f643d9924f22b1032e0658b8324e60d140658b8324e63e74437826d30be20241fc8f2b266a10141ff81530052009434446f9a2522d848ac43f9819609b4c2f8d5d170649cc7ce886f0df2612c0e6966d10122ef41fc4ffb8f6640f245dc8bb1d0d3e367c6905b261643ba768d0ad1da23c2a488c7d90fee0dc49d5486f8dbe1b74cc683aa84db1be40659273170621bc1369099068109b606586f90d4221bc2c98b8304da4cd49ee945d0e961d443b4878724ca20bc327840b0b6e5bc47fd81cd080a0ffca89827f208e1fcc4888a8908ce4214363924ea10b2be45938ae500762c52488d159001a421432f8910a08f3e843638fc09ff7164c81781cd2a262d2c0a686c5160909b606586f910de164c13687f328ba0734a8990471ff642b423391a507f142b67608f0aa08f40bc80dc7b316953fee8949159226e118c8d2426d81961be443785931f423a1c0e6951304da3fec0ed8f0a9ff73fec3d7901a84db544c2c9902f28ba34441364ff98f663fe2437d27330951be60658b8324e60d1437c886f20fa07327b5cc03199e312c6a9890f18fa3daa437c6f90196647c34a81d710de08a421a840b24e6073482384f50fe618b4856926b27ba02fcb008029004e5bc4bd150ad8b2635747ef87b321aa405c83a915921fe47fc08a80e708ce48fcb8993d506ce46227efc5931fbd411e5c19167208e428e2c98d5d1f82300c81e90f90802243a437d91f105e08b43a581810c5a13d44375047880a4eaa437c22d0b264cd46ae8fc118065e3c53546f981963b5cbc380cb1dae18843a586f90d2a3cac6ae84f524e62e0c0c58e17042e0854b87991f0b26075c0e3886f1f82300c487903d8f5a47aa7e0d1e30f5e48ca437c75b0e96164c16e830b1ae621bc8a642ffa312428c83a40cb85fe0cfc0654527991e0af42934ed1960a34443d988349a23076c0ec87b31f952c163d98b0496973b44136c26d03b607647e24b3196962cdc32b8b3084db3f6c0f6908a819709b417f80cb29fa2c360e68a9581f2612a065c26d152a0bfc3148809161a5174c2f98850a9218a468881cd1fe23f040a68fdf0f6641d48ac90ff202e210c0b7903301953f7e8f186cf22553f06c2f8fc116c32d8c32a8b609f8318a40e68ff10d863f02688c0af10123cac0e3984b0812041c1e295511a2235d4784cf91216643c47fe8a0f2b4d344636190e11f1a389450795171ff5339e07d8a1e98eb098cced4bd9a1665f548784ba38f7a1fda586c7d50fa63b9c2cd8ff1335201a43fb95c91b692bbe4218aee9613302c6018ccf31ca241c46c87b329d52c1e2c38ba2960b424c7ef81ed21cd2a5613686a110320bfc0578f331b261d644de882f143b0f1420448bb83b2436217fc26d05fe617cc4283fb086d0bfe057826d0c5618a440486a10b5617747998d932aa2144417f933321310bfe3ac96d7080e0fec40488bb215a073417f87f31f061cda45dc1c730964404b6e96c10fed162e2c38b1e87f33c2c0a6d183029a2a5487443db83da3c2a17acb05160e2c34cb98b0884db18ac31485bd07ba199c0eb991f0d2a164c05782f507b6102c10b822b045210d4415833f08124cd423c93dd039a1da472784af0bba16741fc87210fe61ef45069047117609b4742829b0e6a162c50e9033175e48742338bd8975f31d44b14a1d801a24422c5c33f0b16287245dc7bd014a0cfc2c9807b01c2567414088bb175e2d8c48884671a2219549314bd999ce5da45f5803b17b1339e195832d16d62e149208d11090a438a488d14b207a3c244884bafa4fe2a2636391e29177300c6678c4b0f2a243c4dd937b25b10fe6727833f0b264eac7d08e87053640cc1fc88bb19cd0f6ec8f83db042a470a50eca0d1806312c6a9890f312a28742c38b7d23a616221fcc59318062a244878bae87b70bd44178755015e18ac4048eeb105e1d2c99a87590eb64cdcc8f85930b7a0f740e382110146102416b83db06b6394c8e88c0318960fe43908f831916354cc4a858716fa2e348e9d37d174d474619f8d751913322485791d1072e466a1fcc33f1806243c3d683f8a38759640e642f5815e1a54c8f88093086470c8e9821710560734059830505ea364c3b385150b5a415a922c0852dce1cec010835d1381418e2339062975f2ebc7b651d3b23e18ac314882f0e961d6c8e9804d2cb249128e9c82f0eaa1d6c3a5862b1012474c7755255907a307a8e9c4070c5618a40e38f832489470e2039843015e091c8564a71980629ae5388a6b2386474a775d5a304590eaeb0983ab0f5e3baa922c085143e37ac18582bd0fed430e8a5800d218640f28aec45308ca46e27d0d15d1f412c3e58792449fc3425c0fb8fe0a49f43fc0ec90d4a48f19843298d36a1c32d9432b8b62a043151cabe850309da2b8c23885709f9f43848108fcea48b4f541c4523fa1aa47fc8d89017001305ac00451d99ffa3e448ec96f923d148f610d96aaa4430824c254753812a02fa01fc753007d4546cd291de8a13151c0148509288d398e873915b22a2398c849505188123efc824883d20a102d68b480b4a437386c3238f1ca21f06acc2d5027ab96443c81352118a12028a903d1b921560e548cc51f199da440a8f0ce41224d477e3a6875d0a79476e2249122a3ab1d343ae85449ce339c41c351cd9b56) (ReplayFast.packedGroup 6 0x32243d683b89dd702ec12381d0845718ac314869d0456166477585d50392151a775d3df1b263bac10b84351f5b073405e84089dd720244179565038e41f4775422b8c521a749ef880900d202ec123822b039a17542e88143002e151c3ec95fb1f2620bc21a835d2dca10247cbc78905a20c2a7c9c74b319d0036819800c9e130af47cb4e7b907a332a115c07b0c56388c11580f71b4b55944174bcf9c9e42bc86390cd205642e47e5909b099e039c73d4397872a0e5c8dc48bba3c62c5c073901684cb42cc8de8a6b233a09948b842a1854246a2437c187016718b427a87f6800702cc5c19273068a000a136c7f7023e5b2a001c003103a02cc9398f9d10de612c13681872f6e18b427a88bb1e1509b600180b310de09b434892731f3a612c8ca9513176b51745734bab89da4d34316426da4e63e74c258d5d039e5edc136486f8166000cc8f86950b262e0c939834510de061c31684f5103a3f02437c0b30d2a647c2c98b8324e60d143d58003039d1eae76b8f2b09ea3f02377cc4b0f56300c66780751086307a1edc7552b4502ce05983db28ba18a4348862b0006207437781d12a260fe42c98ae68ddf0f6c059886f00061bba4cccbb517862f3ccb98baa8ddf612c0348999086d0f6e059862b0c52000c40e86ef07b607440e797b71fe20fe4136c26d1e150f6e37780b30d421524437862b000628d440e8a953096041c07f81d328ba17546d290ff21aa0f6c80b4da58f663c22377c0b30c5618a4001881d1b4a07440e783f92f6e3fc45988b0511761bbc7c98de9107a14527c9d255278a1ecc794c45f08b244826d2c003016621bc3158a351b492aee546865515753b065d586551791369640e8b31152a612c083945d0d863b04712881508ba14567948d04816718ac31480af0006207440481d7323e1a542c98f931056085c114822b086a07440e785d102860fe40598f8114361fcc8198fc90ade57dc58b43f982024b4c0368a1e8167202405781cf0ba2415cb7881430baa074420585930c5618a440e86c31f063eb4042829b01662d8437c91d71f6a43bc8e290af23ba00e4267845f2db502ce40e8f83101202bc82b96f10b2602cc6d2851521a21f6412b871f07f21fcc6f4883d211a34dc6968d4515a634527d6c07b01720ed45b08c8f1f7d3e4ec8f933700061a5440e866711093e2650f8f6d80da0d12760d0bd201207b487b4e95973e1ecc87f90d503da405a5cfcffd216607b48784b17a47e478a1b9c37313812bee0808a1e91773e8474381d911761ecc82648bb9f423b043d788ba95d7544c573cb051e150dceafa86fd06e60aeca1e4a419f261ebc7d64a1b9d2a4562437c82f310a1d64b7f413b9eda1ebc7c440cb907e2c42001c0cb0006061c09d858baf0e18b209dc0cb0276000a17bcc3719fe32ecc448b8c83f7210c842413b8ba218a452e8187101205240a182f702761a44b7f9317137a1d443ac86ff105e0f1497595f70fee11dc9f3413b839207140a485d10276621484f8436827707140a485d1030e202409d882f0b161d540fd8eea8277647c404813b25d667ec3ec458b838a18a40c398a319ce286a09dc7d5101220acb568435067e2d7482b938c800721bc06581871012000c278975d1f3a18b42c9807b0ba21e9c2b085630b164cd49ee874d0f0e047c3ec813b07fe5b74afb99b70fed162e2c9985f310a061c278862d0ba229743d38f9d00d201ec40481490286005c3ec83c52dba1fdc2c595f7336e51242044689907a2baa2c5c301287915be7a587d88007000c06581870c5a13d40e285128ad70dfc3fb45139f020fe63638fa08007032c43797b7101216f431485d50ba2000c1fc96ff262e1d642b589bd023e20bc1bc81c5039240a47be86c701a10fe600180cb0ba221bcbdb8809310a05240a181c5039240a406883f924d61b1c37c40d19f0245647a591e321aa43fc3f984670fb203448ff83c5072a0d7412b91b087f3032c0e281c910de1a8400185d50b7a5edc5988ec10d1215bc3638f7c8007032c2e885d50b7a21bcbdb88090a2605240e281c91e662e7c1fc933527ba49ac1ff874d205a1f641a486c51f421c843f9858b203615bc001458b95f6162c7fa8ae714822c5a5cfc6cf1d290fe606585d50a26617c0e481c5028605242e885bd10de5edc598901b0d8a0fe44048b9f0fb13cce3d98a0e973f62141e2856f1f421fccb7280038f66000a289c0cb10de5edc3508f33205e144c0e280df203521be06581871012647c34a8593173e2e0c316886f09ea38a47e0cd5d1f033fec7e04e29880a2b025cfc0cb038a647c2c9869503ae0f7440485d10292050c0e490291fba1f64714933527ba49ac1ff874b0ed220bc205822b04520d7412b8aa70df21b1c7e091e30fe648fa553cc031896354c66785870daa00ec16589bb174a2a9c5cf4e299012032c2e8991f0b26050c0e48fdd0fb207140a485bd14ba075c7e98e29045608a421a835d20ae102412b96f105ba3df4363914c9c532024c8f85931fba29740c3933709923bac0fd8f7d0d8e3f048f190d521fe485c3f98e29072247fa7bed0291f4244a47c087f300663df27eec7550756585c6d8822b105d3f4e06581c5323e3f262c98fc78f663f2274ac7b32255344677987b31e952f667ee8fd303b607647e34b059696406c34448359f4244a43f98463226d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b1c8c6807b037602bcafb9543092f35d422cd1f120060fbe82a91b7220642a48cb916b054e5ddc0b88496834f25240d387350e66000c4048b4b1b2604ac41580af07de19144de81ab0bba57dc53e43ef800606ec4a484f50c56069c39a895d010a03e40708b4b146a3cac29796c70d4237040578d930b7a1fcc40483cf2aa20fbc16e8bdf1eaa30ac22c8c85202e3ea486a918120e9321640a851498573e6c83390bd230240225efc6c30f6641748598f9123023ff25eccbdf0d41069e4a4800310122d2c6c9812b0c5628d4795882b0a5e1fcc5f28bd90d4206ec5ef918d00f601a40d3998a97bf423cbf9992d13e1069e0578d9310120f3c0d39551052e322c71b83ef87de2f7c6158d7523c530ae5b08a0f2376416c1b28c4c98372cc458b4bdfa41a2d848e243ef9e660fbc3d991c897b3364c4de8bab879e10da5a5c62b0a5e25243f98003101262144178da50c8a1d2c3ad87550fb24cd409580032d8e19142ee8691266e2d2c887941f03aa3d8c2de8721175602bc2048fe305ba0bd47aa901908ca3e2a5d5c0af2dca2eaa5a5c691283e16f4b63918d266601eccc581bb015e06ac14b86f7061a28348418c2a941b300c5d38b6d121e47024c0d083204e32120d7c1af06b200c2297c003044620bc3a5820b04423d8c99b86950d3a075c4a487f32d8e559499a852f170649cc6ae8297068a2602297c003044620bc3a593352aca25243ad820b04423d8c3f996c7141a4cdc34e81d70b7a18ac0cf8b4b05820cfc14b82dd015e07547778bab21063d542979061089a3e9436390749757312c5d38e790d8a3aea5d3cccf1806103c6514b4b89ea042c057919508123c24185498194e22c5a2aec42d0ab925264a48b83175626045a580bd3216144a4a4c003130202545d38d93129238b421b4949800620246c9812b0fee18ac5d593fd27424f7c2de8981012a2e9c5a596c7310a20bc1dc86450e961d6cb368f491de20fe47d0800d03820c247c191cd17b23c2c14d8f651aea3d744a44bab8006202460d91a3170649cc5d58bdf0fee4eac0c68e1724352f7e4c08c1b000649cc0e0881d17062f7a60dd3a100062e9c4c081c1012a2d2c4048d93025636d471681b5015e41bc4de93ab18361772716c8090fee0f3c1e887d9015e4eac03682bb056a3e9a6dac0031012364c0958ba713024e84c4286450d2226f42ee910f015e2fbc60dc07b2b1e0d725f7c0af27552f7e1a28fc0930326045a581d49773202409587d9079e2f7a4c0cbb9174e26040014bdf90561a844918a3f211e15d4781992c97732e9c5a5800310124cdcc42882f0c8a1a443238755099207545dc91a317062eac23e8df117b31fdc3ec818d2b352ee63fb8003174e62144178755137a4e843a593350eb60f2c1b884091f062ed46f54ba7974e2d2c5dc80bd067e144a5e1c07b07692ee65d38003044636925d3c003174e088c417874b0d2a2d2c5dc8b8325a62da25dcd3a10c560fe42894ba78006088c417874b0d2a2ee45c19273068a2da699a8fc08607300c6678d5318960b2c63e83030b0e2e9c2108b6897731fdc31593a10006088c417875b0e9608845a59335033e02bc0ea840925d6042c7c18dea9697000c5a58003015e46345dac07b27552d2e939918c943b1d543a5968d236908ae3c086fb023e02ceabb87f68163151c3c293dd0a8614142504003800608ac5c19273016613c4b6196d50c5a3b5cc8f985f0ad2061c50e8539266a586405e83471e1602c45a5814d17b22ee42e38331161f348c32b8d1a943b08ac05984f10c5a061c76b81cc879b141ca2d40b3845649cc5c183450166612c00193df079a41f45da43cd816608ac939984b143a000a059c22b24e62e0c0018345179202cc3f985128167000c11593df079a49cc5c1834520fa2f240eb80b3105608a421a8b0f030e18b427a8512961f02f49398b83068a1fdc2c4835f1aea2c3c5e18962961f0a5c94a8b0e816708b40c080b297935c3cbec8620879b000c11583cc97871b3c8459121222a38b481a4b0f961e1c7a5c0c8431aea2ebc41e85851a292dde37b8e4c879b0f3450ec54714ba07321e6d70f2b3e188212cc7af04b10f1e8b4905306c6411212cc83d27722ddc60d832b17de62245ef422b8456000c97798850c52287405d80bd015e1a843d393df1012365c5c08569078e073c2e881432f6e2e2464495570fb209641e6835c97134f7c78543c7839210246c983c72aad2e0650e907d00064bbc11586a1143a02ec6cb862b0c52140c3d393df0aea51740298a1f15cd2876057800325de08ac35093df101262146da85d50ba2151c7ec91d50fb2164450e4b77972e2e045bb8b8917922f0c3f18ebe943b365c50e81d09b6b140c0e681d3309616449e88a1d222533b63ea87d31b693226d0299d095e720f457948d181e223422c4cfad039d0ee6bec882e84571a740eb800327be2024314862b015e08ac7758599077217542e8814323be151c3ec81c3017a41f41fc800d2fb220bcad184352bee323c1ae90571e8a496c01096f1010a1c7c14d85130fe635d47df884321da33b489190a902d216221dcc6290d3a000c057822b1dd6166431593df0b7a20240e781d31b2618841088215042e02f41fc874b0eb2534460c93092aa23a9c1dc87f31d0a210c6ba8c8923e243b21dcc5990fee367c4218d751cf6) (ReplayFast.packedGroup 6 0x1fdc315800309e2202434e82230b261664ab09337105e01a4bca8755025602e4acd819d239902e63aa8ee91f25025e05c80b5012e04241608344812f000c05a84f101721fcc132880904f2191434886470bba164cab093391b2614d424d849302563934128873b10560c047cb809684f3000c05a84f101721fcc13288090d421e9c2b1856104f20c1c88f82bd04f623749ea99b684f704acbf981b5015e1e0c89a4279816a000c27880b90fe6099435085630f4e621440483c91b2649acbf987890f0655e403d8fb3336d099634e82230b2655844178e4d0f12032e3ac849b183102e63fb80b501720424d0840b99b26000c05a84f10fee02e440480cb060e3584132899d0c8a1a847ec97611f390996b7987f68197000c05a88090196191434895611221032e05a84f100061fdc05c80cb0792202441597f3015e1e240d7cbb51f39032e4049885105e1914348874b0eb61d543ec85dd0b2657ec185849b2d9902e63fb869d0446164cafd9561105e1e2488d875b06160df49d540b5819602e4939800304ca1d4c0d78949101213d4316960302563b5c5c191a30fe648ec13c93df038202544049337310a20bc72686450d2206acb3697d91382384414b86f706aa414442190ed1aea02d2132c1af0196000c4a484f5017218b4b018b832346099413cc279035610da13cc82b101204ac04a84f50d4206d41e7827b20fa1f649e6847b0ae909963f98809266e62144178e4d0c8a1a44323874b0eb6270426492d303820c2437b825308fa37c205cc1af04ca10dc4a480031012364c06581af04ca070440e882b017218ac0dc80950fe613d41e783d1289e41f41fc89bd0fb21a8413c83cd261202ec2ba87bd1d0a014c7d34279872e1be46ba8a8884cb02e400180cb035e18ac0dc85bd12921fcc27a87212d8e202499b9885105e191434886470e961d543ec933502560fe40e0910f015e323c1ae825704ca4c2424b4265941a14ba05cc949019618ac27a83f91292000c4048d930256032c0d782650382529c415840b0c5606e43f984f50e42063c13c86450d22191c4de85dd08f2467c17983cf08fe57dc38f80bd017214bc1a48f830e6e5fe41dc452f9bd241246218c3d186e65cc61c43b99806333c6258d5326b61f8cce242799292000c4048d930256032c0d782650382529c415862b012a13d435081b501720f3ca1a8279279a1cd470b42798aea3c24aac42658c561fcc27a9885105e19141fc85dd03825dac15e8b76835f032c4a487f300065b1c30e869d0446082c34a9337035e2e0c9698297072e26020d7c00312921fcc0658223041620bc3aa874b2d8e4cdc34a869d09ea202431583f904ca070441083b904f2000cb6389490fe6032c34e822304161a5499b862b09ea0fe4132882f03821d2c41083b9105e1d2c41085bd10121d540958759012a22ac98484931c9a01b415b82bd035e37fc24b43b9812a187405f819f015e01ec5068297130109e6aa897d884cb18ac0018223105e1d543a5869d266e13244a487f32d8e082c34a80cb09ea202430e83f904ca554499a83b903825dac15e8d731f922602132c809105e1d5409587590e9602540e0976b10420af41298e4d0dee3e0c868413d8c8a5f12065c9490006202427a813d0c5a580c3f996c71dae49cc5c1852f031e09e432286470fb20d24065840b10560f3c13293df307614fc3c099b7050207541ee8f0b108639ec1de890511e220f4649946b1a590e5e36186cf1435099609e894909ea3b5c0ea80031292202427a813d0c5a580c13c86450fb25b1c3f9852f170649cc76b80cb079e1a44a04872104ca1eecb0083972476248c17bc4051086102c5ef82f71696283c90e832b169a2fda491cf0b108612768d28a1b0d9e279a1cbc82b101204ac20083cf2bee1c7c73b84c284cb252413c86910e424f743998f7281971a44a048645101204ac99b882f1b4a3934763874b27ba0d1488781d5068612746ba837704ca409c0659119107e325c1cb90aa84cb469413243438eb61d2c18591492dc909e64a48003101213d409e8ed70a5e1a84c4287a7068609e203acb5f17362e1403a8b6a868713d42a3957d146a423c571427b901204ac1e787d92f5e16ea13cc52f310a102c35087a71292000c40484f5027a18b4b01812b1dae2e0c3f987212d8e199c30e8a35211e28fc13d97f3124606d4c3c97170aea1da4013834314fa48ec3c58279286230ac37c8ca30816421417b8f71141e2d845b1921d286e322a5a5cb9717222d3417b4a7d9ec649ac17e8d5d14363f1c4f38c1a834f04a453e413d834e2d2c2978003015e28d409e83cd27be443420481d484f71b74399812b12462f6209ec809000625245a581a7146a02bc27a813d0c8a177413d90f49947119c633c465237509ee4a4813d169620ac00188091b26069c51a80af0c8a17740ea852f27ba652c37984091e820b447c18df0827b069c0ea8949000620246c9812b169628d4057882b081618ac2de852f0fe613d439096c70d42248c5ec908f2fe606d439987350ed227c401387b718a209ec1a1810b05fa07ec6158f711086322c63386c70279319e3638c66991747fc7bb91889857210c5efc58705ed28d61e481d4834f2d2c2978809034e0f348899309221a28d253ec0af195528d600183cf129220246c9812b0c5628d479585bd0fe6)) (q (ReplayFast.packedGroup 6 0x42349be8c9c812f000c418882d0e964cd421a840926a6164c0038209043e18a4315875b0616042c7848096836340bc3d981a7a0025fba04fc4670d76416203bc83108164d4ca13884300ed001e057862b0006001c2ee85af02be22ac325809f039a612c54a810513fe20b43a5933526a6164ca0e8f0b1aea38943618b9e813f18ac0018831105a1d2c99a86290eb610d40e681d3048e102404b8f83143e58e404240978c521fdc9d5806d1bd5001e0578003105a1d5440495510c9620c400381d3078a27fa003c003105a20242e7874b0c5218ac4189427086a12bc9df8739248a091c0e640038006025c0de8007012e061c04f8a5d0c5a13c42a3413d94ba49ccb6a8546813f20240018097000e17542e891d51f261f6441783cf0446027c34881a6813f001c04b85d500063e4c4178223079a15143c087890ed2102c40491d50ba21f641e781bf0a8e06dcbc2862905ea5b1cafd81491086421413c8d75329e448a03ac80910561582003c003012e06f4001800700ea088404d927301ad01d604b8003023a061c003880900ea1e9c3488b8324e618b47ce8e1709ea3b9c2ba847b04d901d604b8003023a061c003814b1012027ccd2962300ea468c90d4075800601d411186a08187355c6b38d6d18b635da04fc00300ea088c04b800710120474437910f027a5b2a03ac097000604740c38007029606fc99b882f09921d2c3ac875500ea025c001811d030e052c4048a5d23462e0c939862d0b263c741a084f516d101d6417875b0e96446c18782b9070209d472640078006025c08e88090ba2001c06187d900ea1e9c348882f079e124203ac003000e0884a0f4007812e1744404800305ea0bcc1288373000e088c415878b00ea1a442b099a91f3a3b9a03ac2f31012000c04b82f5000e1e2c1b9882b0446174435081b10c8e1b7c4ae9289013e1d9c03a82da85eb06fc40e41b1812e1754001837304461a8432385d1099211f412880070c521cec036882b05e620243c58e1b1be239ac3ec4075836237d2003c0970292094404b85d505e620242e889c106ba1bd40018373079e0d249ee8c6b0dba06fc399882b0446102c3f987210c5216f4b63818f036e01d4193957317b215b434884c9181614d400387b51352269c96d925705ea032c29c853f05ce3f9a29fc83d13310bd617a8af3273e4d6c6634535a05e333c6258c0326b6241c4c38b0707ca14d213cc9bf04f239ea29cd00903c242f2003d14b000d14d6361914080eb025c0018187036e0dcc40485d113820f3c12885d505e60d7437a93dd18d606fc399882b0446102c3f987212d8e210c29a85930d2201d46ba8f0b1c7e14e474681e121663214854407580ea63545cd4539a256321489145358dba20245ec810b0d22299439b437384a21fcc1798629012e17442ea800310124cdc417874b0eaa1e9c99a87d9037e0d749f3998b077246340a48593221e28346ba8fbe86bb1ce437f837b2879094604b8149012e1fdc0c392eb012e000c17987f7101217542e883730a6a0d744158223081606fc40e878b0cce187429c86910a7e3e742b180690e32158470f82508ac31f641e797f28a7f1a440018223012e17447738bb88a73025c001882b0446047440485930d42443c1d589bd32363d0229ac3812bad0d76001809705e620bc3d381b7067e164c28942f3812e061c001827b0fe60bcc415835d0a6a1d343af99a933f6681ccdc830a8a6b000c04b82f3044617444048bab0fb1124e4219254878f333c1658c0287730dec15e954286bb000c04b85d10baa047440489c1289651241e796e485e709ec3f986290ba2202499b882f0e961d6c3aa87a70fb20bcc72693e72c710bce2ea811d2896512488796e484f720243fb81bf04f6596c897427b9ac217440c387d906ea0ed2132c3c7220509666ff838a81973dd40f08f668173485c5a39016816b3d7c3d68f4a812f000c40480b509e2025cab8991f0f4e1a4441780cb031a18b46c980b88197000c04b80b509e255c4c8f86910f4e20bc7f885392c32202406587f70dfe02e436f8d9317061cea065c4f12ae21e9c417991f1fe220243fb80bd01721b8c36e995081733fc429c955707a25fca04bc0b5012e49ccb6a87a7105e647c0018437105e0f2417940978172025c05a84f10006202406582591056099413d86450d2217742c985992ac2364c23c853500d266dc707929d1e810c06cd4957884f702d406584f10172096413d8f2b086e2024758427b81961a8405a809704f602bc20482f3aec2465213dc09704ca000c05a84f10172032c12c882b10120f241e885611b261d9c3c585912329099605a800304ca191434895ad0b25099605a80970172000c27880cb04b21a842b093dd0e725f3440486dd02561ccc41587f30b7a5b1c13297f3036a02bc37a80270812210c14a8d751cf60fbc4df8279a20e311a132c6dd07a21d9c3c09579020e28d212cd337310a20bc34885930b323e4c24d998a819702e43f980b509e2000c34e82230b26558499b882f1c9a45540654251997a096434441af907a338a05cc003016a02e40d7825104ca16448c681d484cb4ce40ea42519f3a01ec5f741af84a202d404b8003079202bc20493df035d094605c80b50fee18ac00184f11012621441786450d221d543ec85930b3255847c9959b00d2124c6f840b9816a) (q (ReplayFast.packedGroup 6 0x4fea64978707f10256003800326a606bc0019353000e596409f8095048a1ecc83940958006025411ac82d0e964cd4785413f812a001c07f984a812b08d4003982d0006001c9a981af000620b409f800726a659641178809046e1fcc27a80950eb21d2c4188435046a509cbec9335017602f40e08d7504b6468c5c1873b0dee1254065825904c9096e3f984f50b7a4c2431585cf015e3a142938458846f144c09fc13f0006001c11a9353179206be2789570827f001c0dc8003000e12bc11b8435046a4f7cab385bd01fe062c0eb880926a620b4314813f0e961d641fc96d5038e306498480bd015e173c81681af0fe63a1424b41af9f0204ec74390e104ea40c48ee90af23ca023c0d74235800e08d4c8f9658846b000c003825b0a5e49cc11781c10ea606849358003046a395c1288003105a5dac9ea942726a6102c0eb8b831aba3e747e084f50fe6540c39d88bb28961bba297c003000e03fc12d883126a620b410496d90eb219345c183450f55032e7a980ca895f084cb51965884b7000c416875510124d4c00396590a7e08bc09580950c5618a441883f92ae200343ac875b0e96509c26481d7266a0704057825b0e421fcc249852f27aa14d43638b1684b718a49df87f7275612bca2c82bb00da22ac12d453f8c56000c003862910620fe4a139353099255c4b2c882d03ae3cac10481c70c9611d43f98f8309265aa47dc82bd2ed635d223ac003284e4d4c7c086ad11090fbe3d38b6e8337066c0ce87811c120e34282994c871b067c204819b033a40dc7cb803085b709143d78fcf300109d635591ec835f059c750413587f61e0c185875b086e20ca03bc0ed1b0d001e001880926a620b43ad8755000e01dc0d7813531e24b2c1a983d9025609d416d847507dd09d603b8003105a1d5440481af04ea04d4c78875b06a60f64095926f25960ec43f9874b000e14fc1c6978b005e0fbe0d585ba826b09d40c68003105a001c9a981352e1a0b6a09ac00326a6164c13a87f300ee000c1c6833f06be04d47d081d7205204ec1f78e87105a1d2c00383c783422da209ac809000620b43a58755000e01dc13a853f071a0cfc0eb87f3035e20c41e3835f26a65b641048a4102763a1c09a862f0f5504d6088808b067e066444b8899110221ac47f813500b65454b838e970f6628c229fc7f309da5104c2496e10df50e36001882d00ee06bc13a83b1000e49cc8794275800620b43ac942726a6132403b81af070e1f5c3fb838d09ea0af439d86f708fa001c16d827527aa513c4188755078e0d7c21b833f03ae3b5c0e5819d0b2624344f989630196296c2c08a5e8a771fcc1d8837d0a7345e448841af800601dc20083f7106220b43aa83c7035e4f7c9a9800705b613b4a138b8324e65b54316818d0fee10dc39d86f703ae0a5c19f8b808a6b20d48488ec517e911ee2d086d2878f20240c095a2835f01dc2008405067e0f1c3f981ae87df04444219712878f01dc3fb84f5000e0fbc2008003067e10141fb83dd105a1d2c418840b26a6509c5c192730b2610dc39d902903ae0a5c1e38341034235747ef8ef9162d0f1e0eb859318d60cfc1af9427045e39d406080292ff609741e38d7512c50f1e6058ccf18060f1c584890f29d60d4446a8b7d11960ba21f7c40100060cfc416875926a65b640dd864d0f550dce0c6862c8683087ca0f4265a0a243b46ba826485eb49cc06e42db8eb21d2c16d854080ef000c9a9800705b601da122c2451ec101de001882d2aca01da179c8d115910b6e93996d484f31d643a592732e1e454a03bc077000e094213bc4fb0cb50946bc394c90c5909167ff853b2169032e79493c480ef01dc00180cb106207541e498f101960754001882d0e964cd44188077079210243ad830b284e091415e923d26a635cc00387f30816075c10f81a10b2635747ef902921f22c5a122c003105a1d2c99a81af8006001c9a985931f02210c8d240cb800601dc418800724e64882061c5931f81027e2a99016812f5b643d54077800e468c93980772f0e532450f4077800e2e0c9d480c300064d4c2c9800724e62e0ca1384c910621fdc27a873b0c5a05940c0807701ba2c1481781cb281e3b4203bd3530b2640a40e5882d0eaa1d2c41894271012075c21a8e7516ba0a5c0148027004a021c3ec97c90b76101c31780771cc6027c04b40c3800e062c5c18ed709ea0ed43fb409798ce3e32003c003105a4d4c00380970186075204bc003284e4d4c4168629000e202404b87590e9630645b7849b2dba662c3fb40c3aaca041c5b740978eaa55447c94007815e030c001882d0e96001c418923d012e4cd49a98755101204ac3ac81d50b26507c7b185bd0792102499781b505ba021c7858493203a3dc40658fe91e5e41c2061c003105a1d640038831247a025c99781bb0e964cd49a9941f0b2618a431585bd0eb6509c26488090c3a612c999807b061a030c8479079052a09dc6ba81af07421fcc50e849f1ed609120d7c3ef04ca2db485b40c3800620b43ad874b061a1d6499793531062164c3aa942710120f3c9d595510e423c2c6ba8a0f107a030a04bc0070342000c416874b266a4d4c4188209086a063c314862b0eaa509c605840b101218740ea83dd012e0c9c77792eb0fee1c849f386ff2aa20d2424981af077a241c4bc87b50eda1dbc6bb8c0f182a) (ReplayFast.packedGroup 6 0xe363ab87610af50cb695f8405065908c6311823086230f1413242318186001c9ef80d3038a0cb418885610ace1a64b4f861b04621f3c56083f708710cb695f860306f24a1c8e74311800e030c9ef81c5045e0bfe34d91ce84f71f641bc8ac0835b201c71480d3b34a4752061c623018606b4069804d05fe1a6428e969f000e1a3c3128627010a0cb430991cf065a0f7499a87f70f0e1c84202838c840b286c35d8340835b030c34c969f0359030e10280c3000e07341098270840b0bfc1ae854727ba030c003868f03ae0f743128627266a1fdc3b48787039a084c7958215041a03e475e8e85057a10141ff8459175e14bc13d40c386220bfc003868f03ae189431385b3018635740e682471d0a473c7c1869b30ba0214107820511761ecc8ec45b386220bfc0039565039a162e31091ce865b1ce43fb4311800e0bfc0e6835d0a8e4f741ee93351e561fdc3c38721080a0cb41888a0e87df283c19642ff800e0bfc0e6969f07dd11ce41c8c2487df041c2ba8f9c840b1fdc39c8e2f04090bfe12c81cc84670bfc119431190725f2a11bd7d72be616cc30d422da7a208d41164233a0ea284486a422d88e65f5a10fc22d0c0e08ca003c1c10342188c003821f04420f742c580d3062208dc1f7458b800e087c11083dd0ac20c441f7c35d24d6621c2a393dd30ba1fdc390838d865a09cc2978a0e865b20e45c54311800e087c138d85d239d001e31181c1000e1a6c416874b30ba086c1049869323e06fc0eb86250c4e4cd41388593018635740858e8511760cb435b91e884e3067434d882d0e964cd4c2e821b323e509c1f78f9300f601a495d87f70c361cec3eb85b31b920e341388388800f0684003423789e24f7c2cd4205abe6186a003c0070d3206b68e780b18fee4f7499a93df0e961d442bb857b2af21304cc540078c4e18942c58007009e081410d939d038206fc0eb83dd021602148e787f727ba4cd40588787035a3a1439a82bd0ed2101422c90270df208dc188400783760704003858b001a189c31281d70216473c3fb933501620d743c38e850c8e1ecc5b0923e8c8f3ef477240078b16189c31281d70bfe088c0e080068bbb201ca0d9334800f06fc1ee810b239e1fdc9ee933501621e1c742874b0e9a1da4cdc83cb000e2d84c438459175d173e3d98ef48b17164c2bad3df239d15b638b82988ac303f4b6a45418ae614fc9c44311a0da3e7c8fb831122fd14fe3ae87550aed0f2e4069486835b20341e581ad0fb114d63c491010a8914bebe5866d16c50cb6843832d1805149e0478a6687230e441c790a48a3b5fdcab2874f204112be7ec8497a7be102223ad26b017a357222ccba7154d0f6e41c8a26878f47b45bc923486bb4f7427680b130910d0e35186a70a1a5bfa1a0d1e90f6648c2139c27324623ec428e92268607456c8208c4a85b744ec22a914284f748048d9907723163da486b42799f2a147c29091fa84e709cc7d1851b1f5509ce28f85212445099621c823284b70fc41f28cd2846f3dec5ad8a7714d60cac11b8b1284a341a483283632095091673996fe846f08dc32a8d310e4634ca11bccff0e46340211ac2732b1908ae01a8900827f39c413f400794e222ea001c00326a6001a09ecb1515ca2be4c448b26823b097452c40d181fa50d2059c9bf2a01025e11b8d14812b0b6c7854007800e061c04b80b3012a162a04fc09f245102560c380948167000c00380b3012e0344bdb82512f0e20b43a59335267e17547c995fb1e16124c83940d1830e4cca04bc0070006025c05981c32cb25edc09e882d0e96072441081c32cb218a4ab88f0b037a2c1204bc0070166000c418809701a20d0408e813d800e5edc0c38003046a18b427a82da823b20b44048755023a20c43ac85d1265e1f640a483cf1955034600380d1027a04fa0d8c56b04565f4c01684a0827f000c416800701a21d64326874b266a030c0c3825a81a3000c41687590c9a025c3a59335000e02ccbdb87551062509c26488090b7a17542e88f93023e164c814814903a203440d890391ef903462c98b31205e034204bc007036e000c41687590c9a04fc13c8096827f000c416875b0e9620240038755038a0c3405994270baa17443ec813f06ba662cc25413f800e1fdc0a48bb529d902ce0018007048a04fcbc3833f11be20b43aa87590eb61d2ca1384c9030e202413280b305824f9c81f811f068a08bc03481bf061e094452e826f033a4342059c33f105a1d6c3a58303023a06fc13d80b3061d0c0e416874b0eb60994bc388df030e08bc13ac04d19cd099619f81c5020a557a12dc4f50c590916003800311be0914b2c81c3037a08ba122c003105a001c1228a5d1f2509162c98245000620b43a59335106210d40eb8755284e132400381871012297412d84f50c5a047c2e887d904ca446c0e88d75043e437436191d884cb0de41a1840884b755943a5933503ae1d54934825b043e06fc88d83c70ba21fdc3ec8d7507420dd418190dc84b755943aa87590c9a030c0e881490ba2050c20483430fb109161228259820e5b52122c003105a20c479c8007038a446c0eb874b284e13240c39565048a13d431693350baa35d424990dc848b000c41688310eb25d043a5933508e908de66d83df18b1001e0038181000620241ed882c835f0bec19f40958c520fe2003c007012a)))) (q (q (ReplayFast.packedGroup 6 0x1f5c3018aeb2cda150205dd3df01ee001c06181c700ea189c311862532d208149ef91512a2604a47858b050176021409098e882533e040d68fa081ef030c2ff80f70d1a07043278751266a473a07bc0c30382001c03a80c30bfe181430380f7038e04a4b4f8aea825303dc8e74121901a1f44723858881ef071c9ef933527ba17742d9874b0ed20c144f88b050d4a20bc20583c5080a07ea061c0c301ee04ea085c68d239d03de061925f0b62202c03a86270c46189400385e1024261a4cf493350fee0d749ee85dd075204ac1e5874b0ea21924302860708fa042c0dd80f682175e0c04d807b0062095cace40f78752042c0428e8505360af421e90291ede0e5c7279083204e03dc8614121818616c4a03864e8187048410280750186188c0908d5d0462001c094819b0376286c78591cf068220b40f481e50eaa507c5de8fcc8337188c6ae82311f82189c0cd81cd049266a45de4129818601d431181211aba001c2ff8607033606ec7c181291c420f2a094cd5d1e1608c4421849d210e1244094856e8337073454a8e951e15048603a8007100e67a499a874b0ea204840cd80b10ae22a540f5c601039a04ac1e599208337048499a99e9100e01d42ff860513e2066c0dac12b079612420cdc007266a048403a8605161a27c2090c7f70e424cd43c3874b27ba01d431180c3000e066c41681eb080a0ffc0dd87bd036a10f403b812106061b3c90c41eba66a1d2c41687210f0e4f74311835d000e10141ff81cd152a06d421d807703ea3ccc7fc8c4b199e354cc448a62836b101499a878727ba0d741ee8aef07dd066e3fb8721266a1e1c3a593dd00ea188c1ae99e9100e030c00386a5255620bc1e282f682b340bc8138af9163e2b945938eb9164504860908b3b1685048659d8ac281ef05645e740c380ea030cc1d97470241030e03a956527be030c303882d239d030e03a8007018606ec9ef8a950c463c2c07b8e9482431e148e740c3800e188c03a91512aca18942848f8727be073409581b50792048203ac6250186035406185cf018608140618075027761a48e74121905e473a03ac0070c4e56e406180750c46034c0e683cb079217fc41891ce80eb188c06980070c4e56e40e6818f01860f74090880900ea3e4c417882d08164aac1a48f0b108639ec1de883d1212345469b8d2310a6606a07bc843107a491c6914075800e189cadc81cd20f218942cc8069211e188c0698809025600c404387f70ac20bcc28b80c32a925d9407b8a390bfe181c95580751e1635d471f8f0130ca02a402088692d8a3f12090c0c3239d03de84787f72e2e5524bb28a01098a03dc204838906ae32b207bca39061606d43b1812a81ab0814ab840c38c4a201c9ee99e927be4cd43fb859b0b261d2ccc580fd016213044b6409384ae394a03bc23903d6109c20d8ccc801b189cc744007801a001c0e481bf0d1e0dfc3f9862300ee0eac7c08ac10a3a3e1c6ae4077801a001c1bf86232fa6048495f80770ac21a64b9b4077801a001c1bf8623257e07140df822f01860bfa006c62300ee001c00680f9040e1a3c10a820d18da071c026818d03ae178431287f3010a61741d882bb01263a1c7c0813b14820f1c088808b0c66066444b888d1372473c9ef926b0d56066a049c625042a0834103804d0e2a15842b380d50c3637248bc82d7095d01de311800d000e1fccc3a80771f023e8410f809301ee11d405f93df05fe06b210fcfa11f02073411081ad8d5e0f1a0cdcb61215d01de006856101fa066c7ce400d8c46001c00681c70fe606b47c0813b037661d474380771aba559422c4077800e1fcc520808b022261d403b8f810742075c2f093dd06ba4f7c202926b07fe2d84507970710d2219444688951372066431983c70d32181c7b590ae835b189438a825903374f7c102400d801a06b4003818d0c4a1fcc1d58f81038261d423a821f04463f0455180bb010a0ec4204880d078a066a111c21f100e4f7c99a840507fe1d2cc8a8153045e0c44c874153a5565b745ae81528337643c955822e801b07340d6810b001a001c0c686250fe6367c1d58f8102763e840b781a1033e066c9b582231f822a8c2a38f87010a08b429d840884473fbc3f98f8107424f741ae933527be101493589f11ed6575c5b0919b23ae45b450791e729ee171c7dd419b833e068400387f31f02088c10d82711f822a8c2a3819b046d09c699a874b322a10e20d6c4f104e23fc429895712d3e070434c821f045e180c304838d035909c600380c304e218840e6819f0342001c0c680c30fe6102c8e78f831012509cc8f99150b1a264485195610a723e4a310c69b000e030c8e745cf8b260816b4f91ce81871fcc278880733d24cd49ef874b0ea2166c2c9807b0d3215ec3008910800f188c06181c70c4a173c06180070d1e188434d991f2ae20814ab8847521c21b1c82791288c43473c2e7c5cf27c664522e7c0c3038e030c9ef85b3000e087c2e7822f0c060c442ee45cf800e030c9ef85b3043e67a440392ab078a10e22d9c40729f906b611283110af61d543ec40c38c46030c0e281ac8463173c7a641ad835a001c34785b31aba08c417f82048b67030c297d9e90a3b201c71441ad8462030c2a395650baa06b422cd915239d08c6061800709e208c438a8f9d0b2601a407e8699045e046c6d886230659) (q (ReplayFast.packedGroup 6 0x6454c2e96430e961e3420582d705e60bdc60b8caf1b9a30c41d1801b0652638a17bc3dd080a0bf417b8351069a30a217ec7210fe60bf433582fa85fb30346508c5726fa365217dd3b5237e119489642f78b421fdc9df83a129560bdcc208c0d194230c46ca42f7900a25a44b7932b0e8a63944d98c1d0fde2f9a179cd351a262ff46489841113e4e1216bccc919ca33646638bed18fe200c2d098410dae0a1c3f7896b32ba2364619947308062e1a0d4c623000e0b5c0d4827a85af61a402041a98352010400383dd03f70a7442083dd000e188cb4f81fa853b332459492471a9234d40c8866f24f649245fe41a98c46001c0d4827b9b7207764208d20835306a4c3980408353010400383dd01760f740d484011082590c6788c2116ca32dc00d8ddc83532104b2180df99e2308463b8cb71bba0e8c61840bb99922ff469a80bb30825a7c68940bb92de4cac9c28c90808301041ff91ce808315d4311800707ba473c20380bb0b6261d492f980b266a4f742c9874b0ea261241d4827b0c9e199c3038605031e06ec0d281a908fa00c412b843b08d21c7c6ef80df0082077441489d324ae517c41d8cc880832d5cbe580408177101c2028623000e0f7430e80bb13b218741ee80070c46101420380bb107634d468182d7136d02ee6a58dbb19e6374c6be8c7917a60d343be82c901760bcc2cb829d1d06377c7598dda853b1b5c48389dd0f36308a05dc7e509f6168432a829d0c7632049dd8ddb08fe02ec3bf95be85e74c8c65c42d785ae104c175c42917f90b5e664841d17d90a76336866b1b3508ce4f48b2f16661dcc5484205966e2a945a941fb9b7230845aa8cf11b32374416584270ca606441df41eba4b228a201dc777007506be3ce877d059256f43e1932b0f7e4f5a0a6d37124a5042e56f883715b502e63298dd0801b195c6d44007801a001c05c840524d648ec97599fa8173001c00681eb0eba1d34002847f0a7a473c36e86df0c4a4f9c311875530ae02d66ae80b481430a742a1400d800e003404ec407067d00361028623001a042c006827b0eb2615c8e7400d835e001c04e81eb001a181c6ae82331e161a94404833f267e0fec0a6908f0142453c41584930171003604e8007046606bc6ae91cf267e3c2c0fd800c835f06bcba391ce835f02740d7423383164cca0d7c1eb000e532419f933305fa4f4420083fb0ec21d64bf98ac1213102760d781eb013a0b5a06dc5870b0a356204ec00701f601340eb85e11dde5e1c19f80db1bfa10041fd8025033a0274be992e71aba426410682130466312c5d38eba85af06bc0f5800730ea357419f840105f60b7477794c9239e1a6ca13927d25d6124c8ff9231202e3ea48d891890112038c12580a710d222e4a6e86bb20ea07148ac41af83d606bc003429d8a0a60220d7d1cf322a06bcab2427b8b6219220f5c00702123db43138134801b5f9c00690df03c2407a0eec1eb085e0772138c06919d908e62688ee0846f03f47ce423588d6133c2594231925212ca117c19108f508b64218839165907a608a81e88447386c6ae4221800a11fcab891d50b25087e2d89266840f20e441e8d7e83f720245de41f58cb23aaa0f5c42115e9033e07480ce83d305a443b41df808a2ab20e6c29d2a4506d6341889c83633b9c29f41ad89d62bf20d3c7390469066e28584ba82b31dd4c0a415387ee383209dc02b0c1d04d627882ea825310b49af41218d32655207bc7a116e503563c18df681a71e6438740c38cfa17da05dc3df32ed02c63c48e0a812b1d944ac40758b2655c40694041b0ca01047e281e31fb500360f281e91f99001e0588205016204ec03a87f3001a02c40038095038e544c0e081290c0e2b9a04ac00d00ea1fcc31180b11f820eac31386252aca151c7c38095105a20bc2ff92ab13220dc41e290572e65025600380750fe6003405d8f80801b02c431280d50162188c00680d30b9d003600386272b72030cb4f85612ac2001c03a8809001a02c43f9809510121fcc2ff89108187473c058c0750fe64f7c99a8751016216c492f864f0b2606ec28940b18c4601d49ef93350a5e67a440387f30162030c0e381c102524aac1b883ff02a5030e03a87f301623e0499a874b000e030c05d83ff2969030e05893350ea21d2c00380c3152a27c4302857681874cd43a8874b0c4614bccf48807000e030c2b881eb0aed030e311852f266a67a440385ff0c0a27c40da81cc81771a9435683c6816301d49ef93350ea21d2ccf488070fe618942cd807b122217fc30095a880eb188c03a852f0276030c31180750a5e071405d88092d3e02c43ea87d32c1245448438d5d0add02c63118075037e001c0e2852f01762024058827b158217fc20080f68187188c03a852f01861fdccd482052da9030e31180750a5e189406a862300ea14bc00381c5037e189405880bb10125a7c2c980c3105a3e4c0d882370dee04d407bcf0b1aea069a061c0750c4620242ff827a8177188c03a852f239d02c6311832d00eb030c0e080f7000e030c0e380750c464acc05d80b11aba286c10295131e160d040ef81e91fad02c605d80070186071c03a8627100e67a42d980b131d22c12058c0f7266a1d2c41680c3017616cc058862327ba499418287f700ea001c0e3840507fe1ef421d8158817703dc00380c3038e01d49ef80bb0f9e) (ReplayFast.packedGroup 6 0x11fc36e869f015a3d7c3fb87af33da0df476d99950a8102b600286df0dc264b47a184cf009602b401c87f31e0e05d49f482ab248266b40eb8edb28ba0e5473746a581761b1c3618ea48d3f3aa42338ef28d1f1b7436f86268d13001423f86dd106e20e46bd8bd118ee31d46ec4677800a11fcb23962d0dd258ba326c64d0ff1189689780050dba18921bec00508fe1f4c3e686dd05760df4811427b84f66542327c0050dba37ec75b8ac51e4d1936b1586dd0dbe67743fa46498d4210d434f46478c22058231fc00508fe1d3437182bb2f1502ce05989bf29fe30d2319c00508fe1b7436f8ea91d3a67c4b2388151bad189e15e998c8c4b3a4474e8def1d1e3ab2310c06f00d2166a30bcbe317cd18569ea91851489183e6d385d8843f1a9410f86a68c0b4f7c9ee928a800f001c00145dd860e62ac18645339b2614ca2c4c5dd0b11180641080410ff10f6e30c80530c01042e1ed810a85430abc15045d78c2e0cdc2eb4391a0fe0e4485d46018c2a1f5c6e745f98b52185a2eec3130bb9153e8d391c1062a401204fc09f0a96153c80845f785c6099a2f4c329178d178e39992688bbb0c5c7f545cf85a237222d9cb5917b91626af68ff68aef312ca48457580f6396a2b7c789144914ce29985de8ac335ac2bf8d8e8a831c346ea453f8bc617a229ec2630eee0bb229dc84318f114e629c8d4f0b0e362229cc58529a914c62c9920e8a5f4f7c68345218b260bf228ec57f31ad146e27f93bd127a25ac36485f88a2b350c1438bfc8a272d8c69a450b96c6305a284c6d70f362772282c7f113e913463bd9320898b121c66244bb8daa49c223bc28108ed11f6399847d284902de3c480b6895f13fc96893bc893b1f7c31f44938b5a514a069c4ad01a512466188463003511f69e995f488f70e8c1a584152fc111d63f88351136507ae21481eb137510e624d8de6882728a492c841285b710e416d400981ce002221cc43923ea11848e540b9a10e3cc2006c00d0cc202e2232c14702920ed209fc13f2dc209fa22dc7d50fa6399219ad9a31c962f0c2cd41f38b0a0cd2006c00d1b7107be0f7900f218a07b487d41ef83e63f5c0f78fcc885f34b466083e718790cb6217832d07c60fb457b44599e763b4a172c0ed05560b92222c4eb28810cd6684861f1a150b961728867066910f621e8aa9087a197c546407780ee2c0c53b8b2c888713bc742443d8cc2198c542443988b6115c8df4311862244f48ed913086ff0dfc69786711a2d10be57c8b2b07ce2c52007c089001d06a60d48fe1309d0b9e173917b17e2471a121c16904851076c6a8ec0882710a49ad44078f124474982854505aa0b447884403b1c25bfa1f7c78530750b5e2d585d881b7036c16b43cb8daa1f8466b42e787963e3c173916e87970b941708f84878f3fc40ea43c58fba1f6c3ef8c5c860b09ec6ae430386060c121dfc8051c850ef641c8d34876320e466443a9907231121cbcc3f280a30da1a0c8431b8d0cb658d83df16010bf6196998685f70bec17e4305860a0d0435a86b924590c168af91630d62456216dc2db22590c0e182830287130ab439842fd85fa1acc35d915e86ff19dc3398d0a86bb0b440184341a4621b2c91b432d8d861b1c35f915686230c44222844322410c468f7845522490bee35682fa86070c0c35e9160860b1aa435786ab22ad0c0e36086c5245d0bfea6492ea85fb48dc366916285f71afc363916085ef0bdc33086631abd0bde6bd865f1b710bce34d8f7910650b5e6be857f1b350886550822122710a7600285210a36380a13dc00508fe02f48ea4271920a23a4483937104c608ce929990106dd08be28a86570cc633f20f9c1f303ee4222110caa122ca60c2102d247161d07ee63b865718d106a60d481e303c2403a0d4d0c503ce3f3203ac00509b6133c7a3404180ea67a402040bb9e961b3c754407580ea01040d4986f017506a603a80410c46189400380bb0eaa4bf41fd974b0eba1d34b4f833f045e088429e8d5d1de62d9442082f31a4101d602080750eaa615c05d40df847e2d1203ac6250c460104ba5875d0f9a1b743a6800707ba037c13d91cf053a06a433386070d2e01d429e8d5d03f608fc754984b038e071454a81bb04e107ee1028b488353473cd23804081bf01043aa9915017753a4a5c409d809a014c2b94041813a0fec19f8040813b02740d49869017606a4311800707ba07ec13d40bb808206a419f800708020f74b21986d0176210406f40bb8c4602ec69041a9a39e027604e804183520ffc0204205846608145a0404183520104311800730de09ec0d48041000e5a7c97d822f32ca0bcc16b88411b323084c20896b11b20feca608bd085e70f746a48d351a262a441fd949c85af21046e8422f845e19bc33c8d8e845f2d243358b3e835308bc02081a90c46001c69098690c465a7c6c18cdd1e560f746d4866b05ae2d140c88469301e24244298f1527be357a16bc69b2c86304417d8ca71b660e84618422f808261a402081a910125a7c003861d05ae63c433392ab06920bcc1178d351b1e2d2460b841107ba639448388d91286101c9ef94c1276e2e92117c3dd0ca60bdc1178411081e2bc2117c653045e2cfc5789841113e639217bcb29045e109c5fe42f39992339458c8cd90ca64f6c11f896512e61b449ef8e8885af3cacb4f83dd0d36))) (q (ReplayFast.packedGroup 6 0x50b4a0543c78e661fd21d5c0fd281104fe36b82cb25c50016002813e871700147a84383800a627a136c00504d90df600295a286ef00141bb4373800a3b721b1c0051c4d0d1e0028ac08677001451b430d800a4a1a184c00530150c1600298e886030014bf942f9800a4bda09dc00502750bde00292e485cb00142e942e1800a4b2a095c00502550a7600296e085130014b654275800a5742093c005024d09ae0028bbc84b700144de411f800a047a11bc005253d08c60028766844700143ec41fb800a20349d98a37322d07a623584b2805300a401785111b4502b63e480ac839309acbd641b1867e5eac17f40b58ca602d206ac80b01a9063622a82e4801f038c007415d88ce45720acc675260104e63f08158826b1fc4462412d80822e82085c671179902ee3ee89c6816b1f8472840ad8fda17f203ac67d1279010e1538138802f08c44274011821213c46fe4005802e001423f80ad0e9a01a403785db0086004403a874d266a005c026804f00de1b740e181b91b264c5c76b8aa30bc23c847458e6f1c5639240f68a1106be0da48728ec2815b01d43a69335002e0044002847f23be02d405d81b7262e02b42de810b1576195c14e8a868217005c0298237009a00147a18e2b1e96381c2358a68815b4c5c021801700a60134027806f0022001476b8aa3015902ee021801700d201bc00887d31b26074c76b918d32d102d6002847f23be010c00b806900a60074026804f00de00440e181b9017e364c98b83051dae02b67458f431cde38ac7a585e103da3d6200bce1b00ea005c00880b5031602b408384f1010a1d34410800508fe1f5409a87f7056e0af4b6a85db070a070c0dc8d931c763b5cb4f94b9017620e40fd40bb9e423bcc7838edb1d86392474582e1051102d63fc8017802202b40838016815b004405680b5140a1fdc00880b5020a005e03a874d1042005a05ace1b00ea387c05680b5000a11fc8ef874d104200443af87d505ee0e1418480bb0386042c14e8c4d11c6096c3618f1882171d7c3a683090faa0e147908f071a223b0cce3836316e902ee3af874d06121f541c2800508fe477c6c98e3b1aba3c847798d111d860b845ba40b59c3601d470f80ad0fe6001423f91df0e9a2084008875f0dba02d4b2d81c30612057465e822f08ba193a05ac74d1042004405a80ff002d02d63af874d061a1f5436e87f30c7e208465e838b0166193a056c00508fe477c03a874d10421f3422d8e1b1aba3d5c3648f4a80eb01d43fb8043008200440e28d930e9a4cd40089273002d01d60218041002213d40e28d931dad010e3fa87f900221d34cd49335002f1d542c594ec802302b4cfd80ad002e1934002803908fe1d340c687f3057e208417c965b016a13c408499ed026a385c50a9379008601d43198011021605a442f884f111e24a405d8149234617840f4812d23aa06f498b8aa31d1504b62ca8549000a468c2f0843d13f23d0a085c6c71cdd02d605a82f902921d34002847f23be005c410812d1086072205ac64d0fe61d3417c965b002e208405a86230362042c001827b044506c6326818d015a1fcc00b874d10420be405a862904ea06c43118755000a11fc8ef965b1c362bec89781d10b1a1a844168689297102d6002847f23be04b4c538e1b01690be600b80ad0faa1b7437180bb07160be40ea427b90822b6a05dc0ad0c9a063497540ad802e1f5405680bb06020e143fb86dd0dc609ea180c01701765a04056800508fe477c8ea81030c9a13c43a688210ebe1f543fb963b06120c040c381bd1d0a0f6429680b306763a7477e8e7f1d9e00442928e608603364c71d8a2d188e387c4df8e1b040a3c8205dc64d0e9a1d540c680ad000a11fc8ef84f123aa005c41086e32ae2473cc8f882d2d3e000cb11856906e6364c2968143037a473405d89ec85ef1b7436f86270fed088e36e86771a7905763af874d0612001423f86dd1e423bcc7af8ec3332a3f5205dc1d702ba3222056c0170c9a1d7c36e874d015a088c3fb965b061202ec2788ff10c4a32f432786c7000a1b747af8ec31d1e381a05dc75f0e9a005c05682230fee596c184882105ee4c5c05d86c7083a675c74842f7acb606f405d86c70c49088e180864d002e1d3441087f32c12585c05d8e1b045d07268d280ba815b005c32680ad09e20f1a056c0170e9a208405683ab1b2604b617b80ba815b1d3400b88210c9a001423f87d50dba1fcc27a9627070e1a3c71d964f188a5a2400191ce802f001423f812d044602b409681c90c9a001423f874d002e13c408485da802f02b4096864d030e005c3fb856b25d5005e32680410e9a4cd4056812d0392061c27a903f0c5a02ec14e81bf002e4c5c55d8657150d08de00284cf09ae3cfa096c0ad0c9a01046c9812d22a2277c11b87f686172e0c1a3423789e20dca096cd93015a1934020874d266a468c11b87f7031a04d409642379b26193402091a30e9a4cd405689df025b386c6ae80ba815b193435284f10082001423f80ad0fee0dcc6c98223046e188400b40ad800a11fc09680ad044707248ea40ad825a0e0c3a69335015a1d7c0e4830b0446107436399d4844706fc98b412d8c9a1a9427880411b26468c31681810446001423f91d5038214b409642238c9a01046c991a30e9a4cd411180ad9de61b7c370864d008264b47a18ea9000a) (q (ReplayFast.packedGroup 6 0x2c2035c01d1c0101a600e8dec80a700749864051803a36ba027c01d1b55013600e8da68047007404240218bae0d0a00fc7750d4d007600e862127be3e0c13d8a74803b007400f884310722a0a00fcb4f15bd007600f801d00422a7404e89ec804300844218a5f0d3a2792010c053009a15cc4218a5e803b01ac03481d704920074029804d153a29d44f88841266a2b6a00ec1d7003a01ac034804d009e01b40378345160a31445ed800305f9007e00f8f830f26007419e895d1086293453688050dae4f7c52d8a170ede13dc1658749249a21544c1831f1485007e00f801d12ba01a4028804d00da2b345288a7510822b6c9ef8a8b14420d142bf8ec508be1244523401f803e29d44208f2b15b5007e7958f82803b0f8c1eb833d003a008400f807103a22782010c06b00a2013c03683d524a20c141da89f3240d007e00e83e3067a2574026801f13d601c454c80c70b0a403200fc01d07c60f5c19e806900a201b414391ad0f660d148cc401d87c60f5c19e895d003e00740108023159a288414382d500e22a6a1f1c3d712ba01ac034805100da10d41a283e3159a28844f68a75050e0924420823f15b644541ff845d222d0f8ec458f8287af291c4218a42867b0f8c19e8a47082a29d219ec3e3067a0f5c20d842d14850f5e205882f0eb60f5c4f1841513c90f8e205833d144220bc3ad83e313c20f5e1eb8f8287c7102c510807103a328642c281d0867b0f8c19e8a5087c720f41f1409d8d3a02721f1c3e314a6284c028804d2cfa3cac1fe845314990f8e1c68a23084229221c6c40b0cb50cf6510840f14e90c16034806d24a20cf216ac05300a201347f691ab0a9a46b20e8c06b00d2013402781d704921a7a0d9c7813075066e3f781b2824f16c440589c0813f027c915412183a262ec0ea40318f4a60a4a5784f525f20adc1f198bf0302021416a8623060a164471192652b520e340cd850f024e09ac111832d00620d6409043058ae25ee43b0830487c752bc97c82b70f4a14343f9882d085e388cb7d83e28a1b180c9d3442f8ae21d441f1c601239d08862818220865b37fc11142d589825092110c7890461051e3c4823105aa173a06aca6b17ca0882050c7e53069025e1f180b307ba163c53d80970d4a473c34880d4812f473c0a38e4b012e14341f186ad0d8a163c6828c47069a29ec40280b31016656c34887a71a465a7c001842f0b3e187c05080290ca216e4222815f06ba3bdc69f8487133648942fa90c881430f8c2c786ad012e656c69186c5188e051cb4f842f0c3e000c3488e4b03420694196814b0cea0cd40504147812e473cb4f83e30d5a025c8e7995b0a1a1a44c9797110b1e348c3d386c50da2341453d80b31016000c21786d30c3e19d490f832d090e0684a888d3f005216e41ae8ef6812f0f8c35686c50da2163c2c991cf012e1a34001842f028e348c8d2861f2459051e34a8a7b05ae050c0a3825b05ae0bf43fc99cb036e566c1224097a39e0f8c2c780971a464fb499740978b260f8c04b86ad0d8a1b442c78d050cbe326c918842f0cf261d419646d3800632d4217458f87c61ab442186c481ab5ecca2286a50b1e559cbda87a701aa1282368cc1f07be410a362cc7707be3522356c3e31eb633c21f1c84107c60f9c3568cc88d7b1a54ab446ad87c60f9c73d43e3988e20f463b83e318891aae4218c688d4f168427d94388d4b5114bd984eb017a5584afd8b710add104e1a887eb08251a7e80c902520751a3e0c88f15113e3a8a2ebd3350efe1e1431188070bae1a2619d93b28cef073c0e980ff0491196ea2b93348baf16a42eb464f8c46000a24ac68d000504fe3cd813e84ef1de413b437b8dee0dec1c582e51c5d067e08d819f02bd0f361c095ee86f3012448b4365ab4253ca129c379044508de1ca816929f1068e04589ae833f180c144418589e63a1204dc09b2a9d02562b193d2810302041fd80952b321e240cf8027101a125416989a304a6068c11b8d6f105a09d41e640a1a4060d9483d408187f6025416989a304de56640cf8789260e125417c8185014202f404040a185f24c1c05e83fb2bfa0754a8295bb0ff902060ea80a101024cca0c2c3fb260e0b4c4d1826f017a068c0a5818527865f4c2a395fd0ff912563ac93d1260e0fec16989a3057204241a240958346193c04a41a386b6068ca0e4095817a0fec16993b113464c1c15c8789012a53241a2814b020a57840e584951f6d193e16983fb017a38549d843c58ef20f1440b463f8fde18fa0f3c1e7089e0c5ccff464d8de61edcab384a08c7f1e6c14387108b07064434184ff0b05162e159858a8c67043c2e3813689a31ffc268462787d6578c9c880188c4b17fc00145fd8d0e240a10fc21f2f3117a640d94a7172d176e41d85d39072340a2caccfb108635922c6c2c9069a0f9475745618ac2161c2c28d508b174f545f04451967a30220aec15d0b16113422891208b1705748998463224915aec9491268a831e4c4cb452d8f9e17621aec2d506b90ff67e183fc8a4b12b403a45138dae63da0d7c3e5035d144636b94d7115d142e1fb944e87c70f8c1f68c328643031c46c894328c21ecc190446b83221f741a683e7102e196c4e1874730f5033639180cc88b7144c5b185e90a151166403877f08b111561ce8968887b054464940d38fda034a20ec123274a) (ReplayFast.packedGroup 6 0x65449c85230a56137c07781f52cd10b360cb8aaf0b22005400780b5026213ec4b286e904be1b9c01b834d05ba1f8c37286d5100618bc2d181331166197412685f10c82272c2378193032a24e442485230a5621a4077966883eb21a448c884908de152c38484b4832f164400a80b5001e04c43f18659032d04c6935834d0fc61b546b185a10b2e1ba437386e50c5e35fc33283e708d6205c59c89c9129e1724098874709fe0f046ac86372f82358c6bf86651ad21a64309922682630d3440185a10c5e19941f3881713922594390924b0a7e35a44018c9f29ae35e4a57866b1ab102d609882cb180e07d44b28131059a0b3c3a3873f0b220d343f186e5016a2abc555828f0cba0f9c12689cb13924dc447486f106de0dac240817105da044c088864085db212cb37428f8c5e04ca098c5910dca18bc09885a107fa0a3c4e182ec851f04c42d083fd0eea13ec5558aaf0b4e16942c8834d002a1f8c37286d5100618bc2cb8997026619741f38cb1102e0f044e4819511d231ec1b782af02e204dc43e88bf108a2184383838f06360a3a098c591069a1f8c36a880303ea04c445941f5801e1644372862f12ee270c0fa949705db04cc126c65d07ce0f120facd6303ea49ac6bf41f5869a0f9c9c941318b220d3400787e30c5e165c0988d6324d635fc1f387730cca0eec40b8c9f13920e4c4748c7a8263005437286d5100618bc27d8775132e1c0c09880b50267173c6de41318eea200c36a84fb132e1e342c88965069a005439087e30dca19741f383c50c822b2c4e589c9032606549b888e9292e1bc41b7836b155e36dc2408171026e1c6c43e8281049a2112007c0150b221f8c37286d51006003c5b385a103ea2a4c5478bad19aa1ddc131834d07ca0b241b083a72342652417682ad02620d3c054813310d20dbc55c88c311d6239c0c993710b2e22cc37895bd09062124430839906260f6a1d3c3e5069a098c39087e3119a23a49ca836a82630b241f2834d04c61ddc2d087e310ba213c43488bf074e04c41ec82ed119a232449388e9077e165c1b583c12b7a06541c9822b06460f6c3788863090621121edc70b051d0f661a780a8874f0b241f2834d04c61ddc3f18ab91c62065405443618e5235f21a7c3e5011614042c741f58dca003c5b385910fc60b140fa400f801e007a162c26304ef1dd405a41f58caa2efc0cbc4530d6e320209cc2630cb20f4c617897d031e24ec4a98138803f341c4218d7c801f16443f1862f001e2efc0658d251b7a098c1f8865d28e227244748a54801f1dd42c8800f098e2e72007c775002a1644307801f001e02d432c84870eea13ec1b48c6112a224e472a8522803f282c5038659090e1dd427d87e30dca5f7461781f512d625a413084e11272253c29585230b7203bc42c9357014e02343d4999a801f183c2c880150eea02d45038a0b04ee2f541ff8659090e16843ba84fb0fc61b9436a8803001e14ac49b8935129e259463085c9133e0d84333853f178a184c905400f831e281c505827717aa0ffc32c84870eea13ec3f186e50daa200c0528197003e148c30e8937126a253c4b28c61133e04bc1b08667039614fc5e283db0c262a943378f7f001e401a0cbc08b04c2097c0c784870b421dd427d83b70fc61b5440184df01de029c43488651232217444a83a7026616e44a5895512ca23b44cf836d06920d3c1ec8849032e0b14237867f0d06265c38284b484ef1964243877509f61f8c1f6881704ee272c4e493711272253ca4b852b2eb616e4130808b09be03bc9b3460f8eea1644263c2630169081e9358206802b005426388431a0d180e33f86428c03194c4da4015898e16443f184fb0c0219642c380148c03131c31786e50b9e17d641e8dbc898f131c6dd45cf819649ac5b344c79afa16842c887e309f6196456b84c70d6200522dcc5a10cb2121c63081730b911646631859118a61b946388659286e1adc00f45918d66318c6408c5288930b241a6848707a63b2c4bd89770892619a2c7c5a105920d3455c83c1120e24249b8885324a6171c320457388fe494a1adc5af06b6088a195c64f0ff1032ea14832b019627646dd40cb865649ac1ff8d2118be2eec7958c11067e206c0658ca71b5a0e841a58626865749ac19588431c723472195c83907c6210c5c88d250ae6233c3b586d517ee1e54163832b13ba0ff43c2881f2ba60f748d08c3a8ae72e443b586d51006201c4ad857316463cac19f8bf70f2a0b1c195858f1a12161427f893f28c1163e591969f1a320e0c643815118aa1b348454573886a196a2b8c84319c114c62988843296d14c673d8cc88a1f210c66e450da7be148225ecbed10862faa168c2d12fd112463d284bc88bf392c181445399021acc00f4439823e04ac0e5442f8a9219ac298441f883e52ca20dc5db1a0d105634a9340880f176c6be43fd99f2210c6af43f587ee02721f1cd1b108636a2018c4c100610f5e0c081d0865b0f940f5401d803a0cb20a3c01d028d0f5600e86a481030074040435d803a0d72014c01d0051004600e8010876b00744974345803a183a19ec01d08710c7e00e8406848b00741224305803a5f1a16cc01d21a10b5600e8ad0816f007405b427b803a0fd20e8c01d1ab5054e00e8a04816300744fb409d803a37ca042c01d1c2501c600e815280df007416c406d803a))))) (q (q (q (ReplayFast.packedGroup 6 0x213c43a80010191002e14d807f00f6014c74d84eb00a23b8c36d86d9274a056c0b094771cfa009408681251c7a03ec01a8efb05aa367c7928ecd09c2012406b800b1c3a04ee047884480a713ac0288ee300ae1b6c36c817d1c0a3b24083829b1cfa014ca72944d28ee009408681251c7a00d407d8efb05aa367c7928ecd09c2012406b8e1d01ce023c96b40fb9c7a009436b86d501f63c9415e81851d6a3b341b3954b062a035c70e40fb804a17846f286d90dae13840ca898d125212cc09d8f1280a73b2473e829b02fa014477186db0dae083c1068f0d1c3a039c18b823d10ea230c496828b1d9a0ad42218efb032a3c92028c6db0dae0144275810900a63bec0b68e9b02fa38140348f3705360ae47928ecd1d6a03ec78d8195131a263c45f88b7051a081c1c78e3d1e1a083ca3b40fb9c0a0ae475a80fb28ba237c1078ed71c7a3c342de844d1eed05b602880531df605b446f8e3d0d9a3c6c1eb917505360ae473e816f1d6905b602880fb02bf1b3478d40fb83020f5c034829b05723c9412f8eb480a70afc12e405180a23a6c78b80530d963c6a029c0511d3603ec77d8f171bca0604276815f1e4a0b0481f80531c3a04046fc837d0db2178430386091e463c4c244887b2e05057e0c080f300ae1b6c36c82af09be05dc75a82b9004620940808e1d1bf201140199585011205b4422810d02bd05de157803702da45d446f8e7d1c7a05be120820680a303ec77d86d70daa05dc78d84ed02a601440b78f2505420ae47668eb504be517446f820f041a38f47868e1d06ce0c64aa5425f806e1b5c36a816702da23f44984177820a05f407d8efb1e2e015c26e81771e6e008c766829b05820ae40248f251d6a065401b899312e2019c55b80e91bf221b470e417789ba05f436c86d709de138c7928f13032a263449484b32f261784b848f2281f73c5c6f286d90dae05fc15f80fb142a32942768f1302ee3a6c76483631cfa3c3419d8239041a38720bbc25f1e3503ee78b810501f63a6c70e826102ee3c6a130c17f1bca1b6436b86b91e462b1cb638607045239f40af8f0d047200b478995a53259097e3658f1684bb13ac0848a14849b13640bc42078db61b541b38268833f1b0474d41958dae1b5415784e10e5905e636c86d50b8a12320bbcf17020a05d63658e9a82e713c4316416f856601420b6c6091e26012c02b816709aa5c920b4c0f301e23c5c77182b303a1059e36c86d70bc2182478984d50965059614f82a31dc6054c79240638db21b54246848f1406133428b87151e2d018635c8f2280af015c74d81691cbe05bc71e811b02ea3bec0bb8f1b00c605946f286d90dae1b5446f819f2a7617842de85d51e265c6c787405780ae3b2472f8167036e38f202bc05b00c61b6473e80571df605e40b8816b1e3638f472f8a5728ee237c79181d7041a17843048e1d1e2601662a9836480af39f40b68e3d02ce397c0b98f1b0222016402b86db0db2081c6fc80ff00c22634422808f1c3a08340ca40618fe63c9403180610dae1b5439642079cfa05b471e81731e361fcc792811100b2015c03180610db61b6436b86d50116211c4c7872c82db016c02c805702ca379436d86d903863c7c6fc808b040e093472f816d022a3c6c42288652dbe10cc787424d838637e4a3b811b1db2075c1068f0d1c3a4bac5678ee31d6a0b8c7d7420780b601841ba8141032e22e44348206832f1b6c36a835f0702065a103cde503863c7c6fc808b01525b7c28b851f1e1e3c5c1728445051107d60e18df8835f06dc73e419784d23ad20cac0d7004a4d8201fc03f242102b62ae81510d0e12b405641339e56207400382fc8263170caa240ef885606ba05ac42709fe1a0c0c892790f8a1ee43df87c73009029e3d382f8801f473c9ef800e814b200c517408d900613fc2a040158dca18bc09980151826337c63187731952195c7224015802a36ea007c00f1b76003c0468cdf002b18bc06585f4801f16443f180b50cb216842438015001e04c455983fb05a649ac32c84870eea13ec2d082dd0e421f8c36a880312a2252c9b8893927b22594a4b94c70a461d2cbee825d04c2029404580ef031e0c1c053941d2b3221a41a4892d11664adc38d81950e461fbc65c41958eea13ec32c84870a46137c6f0993d0e5d04c6007926b016a023467a813112a24dc449c993d19e504c605a85910b421964007926b011a33d40ca899f090e1f8c37285cd0b92065c49b8939124e272c0989496832f1964243877509f61ac42914195890e1f8c372896b12d2214c9b8894f139a525c2e6813186d20f1205ac00f040e35f2046c00f002a16443f1862f016a1b9c09889c3011a358c9358d7f0cca0f9c40b408d8262270c4a58935002a02d4374859104c21b9c01b834d001e0b743f186e509f6093414785a10cb2531c63085b90b92148c077836909c2065442c93572cd2029c0469796832b49ac5704131802a02d4374859104be1b9c01b800f05ba1b944b2813109f6065c55781f5051e19741f3824d093a4fbc4e58193032a169418d41f5832e2abc2c88015001e02d409885970dd2097c3738037069a0b743f186e50daa200c16681f5116616942d386350c620a3c27d834d07ce09341e089cb059e0c6e49c88490a4614ac43480ef014d07d655784fb12ca18bc3e081330cba093432089cb0326) (ReplayFast.packedGroup 6 0x19402f84d909ae136c2678f1b1e2e3c94789804b1dc6014c71e806101fa040c70e8df903c23024b7b83150a9215b476640539112000472f80470db61b640878053108a075c0f08087153e3872030c0011cbe1b6c36b818701623a1477d995f1d99014e0008e5f2cee23fccc283a30fe63bea025c02509b63c9426b8f1709b23c6c48988870002397c02b8069030e026471e402580263a6c48e8889122600e40008e5f004a3c6c03080ab1c7a061c02980f101e605a40258ee31e2e3b3473e8011046e3bea029c0391226009478d80011cbe011c02b806700a6018c77140538002397c0238057122600e4033829b004a3c6c0558e3d030e247c0e88f1700a6387441284f51e4a68ec1548ecd27aa3ad2029c0251e3602ac71e8187124221a448e8929007203247898053020222d46fc40c98db21b5c2a684b08157244c44380011cbe015c04cc6331e3d018e15582ad1df61fcc79240618002397c023805703b207840f18e7d1c3a3c345d88ee301e2019c14f82ad054a3b347928eb5049e291202cc5ed0469012e07581bd1bf100960098e9b0d823c7a009c91d007200940098f1b0b8a005c71e4013924a231c028892110d2244c48e80390002397c02380570db61b640258f170026038408280f901fe019c7718e1d1bf2059415582a5015602247668efb1d6a0b7442283cd021e38f2009c04b1e2e062c49288c700a2247449480390002397c36c86d700a63c4cb7784b11e4615242a6801329c63872029c913124a000472f804700ae1b5c36a84e71c2e0a6c03380e901ea3874771903f11fa3c92025c18b124a231c02880250b7a247449489710002397c36b86d5020e13c40118ed70536178439682351e4a3c4c1da8e85009501460008e5f0dae136426b84db099e3c6c78b8f251e26062c0838185076a012eb7580459d9a3bec0e68eb4804b244c44380011cbe0094aa28e3c804b247401c80178002397c02386db0db2070c0db8df91cfa022c08a88448027000472f80470db61b6410582151cfa387408a813a8003009479180131c7a046c0008f132a763c6c3548f1e8003005c0098e3d28ee083470e88df0bc2075c0128f231d9239f40008f0f0db2133c02c80e303e9004e00b8ec91cfa05f40008f0f00721b6c36c81110096075c1068e1d008a023c4228847123a21cc1268f1b00c616f40098ed702e6139c78b96b91e25004e0008f0f0db200e400b8ec91cfa0444025820d1c3a011436d808f108a24741268f1b002624cc36b85e10c1208d4789404b802e3b2473e811100023c3c02b86d729ca1784025892b046a3c4c3048f1b0b8a55b4126404b802e0004787891f00c601262e38f1e804b005c0be80011e1e1b5c108864728ee53945638f131c7a178478d84d303d25a940bc401780023c3c01c86db0db23a6c00b81d7009238f40128f23044e08a410e8e1d1e1a39f402280e5011e0444c838845108e229c4399985081e5a12024c01703ae3a6c0008f0f1bca1b6436b86d50236237c2f080251e46181c1138229043a18343088f1b1c3a3c3473e8f1309b2039404781e91256246448f8875091a309cb5e85bd1dc63b3495f82890b15009635d8e9a802f3a6ca3b8e3d00023c3c36b80171e36136435a85c502f23c8c48e89131252221c04c97a11cfa04349818fd10bc207a47894017958e002a000c0011e2e005c0128e9b0d961ae478d8ac71e45009600b94e5289a04946f285b50445005e00b8f1b00023c5c0128f23042205d2012c0011e2e005c3588f1a802f009400b8e7c804b075c0008f1700a23b8c36c96c70246215c8ba82191e4654ec78685e11c3a3c4c18b970310f6282200bc0171d36000478b8025011e0122012c0171d36000478b8025009338741138060804b000478b80511dc6015c35c81e71e4608a4786401783ae000478b80511dc61b6c36c86d71d92083c108820d1cfa3c347918e1d04720c5c022808f1e26033ca9d8873021a046c42380351c7900060288ee31bca13ac0008f1b002e3a6c7028ec9053639f413581d7041e08347868e1d062e039c04780c910ea246445c88c300923b3415a82b1056e3bec75a8f25040e059c46f8e3c802f000478d8de504d6014477180f100023c6c0c084eb03ae005c46f90810c5a38f473e85bd20c5005e0008f1b0c0e002e35d8f22800313ac0288ee300ae014c74d800b01ae0004a3b8e3d01f605fc77d8025055603c402584d3002e217c2f088830c3e058c08697a0802f1b6436b84d3002d03eea3b8023274a040c0e540d7806a00cc71e8df902f6040c011400180023c9427080511dc60ab40298e9b02de0092000c0531d3601447718de501f6000476680d71e2605b40b782ab054a3bec75a817f06e60df20b6cde5006a00dc0b68e3d1d6a00bc1bd978082df012c0eb80f100ae1b6436b885f109e22b449484b30bc2179c46f8f231c7a08a4786844f330905b601b80331d6a0fcc6fc40d788e21594ac180d680030a7c00040fb80a603ec74d40d7ae321c5c12a855f0461012636d86d701ad002e0288ee300a63a6c03d807f0536002c0248f25030a3b3400080fb89a6009678984712a66009206bc28b06260c5478682251c3901260eb829b01e2015c27080011d9a0ad477d8461032a24b4b5d400183ae03c402b80011c3a089c012c6b51e45000602486db0dae0c5414588bf1186)) (q (ReplayFast.packedGroup 6 0x130401887a50af60a449cc80792d21012e335851a8093200c09a40458a5a14ca01bc803095d00ce6e88cf1036a3662012c83104165342011c7f902a61fda00bc391235e0e44862839523f1004e84e918f0bda461a008c11f2aed002e3c0849b2bce4ff42818545261e040c27980230c565c02004c4f11dad000602480091c7a004478d80370026002c74d8f1f0b8600046fc81b900a639f2000c0111e36002471e8f1f0b860124009800b1d36041c00b80370002397c0878033008e015c36d86d90dae04c4176887d010e02244948e1d153e014406c401783ae004e0008e5f001238f408780111e3600dc515888b0002397c0048e3d10fe004478d81311e3d00460048011002e0752008c013002238740258f13002e37e402480011cbe015cba493f91cfa085478f81a31e45004e02480111c3a012c78980171bf2000472f80091c7a043c01980470db61b6436b85490ad23c8c2f984b7125624cc4238893011626e473e81d701a100460258f13002e37e40008e5f001238f408780330092004c78780470db61b6436b80e30112213442388c7125600442a48025096e0114258800b02a23c940328e9b051a062c08384431d99004636c86db0002397c0048e3d021e00cc02380171bf20224423888b10e621140258f130092015c02c805f137259dc60484a903be0a1476693d51d6a018c1538ee300223bea02fc0490002397c01980091c7a043c00b8df9008e1b6436d8089109221a40058e9b1c325b6202cc0011cbe002471e810f0066011c00b8df90112038c02480250016017a025c0171bf2000472f80091c7a043c019804900263c3c02386db0db211c4b698f2300965bc42f080591c3a02240fc8ab480b301840098f0f08e2005c6fc80492da63c8c02596f10bc23c7c0008e5f01fa5e9428b805903ae07c41d58e7c80c3005c6fc804900263c3c23896d31e46012c075805f84b23a6a02cc0091c7a000472f89b911161abc9ab8e9b2e0e5d2473e404b8002397c0048e3d021e00cc02480470a92159c70e80e3011207e401240458db21b5c26a84b0802f012400996191e1d00260098f0f009213ac36d86d5011e061c2ea8095001237e429b810300ce06b425280231d6a00b4b5a97d305ba51d4133952700c100260098f0f011e17540c3804909d6000472f80570daa012c0048ee30022042403481d11e6e0ae40228efb1e4a3b3475a88c1118e13541ca88b711223c4cb4797a706be17840a5810d02ad0026025805f00263c3c04785d5006601240048f2509aa3c4c23897111e3e5b4c28b8f2300b2219400b86af1d35016602480a92e6a022c70e809b1cf9002604a808f030e004c787804909d61b6c36a805910f200240118061057a230475a88b70bed0166025805f012a004c787808f0baa00cc02484eb0002397c02386db0db2231c45e8061020e03f474d8e1d0016022402c88a7001221d4424810d2fa6065c77d84610485002604780950092041c74d80091e26002c07e8e1d00263c3c6f296f71812154c18a8f231d9a29742ff80930445016602480131e1e13ac04a808f118e018407e8e1d0112041c74d800b117a175401980011cbe011c36d86d910e22114604810d062a5f4c76681971da9012e04a808f0066004c787804909d6000472f804700ae1b6436b8099125222fc0228ee301da216c4b8804b1e4a01840838e9b00123c4c02c84b28097025436b86d500950116047818700263c3c02484eb0002397c36b80110212074479b82b90089026604a808f0066000472f804700ae1b5c36a898d109e03ac0768e9b1dc6054c3968f24812b004c787808f0baa061c024829b03a23b8c15582ad054a3bec7928eb50dee2ac2047cf1b1e3e067c0478df9035e00dc01980490002397c02386db0db204540458847111628ac0eb81f103da3c8cbb78e1c811f3c7c36081c31d3500de2f0804900263c3c000808f1cbd00ce02480131e1e00d401b80331c7a3ad46fc81c31d36019c0af408f8bd617b479180951e25019e08184eb030e1754677802280b3178452e40538002397c02380570db6045401a86d905da023c70e813710fa24a404386d71b225a1c0eb8f2330ee5c9c028c549096e3c4a024cf170d863c7a012c6db0db25042009c0251e361b5436c801309b212342e08f1e80735a6c2bc8058804b004c36c86d500923c5c27880391d36009424585170e2900960248f1709e200e474d818b020e008c14d80251c7a136c26780511e4a3c4c46083b52dd622dc77d82071d6900e60248f170072002e000800b1cbd00e60248f170072000472f804700ae1b540298efb00223b8c3f980f11e4a1ebc26d838880a7009471e80130002397c36c86d51e3e171c2468abd2a5e364426d8f13072a178479292951d9901260128e3d00261b6436a80491405012e3d7872a804b1b6436a8013004a3c9426d804a804b004c36c86d5004a012e245848d0cbe3c7a012c1870db61b5403284d7099e3c5c78980691dc6002474d8051020e2304b7588b71d6a099c17181f48013000472f8009001707640f081e51cfa3874bc28f228013002470e80fd147a002a004c18700d23b8c27a80011cbe00940588e851df6002476640258db61b5c0818df9004a3b3418a8451051500962b685630015004e01c80011cbe249448e891f1226231c43888a9110e004c74d8025099a) (q (ReplayFast.packedGroup 6 0x6433993df0836016c04386930779021e05c85932462197c684405b9936057200cc01924d605cc00c808700b60edc01a809101c2377c08189850c4616a4978933b019e0cdc24c860482071b5c1f282c91a56168c08198c281c3024402d83e5003219b4043803501c234ac3f481eb17f9040e3f18915192103864c286230b5212e425f8604812320e400c40878032057400c805b10724f7c0438d02803349ac5ce805b1a9602442de93dd1a82006464a97cb0fc60f94164834d100a0fa48d087210e4623346a38147295e16742828d2e8033098c3f186d50ee20f941648a81069a201468b810f02a613fc49388e909962c74a56801906de0cbc19981930e523cb2067c81b008216a44a392f1020606fc24d8303219e0992048cd4b0a5e0d7c935800f00b605b468b8eb31a8e059469285a10fca2e743b882c9069a201427d85131929016e02a988b199900d60b4803500ab622c1d84047b116331201ad3df02d249ac0b9816927ba00d441c8d3c806b0f94164834d02c205a40eb86670fc61ddc13180350e021f9c21f832d107201544bb88c911ce52b429e91a1329200641b787250e4e033c0b888e1022221741bc8425008e4d2202ac7e7065a1e5c13187770fc61b541f282c9069a20044e789750b2e265c45988290e265e6c1e0846d023218e40488199112e226c47d884911ca21841418055119a249c47494ad00320dbc392817100b64af202ac53d019e468201ac16102d2174c13187e30daa0f94164834d100200d43c8879f01c21094413805511d6246c00c836f022605c408888cd124e52b4a4b82af026e564c1d6411184c61ddc8d099490e810156131877726e2233c02a94ac81c3098c3bb83e505926224ade890726e2233c02ad2532342652424282ad052500d63bb86d507ca0b2440080352b7a241c9b888cf01c2265201ac7770daa0f94164834d1002075c212842902f2165c4cb83c109fa13ec27c814d0222066444b88fb006a0fa455f82ab00a900d61a683e50592165c1e081d70222066444b88fb04c600d463e82af00ab05c41d6403583ae04440cc88971186226401a82ad29de05ec43080551095053613187770fc60dbc71888eb0a3205320bdc1d70222066444d88e510720ce20bcc2630eee1f8c46488e72342652400c836f02e220e43a04087876e20e404389b682ef49ac0b941758e661c74af792e082e720e45cc4169a7ba05a20b7ce39199905b69358b9d07ca34942d088030fca61044b58969119e04746a394d7192904765ce87331a964b8408e8c0082d305841af8d4102ce34940078d3930ea1a4c6978d17326614ba0b3d88b24d62e746a082630eee1f8c36a8ccd07ca05a42ce85a91a5e059c0348c9482cf0b240b34169a4d62e7466683e505920d3413187770fc6051c0b3c8cd2f960ba20a9cd17021e054a0b0d26b27ba05845ce8d410fc6622c666834d05920f940b386a302d20d0c2d58147031e63b20b4c16702c234bc9ee988b199a35043f186d524d62e740648a4f19ae32520b3d26b02c22e749ee988b199a350406481671a721a2c68b85d7149e38cc2974167a4d62e741f282c9069a35043f1835f001e527c2d4827082c320e40b041658f1a1e3c7408d4682c3058471c816124d60d7c0648b991a96199c664841f29b64cac4ed88291bbe3a043d280ef27be340a0b0d26b01922e645398d4b1a7a1b543f1877704c6622c664841f069a0f9416494db3112241c482815f26e2233c474891524a64684ca4801906de044c2df84db055a0e94abf415f84c61ddc3f182c907ca0d34483890526e2233c47492532342652400c836f09b60aac115415d907234820abc58513f9054e27f88ae807b00f4ade414784c6249c4748232827b068440c40f1900603c209dcc4f19a235c401d8ba8826b317c5dd8dad00763372098c15d0191024e3c9808d0125003e0078d40824b2d145748b5108922c62077c0c9173233240778d12824709e47cc91fc8237575c5d1410f8f261e4468b40bf817e09ca086c843189d04264218dca80ff1fb4292402d82c2058c03f802d00560a440444103838a1762080c695034262f207ec0fd120e25ac2c140fd85960c8207dd48d095503d60168143094103ce05e868081e30d4421185a33132180c2d1989681db16242a740eb87420f7422b831081d316ccc73405d862247bc223844f236d016e02d805d089a0eb2072c5151921038e1b8822281c3494c28c853c81b332cc4218c8c81af10f469640cf81da0ce2064c0c9165100de36a80368193033c064864f045903260648f0a81a316a418640c9a4d6033c0578839165a20743fa865b07fe4f7439080c88043008432540cf81ae4f740688b2724d62b940678b1f164603644be83d3310e2be206cc0cf163e2c8c49d895330fe490c590969f1649035e595883d165103461168b28819f2e2459440c9881604f2055c59f27f612b430f9342815366248bb836923e5026e04d8d8f0cd2362204dc6710cd636fa04cd209217e07dc80540958daa1f8c1a588ee812726943da408f8a0e0cf43159414811712b43f6804a81131c7ca87871a810f33241758d4a80f320c434e988480db102c01d4069900a11d2033c4230d1d019605e831e804b10d401240638f9e051a030c4ef0c99017e017849080b320341ad405780da0202029c0312b8d0146a5792f9056e) (ReplayFast.packedGroup 6 0x61a41c181331e56164c07084bd170e0cfc11f83292251038679580e1178208fc849815116fd0386795803b18ca08fc8498151185100ee01d805a819f622c935988700ee00842bb8e891e6a033c1a695bd0b2e0384741805a81c3008441d80da819f3a241f08f34819b621c06693df00ee00842c9988b24d604cc9ee8ae916322bfc01d8b50819b20ec1168b5680ef622c1c68076817f210c67940a5801e3122010d85f014a0084c4383a9189101a62cf87e100d10296c2f88430042621c036c83b18f10086c2f925f31161a4c02a800f0042063c03680a510762d5a052c411299624144788469298620ec6e3402180aa617c92f93df080e622c349800f100e00841c194cf001e4f74935881d07ba04941af8411026a08fc32f843b228e07bc07c8d96814320ec0074091a76665e41618464810719d4a444037907a210441b8d4b003720f442083b70ffe203c6488a6f1b821084689808332ca00dc62287df07ce52a44838905121223644c388530036350ca1396430d2a34ac69a86572779020e41e8841076e37046898c9106a2075c0638437266e350c2ae89d11a5661b469a4037907a21041db8dc11a261e8464882cb101e659404194272c861a546958d350fe2195c9de804b12de129c9959425270a34f4409803681070d7c41e8841076e370468987a1192210841a882cb0ffe350c07287ef01061c843fb83a1073630c4479881311b2261cc0683250aa2066a041c42106a22104165879b2b564ca49ac863f050e4e7c0b582ab075e04544c588f710aa21c44448895064a055407394f30216149a00dc8f1069a1e6c16582870fde30c400d946f273e066c9a4832531a60aac1d2811701ce17bc26a940c80f319c44d84073a7ba016c00788431076376a036d4cf001d016e009988b00aa4f7467540559086003a024c77d097a0b1c4218cdd19ca200c27d98a5133d004e16e835f076e004c24b881e80331b5c3cc80a480270b24795800f103a4f7432d840b1cce241448488f110a6210c6b880130b260bf40208dc3280a372c0808b51298611a2009c00f2d3e617c6e194050211003e1af800f27be006400998c3004f0cac19a81328027003c32d840b103a0ffc9ef926b0026164c0998b9900763322009c00f00324cd43a5882d0cce196c205881d07fe0f749ef926b2d3e647ccad80c900262e345ca8b8500e62e4a009c00f100e49acc8f969f07060064cad93350e9620b432d840b06be4f7408d881d07fe4f7c131803b199232ec6608cc3000604cc32a856300250066007926b27ba0064013803d00925a7cc2f807900da2e52024c00f27ba009c01e801927be49ac32d8593081604cc01d8b98807b4f7c698985f00aa630a013c01927ba003c9ef926b004e2e5c68e8cff0592197c2c6877d0192647c6878bfb0cd64f6c4b5896f0a124cac01e8d3a804f00641a68805001e4f7c93586d5004e660c01a82c907ca1ddc131803b258e102cae68996806b2e345c88aa5171d009e3178019001e4f7c935969f26a601e4333840b00762e346408b9080334f7400793df24d6009c00c8b97171a2e445528c8132ce2e3a013c00f00b60d7c93593dd02363cac01a9a0d0092009a02dd3df3116617c66480558b2604ca024d26b08b500d6935833e804f4424363917080334f7400793df24d6009c01a9427266e199c20580191a3a34f467f899f0ee2161c4b58bfb243a23644bc87950f6a29e44d64019801e4f7c9ee8027006a4cdc20594270cce1b543f1877700320ff465d843517e6298464180c9058e0d2c07b8cf72d3e165430f80488033003c9ef93dd004e00d4a1386670c5e006464080ca806b340468f82c51a75009e40193dd27be009c1fe8cff0fca16845f98d03019a320a013c8030c5e4f740078f2b0efa13ec00c83ff019604e45fd87e50b4203641638d3d0f2a144200cccc5058a32fa007c03500aa009c00785ab325239042b5400f80320324007867b006a015401380832f6a622c04884a3017e028420d805b0cbe485491383e50989016e02d8d20817f0064064800f0cf600d402a80270106622c9359833083620e407740a1819219ec0dd81c1014209cc2ed40a18b26497c17d92731f39020ebda8785103e5e6428395670382242c1f74027a7be016c69a809100aa003c00c80c9006a49ac1af86851a7a340c131865532623484041919304fa09fc017802700f6127c2cd80be812305dc0074055801e49ac0b993df001e024402a40878efe021a048c0190192003c33d835f24d60edc21594db2656276c41c88291a06377c75980ee810f05d4b8885e280b720e4007c019019249ac1af8b9d00b634e40438d25001e16340b74087a7ba059a041c0830c52650413f919122221b048c9405b806a016c2d5992927ba478202dd26b173a622c66683e505920d344028d4b003200d4692805b031e0f0448380871a5e497cc798d1713de036c2c9810f1a0e3d3cbf64087b11633341a6926b173a0b241f280351a4a016c0c783c1120a4cc448388cf26e2352c3b888051502006406480a102b2351c08e8d4104c6057c376405baf324accc198d071a5e326c68b4019806a006402d8d3930a661d434981a11a0e34bc68b864b1936349202dc03500b655a400c83bc80b7006402d98750779016e01a801900b6349c68c98530d26106c29c837f0b26197c918405b806a)))) (q (q (ReplayFast.packedGroup 6 0x3c6a44073801e33c2038c00f1ba101b60078d3680cf003c6ee405b801e2b6202ac00f081101260078c46808f003c6ab403d801e35ea01dc00f17a100d60078db8804f003c6914021801e2ffc41e8bfc803f073c0c48676803302a412840158d861b249094013a39e003e9ef8013002a3cacb4f8593001e188c17e400fa4d600640078021178e0054009969f176619ac5d48b99177632045cb85e90efe04b420283ff0d362dd45c3981915d1006602a8019001e49ac4218b6a80330054009969f001e616420280af0bd2210c9358021006a2e52009c013001e49ac5c988431781005600a800f24d605cc41d8015801e49accba8b9c801f621c0098019007a003c0138021003e0f8c00a807318c5007e01d834107c2201c311894704ea4bc4097834908fe210c63c801f00e500eec4580be804f003c013803b0026011c79586232d3e1432023d88b0ae100ee013800f00264cd4c43874b007664542eb403b8cb6102c421803b18c9009e00780190026009c4218da0804f0064007969f01ce3c141f08027008e01049ef8f2b0a41011e01080cb24d6529440d8843081604d2013d3df07fa15fc795802107c61014217859310861a6c06f913e801f003c01e80190026009c02480af187a029402380768093003c0108c3b07c6032c65f8d191a4a61641fe979f0e96321cc8a80670191011e34b93e4807b006400988391076009e690806d13f634aa00fc2630fc638d200cd3df004e00640098021003e36fc672803d2d3e534a01ec0211a6a0f846b585610b2600f4935802129a63cac19f91c52252010453f403d804234d41f094d308ce3cac89f840518d2112402d401f8032009c0098021007a0cc40078d2719fa330c61f88050592101400f80471a1a589440d8d30803f0084198801e807b00640098021007a210c693801fad3e007a01ec019004e0084023803d108633f2023c0210f26012201ec65f0b260084935833f010e210c0078cc3187e0b242028071008e206c01e4087804201264218d0c808f008400f40278032004c0248047004d01c63be85811dda12ea023d26b00420cfc22d8f2b108636fcb4f92fb0ac2164c5a4823f2251009e93585bd00920cfc00c802108b60edc009800f1a4e33f469a8bf9187e5a7c2c382c70f2a009c2c98d0d008e3bb4b1240498032008402480191076036a024cd35003f20e469c4019b10e00640508019003e26dc0388049107238e474940718b42631c4b4894f12d624e433686550fc24dd42438277303a0b7c51d89608093310420c80d8803300640368019003e004c03885bd0caa008463c8c2918ca5a7c62b866b154a4f6c637896f010e206c9958c7307fe4c8c0244071803e0b140394019803e004c00c8843001e30f40528c41154a5a7c61c4019803e1df400980711086003c61e800f0efe16f4043969f1886208461c83ff00320b24616407190860292013c77f00e1007e013801f1076106c013c6533116033c00985952d3e009c61b8cbb19ee660c202866b27b6206c681885319fe1e4c4584027b116033c2d0802705920f8479580130b2a5a7c2c98843189e3554202928315da1a6c59a40cfb116033c0078055107635f402d800f0646210c60240cf801e009e4218cd08027009c06780e927ba65f401380cf01d603a40708013100650144b485a30a0a678a075c02701d24f7c07b40e9a7ba009c067801301c2622c1af85a3100603a407580ef280a25ac4b49371119e23a4282926b01f21c843fb83a116fe1f8c13195e315ba12f207cd4ad16fd03be421802681d74f7c935881d0cb60ffc2058843027503a6935805b172d03869ef80cf01c2009a073c0210196143a070c0e1002649acc43810d103a501442183dd07fe25bc5ba8c3326560b2498e40e18026038432a988702190386070988724d6210c57f991f0b2615dc074833f23c50386c43853a8027004c01098870d55004e1af8021002649ac06d811b01ce008402d805501c233941918c1681c349ac01083ff067e116cba140db8042210c6e94013a4d6008437280e1002601cc5e540138042036c07086e524d6004c073c843178d03863bf80212f3e1aaa06dc0211086206c1ff8ce4819f20ec0134087a4d6021a013d3df0042003cc438c3f0cd2009c61d861f0bc230dc1cb943712d6310449c800f24d62dac61b877d004230fc27d8c3b0ca631142c3852308fe1162013c0cf310e02949ef800f004e3112067d887019d033615c954280bb0c4402e80eb089611848e040b98f4e0882036c00f188900860108839004220ec40e800f31810086036813d27be01b4c3a926b01c2033401080e71b0a36346ac861f0cbe164c06d80b9245a478c939830a81cf01b4c3a80e1019a0d0407080cd0042039c9ee80db01de03de421840681df13dca1d997c81cf621cc45926b019a4f745b340e1819a01b401080a51a2e1014c3a81a130b2206c20d8d2f08063504c998d24819b040403640b9976e0cc46cd406da7be01b406680e11a0e352c3b78021021e345c05280b924d6622c58580af173a33346a08d25100a0b2432f84ba81c3621c03680cf801e0ea2066c02100da01de9ef800f310e164c0998c4480db4f7c42180e1310e01b4066823f004201dcc43988b019e03842c9843b08d245141d191f701cb15d4a7640e1819e00842c9988b24d6621c0668077100e) (q (ReplayFast.packedGroup 6 0x19c2538069284a02fa014c00901b6647c05480cf0ce201cc40281650fe21af40d098550d2a00d4014803d02aa164c2cf861f133602ac91780bf00ce5bc4a124009819e075c08a80870cea054404c80a5085a01dc11f80090152028c06387a3284e080435088a111b2250ca6093b700760bdc01e400983ae045404380cf0cea026403b823f014a10b40a887f126a6617c03880d70056041c30e89c512ae257c4b388a511ea501404194c3007a063c07580a705c20fdc19f81130012422a083c07701fe0ecc08390b3022611741fd90be820f617c0388655007a029c08986bf216103fe84b86bf212900ae563816329ca00ac17e85632f45035e08a808703ae033c04c985f00e21e9c03b823f014a20240a88067050e035c1c180ff214a0be432a803c81ff0cfc089908b2142672c14b4099819e036c03984690846059404c985f00e2064408f935b0149026605194270d4211a403980db014a03fcc2f80a9018e041cc35868d013216c4a0f94270c36019c33c82991fe5041e01a846901b6033c05197d1079602fa07fc073014a0b2c06d816532b603fc0549869031e1e8406380cf01465bfc23b812881ff0b2ccad80a930d2031c2fe80ce81fb556c9e8405f80be16ec17040ed8dee5782021c87f116e010a06bd89d28b21fda061c0a90137210c06f405180da210c03840378196029404d80668047008c41880370d2a014400b882f0f4e4cdc051884300f6036201bc023002e20bc3d39337006e027c05ac0b50fde026c421806d027a037c06c80c301ad026e04d80ce816b03a44218066813f032c045c84301f100de0ad80f68067210441e8d351a26039c6a186570115008e0118841107a005c41787a7266e34d409a8c911a26039c0858d428047210441e8017105e1e9c41893370d2a006e04f815e802f005c0ae88310d36008c00d8023002e618441787a7028200dc03b823f0065008ec3088310d3620bc3d3812500ba109c011405d907a010642180f68047210c41e80f701be03f40364019816a03da00bc831002e181c34d882f0eb603b43fc4017b0c220c434d882f0f4e1d6c3a5933710124abc02094d12bd6394c095941f004606dcce593391b2e06e49d5807d0aea041404883050e76041c08b97c30dee006400b4023905e1d6c02092af004620c434d882f0f4e0104a68941f0eb603fc02e816702610106418869b105e1e9c3ad804101fe1fe20b3d8612766054c0d4415b908605020a5c0490206098c086414782d2051a0a0d485014904d6420802082430574420803717f9039e6958841019d035603b8037004100260c585ff001219da029c64f0b521a24a474051824a036a018c053098200c402885b50c32056c281944d08bd026620e986a802f032409a8099002e29ac06a402385fe5324011978727661fe41fc8120809b05242d685af03920132031c5b5009e018a048c091128d03560738b7b17ad006606a801700322f5a034c6d500d1047e48488a310a624149988c552c6a1b0408f41398b4219bc2744123818e19e4966411f82a219d40fe4107837206ec88d40fb81f6446a07fd2af0aea668c06e94ed0b3203b4056869f0d8606a2076d42f321a50b2056c12502bd027e04f8d2a8147033c23480db014a02a4012806680f703a407c807b01bd027e2348bfd1a860094689409b8152042c038407b804a03da017c04f0a890096143879b0159004609c883f02590026008800901fe041c2ea8547020a01ec12397b70026000c012802f141e118c2328122805f210401e40258a8e03246818d2b00ee198c01281511921009686a8d9d219500469398009804a3b5cbc3809f3096071401280131062202408f82150022070c0db84151dae613440484f504da060c0a58ed727e6000c52e80090a8e058408b87d70b760e1401795f114d65212008c003309a06dc20a809b14ba070c0048547022e3b5c9f9880909ea2e0c0eb8011014605041c585bb005e05ac5258215052a059a051c809068d00960c18a5d013e07140db81c30ba205240a180250025027604e8096804b18a4c258809000620c435e9337004a647c1118215105e3e242648b6f0eb61d6488d8161014602cc16c825701da52120b5d205247248c490a91051f6247a43d8818c813f612c10b809f2e821d644168012813f070cc258213042e29740098003323e509cb6a84c90a8e026c0b082731ad6355432b809e80372bc400d80da82d320dc41e803719e5051e0a380a5106e308a0b3c8bb002e29ac30b416580e60d44065416180e200f406780a915a6019a06bc0df01ee03e454b80d8801f003c06b4033801e00ca0afc00f32c905760078530812f003c04b4155801e1472006c00f001902ce00780b282a7003c102414d801e08ba0a3c00f08e504f600790a68277003c6ba4139801e39ea09bc00f21d504d600791a48267003c77f412d801e3d6a092c00f1e150476007996c8237003cc6f4119801e2c4208bc00f1ab9045600794e88227003c5b24111801e4f02087c00f274504360078d3e8213003c56a4103801e2e6a080c00f1a0903e60078c9281ef003c5ff40ef801e362a075c00f18ed03a60078d4481cf003c5f440e1801e332a06fc00f1a29036e0078b5481b3003c69640cf801e3712065c00f196d02fe0078dd88153003c6cc40a5801e3082050c00f1a99021e0078de280ef) (ReplayFast.packedGroup 6 0x25a41ce8e6d1365005e004883d001d0026004801b03ba00c401481d70026008c00e8469101200cc04880e702a2002401586570706199c0a0840b002e0524c81827b003e49bc19f818f27aa42ccb1a90a512de0c5410140178012007401481d700262024048838308d2039c0a8802b0cae00c485f88111cda210462283f10696005c74c80811a0500c6004802b0cae00a40eb801310120074048838308d2039c0a88e6d0b46210440183fb07ee2e6462294710fbe00c2019c02903ae004c00e802b0c5e0024416935303f6509c3c68032806f201409f4035901202e2018d5cf138500a60af8029003900ae01880370056004c02c825b006a0f3c011403586b20912015c02b006a10dc0114035803600240ee8035006f00244208d34806b1af4009403180360774004402b828e002200dc0091082035400d815f02ba00a601580128037006c00488410026039c00e80291a6a06acc35402983ae004c0048023003a11a442080291a861fbc36b801b01ce5a7c6898141018e1e8433c840b308213fc9f580bb12d625bc26886cf0696229400b81ff30423112014c013001200740a088410036039cb4f8d130cf216f43ff87a32fa2615c69e8d351902610427f8d0312d6651c02b8016803b0484004401b80122104009801d1a6a617c689861f0bc2075c33085bd0282006c23480c70f4600b40a890db05ea3f3200ec009108219d42cf81d70cc21f743ff801d02ba11a40ac87f112ae259c4a688512c6a18ec2e5818f0e7a1d0c097881732320f74622801f0a1500760eb80090fba626c2344017801221045cc400da4b609bc05b95ac8013002400b800d0072188ca09400d805201c40188073003a036c0c8804d006a003401b94988073007406d802900e200c4039803d1e2a00de014807112de4cac0188073003a036c0c880cb1342029200bc0bf003a036c0188073005201c4004810900b6005c04380a5047600e200bc017006200744118440803b004c0188073006e01dc1ef80eb07c200ec1ee804d005201c40048809323e1a6c05480a509fe1e840218035001a4f6c4b58943003a15f42c9955b0aaa02f43c4911b28da129c1688063053a0bcc16d401d806201cc05282cb002e102c0b28029001a01c4026803527b625bc99583c3031e25ac4a189690b42032c00488091006013c05e878900d60b4405f87e128de019c3d195e900c6129c25f95f329160074060803e809f05549184043810a052413a835706aa3a7c032804f01f900de0eb8017006201cc026802900e200242f080131012647c34d80a9014a032c9c289071212214cc208035008603ac01b814920d62844860820f0436073a021c013006201cc0658009014a01dc1d18c312c86019a01bc009006a16a446c80a50f4200a403884ff00ee005c205804d1006042402d80eb0802038c1bb825300760cfc089917320be4c9cca39377237e010c153824b2a5205c40628858806301bc4068009002e0f3c13a8013014a00dc06d80770196105c03a80eb00de063c11f804d005201c44018009006a00342d094990fca25bc23d88a500ce07fc06380a90d2e00c203ac01306a601bc0c7803701b601dc11f804d005201c400480d1014a046401a800d293225bc45281ff018e00e2037c00900ea01bc07540758026032c03b83a306be005c052840b006e036c11f80092d3e02a403a80810076044c1f588d3298101d600980092d3e02a4052803701b600a4038803d02aa5f8c0488034802f004c00b8008809b00a4038804d01b6046c3358087323e02a2026c02900e2002434186850072021a014c075010e013401480db001219e401c4075809a00a433d80da809b01d40c7804d010e00a4234807f00e6104c052407f835601d60268087001201d434580a90f3a00a406d84690862275c4a180a5276e087c01e4075809a021c01480db001216c403a80a90f3a11a421889d7128601fc3288507007a4edc052407f809a021c03a80a90f3a00a406d84690862275c4a180090b6257640d2803d2a3a129c656830880eb0294004925d031e01d40d5807280eb0134043841301950136004969f0052002434680a501b616c405480c72bb262042c9815531e900e6b4f80a8805361d4004c0cb0052002406d8037822a021c015c435004500a6009800901b6647c05480cf0ce201cc03b8805005603ac014807109fe00e430e804d017e1fd43998036809b168c28289690d7e18ea01cc0cf00e2168c075800901b6647c054867100e6103440287f100ea1e8c01c80bf13aa02544ab93e080731ccca12946708fa4f4caf786fc805701dc00480db323e033c014802b0c3a187c01a814900fe1afc067861f006a052430e807100e6103400480db323e02a49de896f26564c8c01d8085080202fc01c85d9017a01340ce81d280731b5403880cf0012036cc8f80a9277a25a4478896b128624e427f867102ca01cc3f8803d02c2055456987750f461c7cbab852919320a04272839f0aae053c01c407fa7a6177a015c0290012036cc8f80a900e6033c015814900fe4f4c23c86290bbd01fe03b8029019e01cc00480db323e02a401580750f461fc438c871f050205240398077081a059405290130c2a4f5416587a1074252f4bde8401022501d600480db323e02a4067807300ce4b7c052402b80e213fc3f88035001a180403f807512d2))) (q (ReplayFast.packedGroup 6 0x25a44a18555094e03dc165987d01f20434a37942501d1002e00b80e1069a0004013800500da054c011800b323e02b407b819130a2528a005c0df01b2005c070834d0002009c3f2800500da2014c20807912d203a41e3810d00d200aa000c01700260384057864f00920d3400080192826251c086812f0016040c0598a328017193c00b80130002504c0868019026e02bc02487e325e211fc375897f11da251c09780e1069a00841ee949306d900060578017002603640008021002a005c002806d0c9e02bc00980d90002003409b810d0092168c24980e1100a037c3c984ff0cfa00742c280d301d21e8c04492b9005a0c9c3da89a90a0a03e2000c00500da002c06f867d0001002e00b80e102060b2405780b300920d343278013000a01b4c8f800b015a04340c8949f1572241c09793710ae6177a000c0af002e02cc02a800101c2040c164877100920014036801301be00742c284ff011a034c4bb80e9295a182c0864005802e004cba38003000a02bc047825b32b64bbc16b801b0fea0ee40df802507aa052a002c01700265d1c014800330aa02b4002985f307a003c01890db26721b1c07f40198e4202bc404801700324ff4086872301d2251c13a87a30e36050cafb401d8e4202bc2f081150142005c001801327fa043439180e909261c643fd99a309850056003803505e20bbc01640138026007400c8003005e647c34a86bd002a210c0144015803e0054674809a806302b4869930329ca26ac87e915703b64052017c01d000a0064001884330be164c01782fd015a5394007802921a500be05787f901ca0bf2014c0d90c3e009a00ec01d108601b200ec019003a008e334866b0cde00bc077401d8032007400fc84301b10076045805d002a006400e80ad025a647c3f881110f2a0b2c27d8003280a1954421809b12d6012cc3e810f078e043200ec4fb025a108c3f8815101e211543014019ad3e00543b7986d003a02b442180e101be0064036401d9086022c011991f002a1dbc07080df09ee645407b82cb100a102c3d180e925e61ebc01b40158052007408040118022008a002c0312e8e00140198009000615f4018801505fa1a540e385ab0a8e06ccca08d80802b002400280330c8a1a54001857d0062005c17e80150b561f5c04b801f028a070c1248547036601f46c0401f803e0e1a002c0330d2a0024001857d0062617c00b880b288a499c01d81bb037206dc0d999373396005405980af000a210c01c403b8012000c2be82fc807316140f982e7171d00ce01995d9006100ce018857d0012000cbcc85b70fea00cc0dc83028067141c2a180610a8d00c6c2f80090b0e161441e8046805f647c056402d892602f400680f3147214d47cb835d093203d41a24021801a02f4327802d00420c1c2b782bb0ff500b6016864f0926202404080bd0f12041407d802f03a60b5c1808209041620ca017c0bd020a1e240a1835d2abd00b632784931012003405e878903aa10e4032835d061e00d406682e52ab6151a006c0bd0f12003492d849b028609bc0174025837e06dc88586c722f9004600980ad107a102c08980170116210c008804102060b2c3b880250f4603a4bdf93970c7d009600b801100820b2cc8f809b0b0a210c41699150d2a000c02880b50fea1ccc390810d0daa024a010c789017a177488e854480370f7404e4017803a008400b94270046006c21a801d26a60024018802b0192002401c8025107a036200dc023086a0074064801726a6102c004803b007a00cc143802d03365ea42538f3d0036031c01480de803700243ca831d11b62514018801b09fe20f40288127021900f601580088077509c01cc83d01d100ce011843501924d4c2058287005a1ebc9cf402d8f2a26244c5894510aa048c018401b8b0a19e42ac40178012210c0118435101a002400b801b005a000c41e833f0192003c08983831dbd00b6064802308160024b4f802901be040c01c80530ab5006e00b8023086a032400d80092f5600b4b4f8033107a00e603680df3276009a019d69f004610d440680090c9e4ecc34485f90aea06c494994ed01ba2c12016c01b2f56005c0118435019220ac333840b0c920be4014804901f20364036800f02020d2c3f885a3280a200c4b4839d25ba27d407492f5021900a641e8008802f008c21a801b1056199c205800930d61a4424a83f5006600a40648009067e20f404f80170186012406c807b020652fc2ad834b0fe200b446b88551cb23974858839d0bca1f2a019c00902760024014c2f7005600240148031907a037a014c009210e164c0648795018e20f400b804901b201ec080834b0fe24bd401693b70bf604348698e691282179447c401d9086002200dc0091086006c00482e10c4a1fd43908645004610d42ce880d0256063c33380c9003a1924057805f02a600a431e883d00d900a64b5898700564e7c0148d28805720f407c402992d24cc44b58987273e056468f401d901a008c21a801b05c219141e782752d3e03240c7801c8037002442181ab004610d40048125079e063c406801b2d3e09d400ec009107a030c0368157004d006e0d5802307920f4441584350012000c00d814d02a61fe43fa85753346365c058804503a9006e01184350012049400b8fe5031e199c205883d013e012406c806d0fe20d2c2d188032c66) (q (ReplayFast.packedGroup 3 0x400680ac8003005c009800f0f1202f4005800700060004013800500da0384402991f01ee037c3ca82cb09fe61044b5987d021a645403581a70eb203ec88d84ab01da4eaa007c011002e038408182c900020014013806d027203e2005c00b00920004013800500da005c070880500260034056991f01ee037c07c811d0f2a0b2c27f866b308216144b588d9128661f42aa810d094e01aca128103304603a2006c001000a054c03680270cde005c0708191293225bc99580e100da064409980f68017005c005800d323e10dcb82400d802e03841a68001004e1f94002806d0b42201406f879309fe19acc20858512d6) (ReplayFast.packedGroup 0 0x48843107a000441c80a08003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39040 : (runProg 6 (evenMask 217) (s39040,get4 s39040 0) p39040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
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
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h96 h110 h112 h120 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 (R u53 Z3116 53) 57),Z6980,(R u1 Z4 1)⟩,⟨Z730,Z4169,Z7720,Z730⟩,⟨(R u78 Z1543 78),(R (R Z5246 u87 87) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2217,Z6002,Z2217,Z2217⟩⟩,⟨⟨(R u68 Z172 68),Z3415,Z7170,(R u68 Z172 68)⟩,⟨Z917,(R Z4467 u96 96),Z917,Z917⟩,⟨Z1718,(R Z5430 u91 91),Z1718,Z1718⟩,⟨Z2415,Z6258,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z372 68),Z3589,Z7385,(R u68 Z372 68)⟩,⟨Z1120,Z4950,Z1120,Z1120⟩,⟨(R u53 Z1891 53),(R Z5593 u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2613,Z6506,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z581 68),Z3784,(R Z7535 u110 110),(R u68 Z581 68)⟩,⟨Z1328,(R Z5100 u91 91),Z1328,Z1328⟩,⟨Z2033,Z5712,Z2033,Z2033⟩,⟨(R u117 Z2785 117),Z6787,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3209 u110 110) u122 122),Z7034,(R u65 Z26 65)⟩,⟨Z746,(R (R Z4240 u87 87) u120 120),(R Z7804 u110 110),Z746⟩,⟨Z1564,(R (R Z5308 u87 87) u120 120),Z1564,Z1564⟩,⟨(R Z2266 u60 60),Z6070,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u65 Z219 65),Z3464,Z7215,(R u65 Z219 65)⟩,⟨(R u4 Z978 4),Z4552,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1762,(R (R Z5460 u91 91) u120 120),Z1762,Z1762⟩,⟨(R Z2449 u112 112),Z6318,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u65 Z422 65),Z3635,Z7423,(R u65 Z422 65)⟩,⟨Z1153,(R Z4980 u96 96),Z1153,Z1153⟩,⟨Z1942,(R (R Z5613 u96 96) u120 120),Z1942,Z1942⟩,⟨Z2666,(R Z6554 u110 110),Z2666,Z2666⟩⟩,⟨⟨(R u78 Z629 78),Z3809,Z7579,(R u78 Z629 78)⟩,⟨Z1394,Z5128,Z1394,Z1394⟩,⟨(R u57 Z2089 57),(R Z5757 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2822 53),Z6854,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 (R u48 Z3280 48) 64),Z7079,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u48 Z778 48),Z4310,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5346 u96 96),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2320,Z6138,Z2320,Z2320⟩⟩,⟨⟨Z281,Z3500,Z7254,Z281⟩,⟨(R u68 Z1015 68),Z4673,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1808,(R Z5512 u96 96),Z1808,Z1808⟩,⟨(R u48 Z2467 48),Z6382,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u78 Z472 78),Z3683,(R Z7449 u110 110),(R u78 Z472 78)⟩,⟨(R (R Z1231 u87 87) u120 120),Z5010,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z1973,(R Z5642 u96 96),Z1973,Z1973⟩,⟨(R u53 Z2729 53),Z6634,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3868,Z7643,(R u78 Z686 78)⟩,⟨Z1472,(R Z5161 u120 120),Z1472,Z1472⟩,⟨Z2147,Z5802,Z2147,Z2147⟩,⟨(R u57 Z2921 57),Z6895,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3357,Z7116,(R u4 Z155 4)⟩,⟨Z879,(R Z4429 u96 96),Z879,Z879⟩,⟨Z1623,Z5380,Z1623,Z1623⟩,⟨(R u48 Z2360 48),Z6194,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z334,Z3547,Z7290,Z334⟩,⟨Z1087,Z4731,Z1087,Z1087⟩,⟨(R u4 Z1838 4),(R Z5555 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6450,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z544 u91 91),Z3726,Z7480,(R Z544 u91 91)⟩,⟨Z1296,(R Z5061 u87 87),Z1296,Z1296⟩,⟨Z2005,Z5670,Z2005,Z2005⟩,⟨(R u117 Z2749 117),Z6702,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z710,(R Z4056 u87 87),Z7673,Z710⟩,⟨Z1502,(R (R (R Z5209 u87 87) u91 91) u96 96),Z1502,Z1502⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨(R u57 Z2954 57),(R Z6942 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 (R u117 Z3142 117) 121),Z6995,(R u1 Z12 1)⟩,⟨Z734,Z4186,(R Z7737 u110 110),Z734⟩,⟨(R Z1548 u96 96),(R Z5262 u87 87),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2224,Z6018,Z2224,Z2224⟩⟩,⟨⟨(R u1 Z176 1),Z3422,(R Z7184 u110 110),(R u1 Z176 1)⟩,⟨Z938,(R Z4498 u120 120),Z938,Z938⟩,⟨Z1734,(R (R Z5434 u91 91) u96 96),Z1734,Z1734⟩,⟨Z2421,Z6274,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z379 68),Z3595,Z7399,(R u68 Z379 68)⟩,⟨Z1124,(R Z4957 u91 91),Z1124,Z1124⟩,⟨(R u117 Z1907 117),(R Z5598 u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2621,Z6522,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z589 68),Z3791,(R Z7553 u110 110),(R u68 Z589 68)⟩,⟨(R Z1338 u122 122),Z5113,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u48 Z2047 48),(R Z5721 u120 120),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u117 Z2789 117),Z6819,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3237,Z7044,(R u65 Z30 65)⟩,⟨Z750,(R Z4261 u96 96),(R Z7819 u110 110),Z750⟩,⟨Z1568,(R (R Z5323 u91 91) u120 120),Z1568,Z1568⟩,⟨(R u124 Z2282 124),Z6082,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3470,Z7228,(R Z250 u14 14)⟩,⟨(R u4 Z986 4),Z4584,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1770,(R Z5472 u91 91),Z1770,Z1770⟩,⟨(R u48 Z2455 48),(R Z6334 u110 110),(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u65 Z430 65),Z3642,Z7428,(R u65 Z430 65)⟩,⟨Z1184,(R (R Z4987 u96 96) u120 120),Z1184,Z1184⟩,⟨Z1948,(R Z5620 u96 96),Z1948,Z1948⟩,⟨Z2678,Z6570,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z634 78),Z3828,Z7595,(R u78 Z634 78)⟩,⟨Z1415,(R Z5134 u120 120),Z1415,Z1415⟩,⟨(R u121 Z2112 121),(R Z5764 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2865,(R Z6870 u110 110),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3321,Z7089,(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4364 u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1611,(R Z5351 u96 96),Z1611,Z1611⟩,⟨(R Z2342 u110 110),(R Z6154 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨Z302,Z3527,Z7267,Z302⟩,⟨(R u53 Z1032 53),Z4690,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1816,(R (R Z5517 u96 96) u120 120),Z1816,Z1816⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6402,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u78 Z485 78),Z3691,Z7459,(R u78 Z485 78)⟩,⟨Z1235,(R Z5032 u120 120),Z1235,Z1235⟩,⟨Z1977,(R (R Z5648 u96 96) u120 120),Z1977,Z1977⟩,⟨(R u53 Z2736 53),Z6654,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3876,(R Z7648 u110 110),(R u78 Z695 78)⟩,⟨Z1476,Z5170,Z1476,Z1476⟩,⟨Z2157,Z5823,Z2157,Z2157⟩,⟨(R u57 Z2928 57),Z6910,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3375,(R Z7133 u110 110),(R u68 Z160 68)⟩,⟨Z888,(R Z4445 u96 96),Z888,Z888⟩,⟨Z1627,(R Z5393 u120 120),Z1627,Z1627⟩,⟨(R u48 Z2402 48),Z6211,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u4 Z341 4),Z3566,(R Z7303 u110 110),(R u4 Z341 4)⟩,⟨Z1098,(R Z4917 u120 120),Z1098,Z1098⟩,⟨(R u68 Z1854 68),Z5572,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2576,Z6466,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z551 4),Z3737,Z7501,(R u4 Z551 4)⟩,⟨Z1305,Z5074,Z1305,Z1305⟩,⟨Z2012,Z5679,Z2012,Z2012⟩,⟨Z2753,Z6729,Z2753,Z2753⟩⟩,⟨⟨Z714,Z4092,(R Z7682 u110 110),Z714⟩,⟨Z1509,(R (R Z5220 u87 87) u91 91),Z1509,Z1509⟩,⟨Z2195,Z5958,Z2195,Z2195⟩,⟨(R u57 Z3011 57),Z6957,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3171 64),(R Z7018 u110 110),(R u1 Z17 1)⟩,⟨Z738,(R (R Z4196 u87 87) u91 91),Z7757,Z738⟩,⟨Z1556,(R (R Z5273 u87 87) u120 120),Z1556,Z1556⟩,⟨Z2233,Z6038,Z2233,Z2233⟩⟩,⟨⟨(R u1 Z193 1),Z3428,Z7195,(R u1 Z193 1)⟩,⟨(R (R Z964 u87 87) u91 91),Z4510,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1738,(R (R (R Z5439 u91 91) u96 96) u120 120),Z1738,Z1738⟩,⟨Z2441,Z6294,Z2441,Z2441⟩⟩,⟨⟨(R u1 Z392 1),Z3603,Z7408,(R u1 Z392 1)⟩,⟨Z1128,(R Z4964 u91 91),Z1128,Z1128⟩,⟨(R u117 Z1914 117),(R Z5603 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,Z6538,Z2635,Z2635⟩⟩,⟨⟨Z615,Z3795,Z7558,Z615⟩,⟨Z1347,(R Z5117 u96 96),Z1347,Z1347⟩,⟨Z2060,Z5731,Z2060,Z2060⟩,⟨(R u53 Z2808 53),(R Z6825 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3260 u123 123) u128 128),Z7068,(R u65 Z34 65)⟩,⟨Z754,Z4276,(R Z7837 u110 110),Z754⟩,⟨Z1572,Z5330,Z1572,Z1572⟩,⟨Z2296,Z6102,Z2296,Z2296⟩⟩,⟨⟨(R u78 Z256 78),Z3481,Z7233,(R u78 Z256 78)⟩,⟨(R u68 Z999 68),Z4618,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1788,(R Z5494 u91 91),Z1788,Z1788⟩,⟨(R u48 Z2459 48),Z6354,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z450,Z3649,Z7434,Z450⟩,⟨Z1197,Z4994,Z1197,Z1197⟩,⟨Z1954,(R Z5626 u96 96),Z1954,Z1954⟩,⟨(R Z2692 u60 60),Z6594,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z644,Z3835,(R Z7619 u110 110),Z644⟩,⟨(R u124 Z1435 124),Z5143,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u121 Z2121 121),Z5778,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,(R Z6878 u110 110),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3331,Z7105,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z843 65),(R Z4408 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1615 64),Z5361,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2347,Z6170,Z2347,Z2347⟩⟩,⟨⟨Z307,Z3534,(R Z7274 u110 110),Z307⟩,⟨(R u117 Z1056 117),Z4704,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),(R Z5528 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u48 Z2476 48),Z6414,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨Z512,Z3712,Z7468,Z512⟩,⟨(R u57 Z1248 57),(R Z5043 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1990,Z5655,Z1990,Z1990⟩,⟨(R u117 Z2740 117),Z6662,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z3881,Z7654,(R (R u78 Z702 78) u110 110)⟩,⟨Z1487,(R Z5188 u120 120),Z1487,Z1487⟩,⟨Z2166,(R Z5833 u120 120),Z2166,Z2166⟩,⟨(R u121 Z2941 121),Z6920,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3382,Z7150,(R u68 Z164 68)⟩,⟨Z899,(R (R Z4454 u96 96) u120 120),Z899,Z899⟩,⟨(R u65 Z1689 65),Z5407,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2406 48),Z6222,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3575,(R Z7339 u110 110),(R u4 Z351 4)⟩,⟨Z1107,(R (R Z4933 u87 87) u120 120),Z1107,Z1107⟩,⟨(R u68 Z1862 68),(R Z5582 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2585,Z6474,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z560 4),Z3756,(R Z7508 u110 110),(R u4 Z560 4)⟩,⟨Z1315,Z5078,Z1315,Z1315⟩,⟨Z2024,(R Z5694 u120 120),Z2024,Z2024⟩,⟨(R u53 Z2757 53),Z6746,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z718,Z4120,Z7691,Z718⟩,⟨Z1518,(R Z5234 u87 87),Z1518,Z1518⟩,⟨Z2206,Z5974,Z2206,Z2206⟩,⟨(R u57 Z3015 57),(R Z6967 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3205 u110 110) u122 122) u128 128),Z7024,(R u65 Z22 65)⟩,⟨Z742,(R Z4212 u87 87),Z7784,Z742⟩,⟨Z1560,(R Z5290 u87 87),Z1560,Z1560⟩,⟨(R Z2240 u123 123),Z6054,(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨(R u65 Z208 65),Z3446,Z7200,(R u65 Z208 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4536,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1749,(R Z5449 u91 91),Z1749,Z1749⟩,⟨Z2445,Z6306,Z2445,Z2445⟩⟩,⟨⟨(R u1 Z405 1),Z3620,Z7414,(R u1 Z405 1)⟩,⟨Z1146,(R Z4975 u120 120),Z1146,Z1146⟩,⟨Z1931,(R Z5608 u96 96),Z1931,Z1931⟩,⟨(R Z2660 u123 123),Z6546,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z621 u14 14),Z3803,Z7569,(R Z621 u14 14)⟩,⟨Z1359,(R (R Z5123 u96 96) u120 120),Z1359,Z1359⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5748 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u53 Z2818 53),(R Z6835 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 (R u48 Z3272 48) 64),Z7073,(R u4 (R u1 Z39 1) 4)⟩,⟨Z758,(R Z4298 u120 120),(R Z7849 u110 110),Z758⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5341 u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2313,Z6122,Z2313,Z2313⟩⟩,⟨⟨(R u78 Z268 78),Z3491,Z7242,(R u78 Z268 78)⟩,⟨(R u68 Z1008 68),(R Z4636 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1799,(R (R Z5505 u91 91) u120 120),Z1799,Z1799⟩,⟨(R u48 Z2463 48),Z6366,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z464,Z3675,(R Z7440 u110 110),Z464⟩,⟨Z1207,Z5001,Z1207,Z1207⟩,⟨Z1966,(R Z5631 u96 96),Z1966,Z1966⟩,⟨(R u124 Z2707 124),(R Z6614 u110 110),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z680 78),Z3841,Z7634,(R u78 Z680 78)⟩,⟨Z1450,Z5149,Z1450,Z1450⟩,⟨(R u121 Z2128 121),(R Z5784 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2916 57),Z6885,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3351,Z7111,(R u4 Z149 4)⟩,⟨(R u65 Z854 65),(R Z4422 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1619 64),Z5371,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2353,Z6185,Z2353,Z2353⟩⟩,⟨⟨Z329,Z3540,Z7281,Z329⟩,⟨(R u117 Z1069 117),(R Z4715 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),(R Z5538 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6430,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z518,Z3719,(R Z7475 u110 110),Z518⟩,⟨(R u121 Z1279 121),(R Z5057 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2001,Z5662,Z2001,Z2001⟩,⟨(R u117 Z2744 117),Z6678,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z706,Z3885,(R Z7663 u110 110),Z706⟩,⟨Z1498,(R (R Z5195 u87 87) u96 96),Z1498,Z1498⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5858 u120 120),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6933,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3388,Z7161,(R u68 Z168 68)⟩,⟨Z913,(R Z4462 u96 96),Z913,Z913⟩,⟨(R u65 Z1700 65),(R Z5414 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2410 48),Z6242,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3582,Z7364,(R u68 Z365 68)⟩,⟨Z1114,(R Z4939 u96 96),Z1114,Z1114⟩,⟨(R u53 Z1877 53),(R Z5588 u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2607 u122 122),Z6486,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u4 Z566 4),Z3778,Z7525,(R u4 Z566 4)⟩,⟨Z1320,(R Z5088 u91 91),Z1320,Z1320⟩,⟨Z2028,Z5701,Z2028,Z2028⟩,⟨(R u53 Z2761 53),Z6762,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z723,Z4128,(R Z7701 u110 110),Z723⟩,⟨Z1533,(R (R Z5239 u87 87) u96 96),Z1533,Z1533⟩,⟨Z2212,Z5989,Z2212,Z2212⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z6973,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 (R u53 Z3122 53) 57),Z6986,(R u1 Z8 1)⟩,⟨Z731,(R Z4174 u120 120),Z7724,Z731⟩,⟨Z1544,(R Z5247 u87 87),Z1544,Z1544⟩,⟨Z2219,Z6006,Z2219,Z2219⟩⟩,⟨⟨(R u68 Z173 68),Z3417,Z7176,(R u68 Z173 68)⟩,⟨Z921,(R Z4468 u96 96),Z921,Z921⟩,⟨Z1720,(R (R Z5431 u91 91) u96 96),Z1720,Z1720⟩,⟨Z2416,Z6262,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z373 68),Z3591,Z7386,(R u68 Z373 68)⟩,⟨Z1121,(R Z4952 u91 91),Z1121,Z1121⟩,⟨(R u117 Z1900 117),(R (R Z5594 u96 96) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2618,Z6510,Z2618,Z2618⟩⟩,⟨⟨(R u68 Z583 68),Z3786,Z7540,(R u68 Z583 68)⟩,⟨Z1331,(R Z5101 u91 91),Z1331,Z1331⟩,⟨(R u48 Z2035 48),(R Z5713 u120 120),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2786 117),Z6791,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3211,Z7037,(R u65 Z27 65)⟩,⟨Z747,(R Z4248 u87 87),Z7805,Z747⟩,⟨Z1565,(R (R Z5309 u87 87) u120 120),Z1565,Z1565⟩,⟨(R u124 Z2271 124),Z6074,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z225,Z3465,Z7221,Z225⟩,⟨(R u4 Z980 4),Z4560,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1763,(R Z5462 u91 91),Z1763,Z1763⟩,⟨(R Z2450 u112 112),Z6322,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u65 Z424 65),Z3637,Z7424,(R u65 Z424 65)⟩,⟨Z1154,(R Z4981 u96 96),Z1154,Z1154⟩,⟨Z1945,(R Z5615 u96 96),Z1945,Z1945⟩,⟨Z2667,Z6557,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z631 78),Z3823,Z7582,(R u78 Z631 78)⟩,⟨Z1395,Z5129,Z1395,Z1395⟩,⟨(R u57 Z2095 57),Z5759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),Z6860,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u48 Z3284 48) 64),Z7080,Z88⟩,⟨(R Z779 u14 14),(R (R Z4320 u91 91) u96 96),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1607,(R Z5347 u96 96),Z1607,Z1607⟩,⟨Z2321,Z6142,Z2321,Z2321⟩⟩,⟨⟨Z289,Z3501,Z7259,Z289⟩,⟨(R u68 Z1016 68),Z4674,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1813,(R Z5513 u96 96),Z1813,Z1813⟩,⟨(R u64 (R u48 Z2468 48) 64),(R Z6386 u110 110),(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u78 Z473 78),Z3684,Z7450,(R u78 Z473 78)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5011,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R Z1974 u110 110),(R (R Z5643 u96 96) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2731 53),(R Z6638 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3873,Z7644,(R u78 Z689 78)⟩,⟨Z1473,Z5163,Z1473,Z1473⟩,⟨Z2149,(R Z5803 u120 120),Z2149,Z2149⟩,⟨(R u57 Z2922 57),Z6904,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3359,Z7122,(R u4 Z156 4)⟩,⟨Z882,(R Z4433 u96 96),Z882,Z882⟩,⟨(R u64 Z1624 64),Z5381,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u48 Z2362 48),Z6202,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3548,Z7295,(R u4 Z335 4)⟩,⟨Z1088,Z4732,Z1088,Z1088⟩,⟨(R u68 Z1848 68),Z5557,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6453,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z545 u91 91),Z3727,(R Z7483 u110 110),(R Z545 u91 91)⟩,⟨Z1299,(R Z5065 u87 87),Z1299,Z1299⟩,⟨Z2008,Z5671,Z2008,Z2008⟩,⟨(R u117 Z2750 117),Z6716,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z711,(R Z4064 u91 91),(R Z7674 u110 110),Z711⟩,⟨Z1504,(R (R Z5210 u87 87) u91 91),Z1504,Z1504⟩,⟨Z2190,(R Z5871 u120 120),Z2190,Z2190⟩,⟨(R u57 Z2955 57),Z6944,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 (R u117 Z3148 117) 121),(R Z6997 u110 110),(R u1 Z13 1)⟩,⟨Z735,Z4187,(R Z7744 u110 110),Z735⟩,⟨Z1553,(R Z5263 u87 87),Z1553,Z1553⟩,⟨Z2226,Z6022,Z2226,Z2226⟩⟩,⟨⟨(R u1 Z180 1),Z3424,Z7190,(R u1 Z180 1)⟩,⟨Z940,(R Z4500 u120 120),Z940,Z940⟩,⟨Z1735,(R (R Z5435 u91 91) u96 96),Z1735,Z1735⟩,⟨Z2438,(R Z6278 u110 110),Z2438,Z2438⟩⟩,⟨⟨Z384,Z3596,Z7401,Z384⟩,⟨Z1125,(R Z4960 u91 91),Z1125,Z1125⟩,⟨(R u117 Z1909 117),(R Z5599 u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2622,Z6526,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z590 68),Z3792,Z7554,(R u68 Z590 68)⟩,⟨(R Z1339 u122 122),Z5114,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u48 Z2050 48),Z5723,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2805 u120 120),Z6821,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3257,Z7047,(R u65 Z31 65)⟩,⟨Z751,(R Z4262 u96 96),(R Z7827 u110 110),Z751⟩,⟨Z1569,(R Z5325 u91 91),Z1569,Z1569⟩,⟨(R u124 Z2284 124),(R Z6086 u110 110),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z251,Z3471,Z7229,Z251⟩,⟨(R u4 Z987 4),Z4585,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1773,(R (R Z5477 u91 91) u120 120),Z1773,Z1773⟩,⟨(R u48 Z2456 48),Z6338,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u65 Z431 65),Z3644,(R Z7430 u110 110),(R u65 Z431 65)⟩,⟨Z1186,(R Z4989 u96 96),Z1186,Z1186⟩,⟨Z1949,(R (R Z5621 u96 96) u120 120),Z1949,Z1949⟩,⟨Z2689,Z6574,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z635 78),Z3829,Z7598,(R u78 Z635 78)⟩,⟨(R Z1418 u60 60),Z5136,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 Z2115 121),Z5766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z2873 64),Z6871,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3323,(R Z7091 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u1 Z814 1),(R Z4369 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1612,Z5352,Z1612,Z1612⟩,⟨(R Z2344 u110 110),Z6158,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨Z303,Z3528,(R Z7268 u110 110),Z303⟩,⟨(R u53 Z1038 53),(R Z4693 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1817,(R Z5519 u96 96),Z1817,Z1817⟩,⟨(R u48 Z2472 48),Z6406,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z490,Z3707,Z7461,Z490⟩,⟨(R u57 Z1239 57),Z5034,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1982,(R (R Z5649 u96 96) u120 120),Z1982,Z1982⟩,⟨(R u117 Z2737 117),(R Z6658 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3877,Z7649,(R u78 Z699 78)⟩,⟨Z1479,Z5171,Z1479,Z1479⟩,⟨Z2159,(R Z5824 u120 120),Z2159,Z2159⟩,⟨(R u57 Z2929 57),Z6911,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3376,Z7134,(R u68 Z161 68)⟩,⟨Z890,(R Z4446 u96 96),Z890,Z890⟩,⟨(R u1 Z1663 1),Z5395,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2403 48),Z6214,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3568,Z7305,(R u4 Z345 4)⟩,⟨Z1100,Z4919,Z1100,Z1100⟩,⟨(R u68 Z1857 68),(R Z5573 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2581,Z6470,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z554 4),Z3738,Z7502,(R u4 Z554 4)⟩,⟨Z1310,(R Z5075 u96 96),Z1310,Z1310⟩,⟨Z2014,(R Z5683 u120 120),Z2014,Z2014⟩,⟨(R u53 Z2754 53),Z6733,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z715,Z4104,(R Z7683 u110 110),Z715⟩,⟨Z1511,(R (R Z5222 u87 87) u96 96),Z1511,Z1511⟩,⟨Z2196,Z5962,Z2196,Z2196⟩,⟨(R u57 Z3012 57),Z6961,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3173 64),Z7019,(R u1 Z18 1)⟩,⟨Z739,(R Z4200 u87 87),(R Z7759 u110 110),Z739⟩,⟨Z1557,(R Z5276 u87 87),Z1557,Z1557⟩,⟨(R Z2236 u123 123),Z6042,(R Z2236 u123 123),(R Z2236 u123 123)⟩⟩,⟨⟨(R u65 Z202 65),Z3430,Z7196,(R u65 Z202 65)⟩,⟨(R Z966 u87 87),Z4511,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1743,(R (R Z5441 u91 91) u96 96),Z1743,Z1743⟩,⟨Z2442,Z6298,Z2442,Z2442⟩⟩,⟨⟨(R u1 Z396 1),Z3613,Z7409,(R u1 Z396 1)⟩,⟨Z1134,(R Z4965 u91 91),Z1134,Z1134⟩,⟨(R u117 Z1917 117),(R (R Z5604 u96 96) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2639,Z6541,Z2639,Z2639⟩⟩,⟨⟨Z618,Z3799,(R Z7561 u110 110),Z618⟩,⟨Z1348,(R Z5118 u96 96),Z1348,Z1348⟩,⟨(R (R Z2077 u112 112) u120 120),Z5741,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u53 Z2809 53),Z6827,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3263 u123 123),Z7069,(R u4 (R u1 Z36 1) 4)⟩,⟨Z755,Z4292,(R Z7838 u110 110),Z755⟩,⟨Z1573,(R Z5336 u120 120),Z1573,Z1573⟩,⟨Z2299,Z6110,Z2299,Z2299⟩⟩,⟨⟨(R u78 Z262 78),Z3483,(R Z7234 u110 110),(R u78 Z262 78)⟩,⟨(R u68 Z1002 68),Z4626,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1789,(R (R Z5495 u91 91) u120 120),Z1789,Z1789⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6358,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z456,Z3651,Z7435,Z456⟩,⟨Z1198,Z4996,Z1198,Z1198⟩,⟨Z1957,(R Z5627 u96 96),Z1957,Z1957⟩,⟨(R u124 Z2694 124),Z6602,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z645,Z3837,Z7620,Z645⟩,⟨(R u124 Z1436 124),(R Z5144 u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u121 Z2123 121),(R Z5779 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2879 64),(R Z6879 u110 110),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3337,Z7107,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z845 65),Z4416,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1616 64),Z5362,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u48 Z2349 48),Z6174,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z316,Z3536,Z7278,Z316⟩,⟨(R u117 Z1058 117),Z4706,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),Z5530,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2507,Z6418,Z2507,Z2507⟩⟩,⟨⟨Z514,Z3713,Z7469,Z514⟩,⟨(R u121 Z1268 121),Z5045,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1995,Z5657,Z1995,Z1995⟩,⟨(R u117 Z2741 117),Z6666,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z3882,(R Z7656 u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1495,(R Z5189 u120 120),Z1495,Z1495⟩,⟨Z2171,(R Z5834 u120 120),Z2171,Z2171⟩,⟨(R u121 Z2942 121),Z6924,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3384,Z7156,(R u68 Z165 68)⟩,⟨Z903,(R (R Z4455 u96 96) u120 120),Z903,Z903⟩,⟨(R u65 Z1692 65),(R Z5408 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2407 48),Z6226,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3577,Z7340,(R u4 Z352 4)⟩,⟨Z1108,(R Z4935 u87 87),Z1108,Z1108⟩,⟨(R u68 Z1863 68),(R Z5583 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2598,(R Z6478 u110 110),Z2598,Z2598⟩⟩,⟨⟨(R u4 Z561 4),Z3758,Z7509,(R u4 Z561 4)⟩,⟨Z1316,Z5080,Z1316,Z1316⟩,⟨Z2025,Z5696,Z2025,Z2025⟩,⟨(R u53 Z2758 53),Z6752,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z719,(R Z4124 u87 87),(R Z7693 u110 110),Z719⟩,⟨(R Z1526 u14 14),(R (R Z5235 u87 87) u96 96),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2207,Z5978,Z2207,Z2207⟩,⟨(R u124 Z3098 124),Z6968,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3206 u122 122) u128 128),Z7025,(R u65 Z23 65)⟩,⟨Z743,(R Z4224 u87 87),Z7785,Z743⟩,⟨Z1561,(R Z5301 u87 87),Z1561,Z1561⟩,⟨(R Z2241 u123 123),Z6058,(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3447,Z7209,(R u65 Z212 65)⟩,⟨Z970,(R Z4538 u120 120),Z970,Z970⟩,⟨Z1755,(R (R Z5450 u91 91) u120 120),Z1755,Z1755⟩,⟨Z2446,Z6309,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z415 65),Z3621,Z7415,(R u65 Z415 65)⟩,⟨Z1147,Z4977,Z1147,Z1147⟩,⟨Z1935,(R Z5609 u96 96),Z1935,Z1935⟩,⟨(R Z2661 u123 123),Z6549,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u78 Z626 78),Z3805,Z7572,(R u78 Z626 78)⟩,⟨Z1363,(R Z5125 u96 96),Z1363,Z1363⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5749 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u53 Z2819 53),Z6842,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 (R u48 Z3274 48) 64),Z7074,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u48 Z765 48),(R Z4299 u120 120),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5342 u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2316,Z6126,Z2316,Z2316⟩⟩,⟨⟨(R u78 Z269 78),Z3493,(R Z7244 u110 110),(R u78 Z269 78)⟩,⟨(R u68 Z1010 68),Z4644,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1802,(R Z5509 u96 96),Z1802,Z1802⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6370,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R Z465 u14 14),Z3677,Z7441,(R Z465 u14 14)⟩,⟨Z1208,Z5004,Z1208,Z1208⟩,⟨Z1969,(R Z5638 u96 96),Z1969,Z1969⟩,⟨(R Z2715 u120 120),Z6618,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u78 Z681 78),Z3854,Z7637,(R u78 Z681 78)⟩,⟨Z1469,(R Z5153 u120 120),Z1469,Z1469⟩,⟨Z2131,(R Z5785 u120 120),Z2131,Z2131⟩,⟨(R u57 Z2917 57),Z6886,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3352,Z7112,(R u4 Z152 4)⟩,⟨Z859,(R Z4424 u96 96),Z859,Z859⟩,⟨Z1620,Z5374,Z1620,Z1620⟩,⟨Z2354,Z6186,Z2354,Z2354⟩⟩,⟨⟨(R Z330 u87 87),Z3542,(R Z7283 u110 110),(R Z330 u87 87)⟩,⟨(R Z1070 u87 87),(R Z4716 u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u4 Z1834 4),Z5540,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6434 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z540 u91 91),Z3721,Z7476,(R Z540 u91 91)⟩,⟨(R u121 Z1280 121),(R (R Z5058 u87 87) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2002,Z5663,Z2002,Z2002⟩,⟨(R u117 Z2745 117),Z6682,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z707,Z3886,Z7665,Z707⟩,⟨Z1499,(R Z5202 u87 87),Z1499,Z1499⟩,⟨(R Z2186 u122 122),(R Z5859 u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2951 57),Z6934,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3390,Z7164,(R u68 Z169 68)⟩,⟨Z914,(R Z4464 u96 96),Z914,Z914⟩,⟨(R u65 Z1703 65),(R (R Z5418 u91 91) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2411 48),Z6246,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u68 Z366 68),Z3583,(R Z7366 u110 110),(R u68 Z366 68)⟩,⟨Z1116,Z4940,Z1116,Z1116⟩,⟨(R u53 Z1879 53),(R Z5589 u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2608 u122 122),Z6493,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u68 Z574 68),Z3780,Z7526,(R u68 Z574 68)⟩,⟨Z1322,(R (R Z5089 u91 91) u96 96),Z1322,Z1322⟩,⟨Z2029,(R Z5703 u120 120),Z2029,Z2029⟩,⟨(R u53 Z2762 53),Z6780,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z724,(R Z4137 u96 96),Z7706,Z724⟩,⟨(R u78 Z1534 78),(R (R Z5241 u87 87) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2214,Z5990,Z2214,Z2214⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z6976,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 (R u53 Z3123 53) 57),Z6992,(R u1 Z9 1)⟩,⟨Z732,(R Z4176 u120 120),(R Z7727 u110 110),Z732⟩,⟨(R u78 Z1545 78),(R (R Z5254 u87 87) u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2220,Z6010,Z2220,Z2220⟩⟩,⟨⟨(R u68 Z174 68),Z3418,Z7180,(R u68 Z174 68)⟩,⟨Z922,Z4476,Z922,Z922⟩,⟨Z1724,(R (R Z5432 u91 91) u96 96),Z1724,Z1724⟩,⟨Z2417,Z6266,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z377 68),Z3593,(R Z7392 u110 110),(R u68 Z377 68)⟩,⟨Z1122,(R Z4954 u91 91),Z1122,Z1122⟩,⟨(R u117 Z1903 117),(R Z5596 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2619,Z6514,Z2619,Z2619⟩⟩,⟨⟨(R u68 Z586 68),Z3787,Z7547,(R u68 Z586 68)⟩,⟨(R Z1336 u122 122),(R Z5102 u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u48 Z2038 48),Z5716,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2787 117),Z6801,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3221 64),Z7038,(R u65 Z28 65)⟩,⟨Z748,(R Z4250 u87 87),Z7809,Z748⟩,⟨Z1566,(R Z5312 u87 87),Z1566,Z1566⟩,⟨(R u124 Z2276 124),Z6075,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z228,Z3467,(R Z7223 u110 110),Z228⟩,⟨(R u4 Z982 4),Z4568,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1764,(R Z5468 u91 91),Z1764,Z1764⟩,⟨(R Z2451 u112 112),Z6326,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u65 Z427 65),Z3639,Z7425,(R u65 Z427 65)⟩,⟨Z1155,(R Z4982 u96 96),Z1155,Z1155⟩,⟨Z1946,(R Z5616 u96 96),Z1946,Z1946⟩,⟨Z2669,Z6561,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z632 78),Z3826,(R Z7584 u110 110),(R u78 Z632 78)⟩,⟨Z1397,Z5130,Z1397,Z1397⟩,⟨(R u57 Z2100 57),Z5762,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2844 117),Z6864,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3317,Z7083,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u78 Z785 78),(R (R Z4354 u91 91) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1608,(R (R Z5348 u96 96) u120 120),Z1608,Z1608⟩,⟨Z2334,Z6146,Z2334,Z2334⟩⟩,⟨⟨Z291,Z3503,(R Z7261 u110 110),Z291⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨Z1814,(R Z5515 u96 96),Z1814,Z1814⟩,⟨(R u48 Z2469 48),Z6390,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u78 Z478 78),Z3686,Z7455,(R u78 Z478 78)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5017 u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R Z1975 u110 110),(R Z5645 u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2732 53),Z6642,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3874,Z7646,(R u78 Z690 78)⟩,⟨Z1474,Z5164,Z1474,Z1474⟩,⟨Z2151,(R Z5812 u120 120),Z2151,Z2151⟩,⟨(R u57 Z2926 57),Z6905,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3372,(R Z7124 u110 110),(R u4 Z157 4)⟩,⟨Z885,(R Z4436 u96 96),Z885,Z885⟩,⟨(R u64 Z1625 64),(R Z5386 u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2365,Z6206,Z2365,Z2365⟩⟩,⟨⟨(R u4 Z339 4),Z3550,Z7299,(R u4 Z339 4)⟩,⟨Z1090,(R Z4908 u96 96),Z1090,Z1090⟩,⟨(R u68 Z1851 68),(R Z5562 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2560,Z6454,Z2560,Z2560⟩⟩,⟨⟨Z546,Z3733,Z7486,Z546⟩,⟨Z1300,(R Z5071 u87 87),Z1300,Z1300⟩,⟨Z2009,(R Z5676 u120 120),Z2009,Z2009⟩,⟨(R u117 Z2751 117),Z6719,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z712,(R Z4072 u96 96),Z7675,Z712⟩,⟨Z1505,(R (R Z5217 u87 87) u91 91),Z1505,Z1505⟩,⟨Z2191,Z5914,Z2191,Z2191⟩,⟨(R u57 Z2956 57),Z6947,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 (R u117 Z3149 117) 121),Z7003,(R u1 Z14 1)⟩,⟨Z736,Z4188,(R Z7755 u110 110),Z736⟩,⟨Z1554,(R (R Z5264 u87 87) u120 120),Z1554,Z1554⟩,⟨Z2228,Z6030,Z2228,Z2228⟩⟩,⟨⟨(R u1 Z181 1),Z3425,Z7191,(R u1 Z181 1)⟩,⟨Z941,Z4508,Z941,Z941⟩,⟨Z1736,(R (R Z5437 u91 91) u96 96),Z1736,Z1736⟩,⟨Z2439,Z6282,Z2439,Z2439⟩⟩,⟨⟨Z387,Z3601,Z7402,Z387⟩,⟨Z1126,(R Z4961 u91 91),Z1126,Z1126⟩,⟨(R u117 Z1911 117),(R Z5600 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2623,Z6533,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z592 68),Z3793,Z7555,(R u68 Z592 68)⟩,⟨(R Z1340 u122 122),(R Z5115 u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2053,Z5724,Z2053,Z2053⟩,⟨Z2806,Z6823,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3258 u123 123) u128 128),Z7051,(R u65 Z32 65)⟩,⟨Z752,(R Z4264 u96 96),(R Z7833 u110 110),Z752⟩,⟨Z1570,(R Z5327 u96 96),Z1570,Z1570⟩,⟨(R Z2290 u112 112),Z6090,(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨(R Z253 u14 14),Z3472,Z7230,(R Z253 u14 14)⟩,⟨(R u4 Z989 4),Z4586,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,(R Z5483 u91 91),Z1782,Z1782⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6342,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨Z436,Z3645,Z7431,Z436⟩,⟨Z1191,(R Z4990 u96 96),Z1191,Z1191⟩,⟨Z1950,(R Z5623 u96 96),Z1950,Z1950⟩,⟨(R Z2690 u60 60),Z6578,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z637,Z3830,Z7599,Z637⟩,⟨(R Z1419 u60 60),Z5137,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u121 Z2117 121),(R Z5775 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z2876 64),Z6872,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3325,Z7093,(R u68 (R u65 Z115 65) 68)⟩,⟨Z833,(R Z4372 u96 96),Z833,Z833⟩,⟨(R u64 Z1613 64),Z5355,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2345 u110 110),Z6162,(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨Z304,Z3530,Z7272,Z304⟩,⟨(R u53 Z1041 53),(R Z4696 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,(R Z5520 u96 96),Z1818,Z1818⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6409,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨Z493,Z3708,Z7462,Z493⟩,⟨(R u57 Z1242 57),Z5035,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1984,(R Z5652 u96 96),Z1984,Z1984⟩,⟨(R u117 Z2738 117),(R Z6660 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z3878,Z7650,(R (R u78 Z700 78) u110 110)⟩,⟨Z1484,(R Z5179 u120 120),Z1484,Z1484⟩,⟨Z2161,(R Z5828 u120 120),Z2161,Z2161⟩,⟨(R u121 Z2939 121),(R Z6913 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3378,Z7139,(R u68 Z162 68)⟩,⟨Z895,(R Z4452 u96 96),Z895,Z895⟩,⟨(R u1 Z1677 1),Z5403,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u48 Z2404 48),(R Z6217 u110 110),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3570,Z7318,(R u4 Z346 4)⟩,⟨Z1101,(R Z4923 u87 87),Z1101,Z1101⟩,⟨(R u68 Z1859 68),Z5575,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2582,Z6471,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z555 4),Z3739,Z7506,(R u4 Z555 4)⟩,⟨Z1311,Z5076,Z1311,Z1311⟩,⟨Z2018,Z5685,Z2018,Z2018⟩,⟨(R u53 Z2755 53),Z6736,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z716,(R Z4108 u120 120),Z7685,Z716⟩,⟨Z1513,(R (R Z5231 u87 87) u120 120),Z1513,Z1513⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z6962,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3174 64),Z7022,(R u65 Z20 65)⟩,⟨Z740,(R (R Z4202 u87 87) u96 96),(R Z7763 u110 110),Z740⟩,⟨Z1558,(R Z5283 u87 87),Z1558,Z1558⟩,⟨(R Z2238 u123 123),Z6046,(R Z2238 u123 123),(R Z2238 u123 123)⟩⟩,⟨⟨(R u65 Z206 65),Z3441,Z7197,(R u65 Z206 65)⟩,⟨(R Z967 u91 91),Z4512,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1744,(R (R Z5442 u91 91) u96 96),Z1744,Z1744⟩,⟨Z2443,Z6302,Z2443,Z2443⟩⟩,⟨⟨(R u1 Z398 1),Z3614,Z7411,(R u1 Z398 1)⟩,⟨Z1135,(R Z4966 u96 96),Z1135,Z1135⟩,⟨Z1919,(R Z5606 u96 96),Z1919,Z1919⟩,⟨Z2645,Z6542,Z2645,Z2645⟩⟩,⟨⟨Z619,Z3800,(R Z7562 u110 110),Z619⟩,⟨Z1349,(R Z5119 u96 96),Z1349,Z1349⟩,⟨(R Z2078 u112 112),(R Z5743 u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u53 Z2810 53),Z6831,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3266 64),Z7070,(R u4 (R u1 Z37 1) 4)⟩,⟨Z756,Z4293,Z7840,Z756⟩,⟨Z1595,Z5338,Z1595,Z1595⟩,⟨Z2308,Z6114,Z2308,Z2308⟩⟩,⟨⟨(R u78 Z263 78),Z3488,Z7235,(R u78 Z263 78)⟩,⟨(R u68 Z1004 68),Z4628,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1790,(R (R Z5499 u91 91) u120 120),Z1790,Z1790⟩,⟨(R u48 Z2461 48),Z6361,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z461 u14 14),Z3671,Z7436,(R Z461 u14 14)⟩,⟨Z1203,(R Z4998 u120 120),Z1203,Z1203⟩,⟨Z1962,(R (R Z5628 u96 96) u120 120),Z1962,Z1962⟩,⟨(R u124 Z2701 124),Z6606,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z651,Z3839,Z7621,Z651⟩,⟨(R (R Z1441 u91 91) u96 96),Z5146,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 Z2125 121),Z5781,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2882,Z6881,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3339,Z7108,(R u4 Z144 4)⟩,⟨(R u65 Z849 65),Z4418,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1617,Z5368,Z1617,Z1617⟩,⟨(R u48 Z2350 48),Z6178,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z322,Z3538,(R Z7279 u110 110),Z322⟩,⟨(R u117 Z1059 117),(R Z4713 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),Z5531,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6422,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z515,Z3715,Z7472,Z515⟩,⟨(R u121 Z1270 121),(R Z5052 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1998,(R Z5659 u120 120),Z1998,Z1998⟩,⟨(R u117 Z2742 117),Z6668,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z3883,Z7658,(R (R u78 Z704 78) u110 110)⟩,⟨Z1496,Z5192,Z1496,Z1496⟩,⟨Z2177,(R Z5853 u120 120),Z2177,Z2177⟩,⟨(R u121 Z2943 121),Z6926,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3385,(R Z7159 u110 110),(R u68 Z166 68)⟩,⟨Z908,(R (R Z4456 u96 96) u120 120),Z908,Z908⟩,⟨(R u65 Z1694 65),Z5410,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2408 48),Z6234,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u4 Z353 4),Z3579,Z7341,(R u4 Z353 4)⟩,⟨Z1110,(R Z4936 u87 87),Z1110,Z1110⟩,⟨(R u68 Z1864 68),Z5586,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2599,(R Z6480 u110 110),Z2599,Z2599⟩⟩,⟨⟨(R u4 Z563 4),Z3763,Z7516,(R u4 Z563 4)⟩,⟨Z1317,(R Z5084 u120 120),Z1317,Z1317⟩,⟨Z2026,Z5697,Z2026,Z2026⟩,⟨(R u53 Z2759 53),Z6758,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z720,Z4126,Z7694,Z720⟩,⟨Z1531,(R (R Z5236 u87 87) u96 96),Z1531,Z1531⟩,⟨Z2208,Z5982,Z2208,Z2208⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z6971,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3207 u110 110) u122 122) u128 128),Z7029,(R u65 Z24 65)⟩,⟨Z744,(R Z4232 u87 87),Z7801,Z744⟩,⟨Z1562,(R (R Z5303 u87 87) u120 120),Z1562,Z1562⟩,⟨Z2242,Z6061,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z214 65),Z3462,(R Z7211 u110 110),(R u65 Z214 65)⟩,⟨(R u4 Z973 4),(R Z4540 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1760,(R Z5452 u91 91),Z1760,Z1760⟩,⟨Z2447,Z6310,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z418 65),Z3632,Z7417,(R u65 Z418 65)⟩,⟨Z1150,Z4978,Z1150,Z1150⟩,⟨Z1937,(R Z5611 u96 96),Z1937,Z1937⟩,⟨(R Z2663 u123 123),Z6550,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u78 Z627 78),Z3806,(R Z7574 u110 110),(R u78 Z627 78)⟩,⟨Z1364,(R Z5126 u96 96),Z1364,Z1364⟩,⟨Z2083,Z5753,Z2083,Z2083⟩,⟨(R u53 Z2820 53),Z6843,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 (R u48 Z3278 48) 64),Z7076,(R u68 (R u65 Z63 65) 68)⟩,⟨Z766,(R Z4300 u120 120),Z766,Z766⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5343 u96 96),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2318,Z6129,Z2318,Z2318⟩⟩,⟨⟨(R u78 Z274 78),Z3495,Z7251,(R u78 Z274 78)⟩,⟨(R u68 Z1012 68),Z4646,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1803,(R Z5510 u96 96),Z1803,Z1803⟩,⟨(R u48 Z2465 48),Z6374,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z466 u14 14),Z3680,Z7444,(R Z466 u14 14)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5007,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z1971 u110 110),(R (R Z5639 u96 96) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2724 53),Z6622,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3861,(R Z7639 u110 110),(R u78 Z683 78)⟩,⟨Z1470,Z5155,Z1470,Z1470⟩,⟨Z2136,Z5788,Z2136,Z2136⟩,⟨(R u57 Z2918 57),Z6889,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3353,(R Z7114 u110 110),(R u4 Z153 4)⟩,⟨Z864,(R Z4425 u96 96),Z864,Z864⟩,⟨(R u64 Z1621 64),Z5376,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2356,Z6187,Z2356,Z2356⟩⟩,⟨⟨(R Z332 u87 87),Z3543,Z7285,(R Z332 u87 87)⟩,⟨Z1076,(R Z4718 u120 120),Z1076,Z1076⟩,⟨(R u4 Z1836 4),(R Z5547 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6438,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z541,Z3722,Z7477,Z541⟩,⟨(R Z1282 u91 91),(R Z5059 u87 87),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2003,Z5664,Z2003,Z2003⟩,⟨(R u117 Z2747 117),(R Z6690 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z708,(R Z3922 u96 96),Z7667,Z708⟩,⟨Z1500,(R (R Z5204 u87 87) u120 120),Z1500,Z1500⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5864 u120 120),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2952 57),Z6938,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3412,Z7165,(R u68 Z170 68)⟩,⟨Z915,(R Z4465 u96 96),Z915,Z915⟩,⟨Z1706,(R Z5422 u91 91),Z1706,Z1706⟩,⟨Z2412,Z6253,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z367 68),Z3585,Z7383,(R u68 Z367 68)⟩,⟨Z1117,Z4946,Z1117,Z1117⟩,⟨(R u53 Z1881 53),(R Z5590 u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2610 u122 122),Z6494,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u68 Z577 68),Z3782,(R Z7527 u110 110),(R u68 Z577 68)⟩,⟨Z1325,(R Z5090 u91 91),Z1325,Z1325⟩,⟨Z2030,(R Z5704 u120 120),Z2030,Z2030⟩,⟨(R u53 Z2763 53),Z6781,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z728,(R Z4138 u96 96),(R Z7708 u110 110),Z728⟩,⟨Z1535,(R (R (R Z5243 u87 87) u96 96) u120 120),Z1535,Z1535⟩,⟨Z2215,Z5994,Z2215,Z2215⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z6978 u110 110),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u117 Z3136 117) 121),Z6993,(R u1 Z11 1)⟩,⟨Z733,Z4185,Z7735,Z733⟩,⟨(R u78 Z1546 78),(R Z5257 u87 87),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2222,(R Z6014 u110 110),Z2222,Z2222⟩⟩,⟨⟨Z175,Z3420,Z7182,Z175⟩,⟨Z935,Z4484,Z935,Z935⟩,⟨Z1729,(R (R Z5433 u91 91) u96 96),Z1729,Z1729⟩,⟨Z2419,Z6270,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z378 68),Z3594,Z7398,(R u68 Z378 68)⟩,⟨Z1123,(R Z4955 u91 91),Z1123,Z1123⟩,⟨(R u117 Z1905 117),(R Z5597 u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2620,(R Z6518 u110 110),Z2620,Z2620⟩⟩,⟨⟨(R u68 Z587 68),Z3789,(R Z7548 u110 110),(R u68 Z587 68)⟩,⟨(R Z1337 u122 122),(R Z5111 u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u48 Z2044 48),Z5717,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2788 117),Z6816,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3229,Z7042,(R u65 Z29 65)⟩,⟨Z749,(R Z4252 u87 87),(R Z7812 u110 110),Z749⟩,⟨Z1567,(R Z5317 u91 91),Z1567,Z1567⟩,⟨(R u124 Z2278 124),Z6078,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3469,Z7227,(R Z249 u14 14)⟩,⟨(R u4 Z984 4),(R Z4576 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R (R Z5469 u91 91) u120 120),Z1765,Z1765⟩,⟨(R Z2452 u112 112),Z6330,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u65 Z428 65),Z3641,Z7426,(R u65 Z428 65)⟩,⟨Z1182,(R Z4985 u96 96),Z1182,Z1182⟩,⟨Z1947,(R Z5617 u96 96),Z1947,Z1947⟩,⟨Z2670,Z6562,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z633 78),Z3827,Z7588,(R u78 Z633 78)⟩,⟨Z1406,Z5133,Z1406,Z1406⟩,⟨(R u57 Z2102 57),Z5763,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2846 117),Z6867,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3319,Z7087,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u78 Z786 78),(R (R Z4356 u91 91) u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1609,(R Z5350 u96 96),Z1609,Z1609⟩,⟨Z2336,Z6150,Z2336,Z2336⟩⟩,⟨⟨Z301,Z3505,Z7266,Z301⟩,⟨(R u53 Z1027 53),(R Z4678 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1815,(R Z5516 u96 96),Z1815,Z1815⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6394,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u78 Z479 78),Z3689,(R Z7457 u110 110),(R u78 Z479 78)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5021,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z1976 u110 110),(R Z5646 u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2735 53),Z6646,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3875,Z7647,(R u78 Z692 78)⟩,⟨Z1475,(R Z5168 u120 120),Z1475,Z1475⟩,⟨Z2154,(R Z5813 u120 120),Z2154,Z2154⟩,⟨(R u57 Z2927 57),Z6909,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3373,Z7131,(R u4 Z158 4)⟩,⟨Z887,(R Z4437 u96 96),Z887,Z887⟩,⟨(R u64 Z1626 64),Z5388,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2401,Z6210,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z340 4),Z3563,Z7301,(R u4 Z340 4)⟩,⟨Z1093,Z4909,Z1093,Z1093⟩,⟨(R u68 Z1853 68),Z5564,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2573,Z6462,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z548 4),Z3735,Z7499,(R u4 Z548 4)⟩,⟨Z1302,(R Z5072 u87 87),Z1302,Z1302⟩,⟨Z2010,Z5678,Z2010,Z2010⟩,⟨(R u117 Z2752 117),Z6725,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z713,Z4080,Z7676,Z713⟩,⟨Z1507,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1507,Z1507⟩,⟨Z2194,Z5954,Z2194,Z2194⟩,⟨(R u57 Z3010 57),Z6953,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R Z7005 u110 110),(R u1 Z15 1)⟩,⟨Z737,(R Z4192 u87 87),Z7756,Z737⟩,⟨Z1555,(R Z5266 u87 87),Z1555,Z1555⟩,⟨Z2230,Z6034,Z2230,Z2230⟩⟩,⟨⟨(R u1 Z186 1),Z3427,Z7194,(R u1 Z186 1)⟩,⟨Z942,Z4509,Z942,Z942⟩,⟨Z1737,(R (R Z5438 u91 91) u96 96),Z1737,Z1737⟩,⟨Z2440,Z6286,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z389 1),Z3602,Z7405,(R u1 Z389 1)⟩,⟨Z1127,(R (R Z4962 u91 91) u120 120),Z1127,Z1127⟩,⟨(R u117 Z1913 117),(R Z5602 u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2634,Z6537,Z2634,Z2634⟩⟩,⟨⟨Z599,Z3794,(R Z7557 u110 110),Z599⟩,⟨Z1346,(R Z5116 u96 96),Z1346,Z1346⟩,⟨Z2057,(R Z5728 u120 120),Z2057,Z2057⟩,⟨(R u53 Z2807 53),Z6824,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3259 u123 123) u128 128),Z7053,(R u65 Z33 65)⟩,⟨Z753,Z4272,Z7834,Z753⟩,⟨Z1571,Z5329,Z1571,Z1571⟩,⟨Z2295,Z6094,Z2295,Z2295⟩⟩,⟨⟨(R Z254 u14 14),Z3477,Z7232,(R Z254 u14 14)⟩,⟨(R u4 Z990 4),Z4587,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,(R (R Z5484 u91 91) u120 120),Z1787,Z1787⟩,⟨(R u48 Z2458 48),Z6350,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z440,Z3647,Z7432,Z440⟩,⟨Z1195,Z4991,Z1195,Z1195⟩,⟨Z1951,(R Z5624 u96 96),Z1951,Z1951⟩,⟨(R Z2691 u60 60),Z6582,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z639,Z3833,(R Z7601 u110 110),Z639⟩,⟨(R Z1420 u60 60),Z5142,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u121 Z2119 121),Z5777,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z2877 64),Z6876,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3327,Z7095,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z840 65),(R Z4406 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,(R Z5359 u120 120),Z1614,Z1614⟩,⟨(R Z2346 u110 110),Z6164,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨Z306,Z3531,Z7273,Z306⟩,⟨(R u53 Z1043 53),Z4701,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1822 4),Z5521,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6410,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨Z509,Z3710,Z7466,Z509⟩,⟨(R u57 Z1245 57),Z5042,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1986,Z5654,Z1986,Z1986⟩,⟨(R u117 Z2739 117),Z6661,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z3880,Z7652,(R (R u78 Z701 78) u110 110)⟩,⟨Z1485,Z5185,Z1485,Z1485⟩,⟨Z2164,Z5830,Z2164,Z2164⟩,⟨(R u121 Z2940 121),Z6915,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3380,(R Z7141 u110 110),(R u68 Z163 68)⟩,⟨Z897,(R (R Z4453 u96 96) u120 120),Z897,Z897⟩,⟨Z1680,(R Z5404 u120 120),Z1680,Z1680⟩,⟨(R u48 Z2405 48),(R Z6218 u110 110),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u4 Z347 4),Z3574,Z7337,(R u4 Z347 4)⟩,⟨Z1104,(R (R Z4924 u87 87) u96 96),Z1104,Z1104⟩,⟨(R u68 Z1860 68),(R Z5577 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2583,Z6472,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z557 4),Z3741,Z7507,(R u4 Z557 4)⟩,⟨Z1313,Z5077,Z1313,Z1313⟩,⟨Z2021,Z5686,Z2021,Z2021⟩,⟨(R u53 Z2756 53),Z6740,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z717,Z4116,Z7688,Z717⟩,⟨Z1515,(R Z5233 u87 87),Z1515,Z1515⟩,⟨Z2204,Z5970,Z2204,Z2204⟩,⟨(R u57 Z3014 57),Z6964,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3183,(R Z7023 u110 110),(R u65 Z21 65)⟩,⟨Z741,(R (R Z4204 u87 87) u96 96),(R Z7783 u110 110),Z741⟩,⟨Z1559,(R (R Z5288 u87 87) u120 120),Z1559,Z1559⟩,⟨(R Z2239 u123 123),Z6050,(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨(R u65 Z207 65),Z3445,(R Z7198 u110 110),(R u65 Z207 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4524,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1746,(R Z5443 u91 91),Z1746,Z1746⟩,⟨Z2444,Z6304,Z2444,Z2444⟩⟩,⟨⟨(R u1 Z402 1),Z3619,Z7413,(R u1 Z402 1)⟩,⟨Z1137,Z4967,Z1137,Z1137⟩,⟨Z1924,(R Z5607 u96 96),Z1924,Z1924⟩,⟨Z2649,Z6545,Z2649,Z2649⟩⟩,⟨⟨(R Z620 u14 14),Z3801,Z7568,(R Z620 u14 14)⟩,⟨Z1358,(R Z5121 u96 96),Z1358,Z1358⟩,⟨(R (R Z2080 u112 112) u120 120),Z5745,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u53 Z2817 53),Z6833,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 (R u48 Z3267 48) 64),Z7071,(R u4 (R u1 Z38 1) 4)⟩,⟨Z757,Z4296,(R Z7843 u110 110),Z757⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5340 u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨Z2310,Z6118,Z2310,Z2310⟩⟩,⟨⟨Z264,Z3489,Z7236,Z264⟩,⟨(R u68 Z1006 68),Z4632,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1791,(R (R Z5504 u91 91) u120 120),Z1791,Z1791⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6362,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R Z462 u14 14),Z3674,Z7438,(R Z462 u14 14)⟩,⟨Z1205,Z5000,Z1205,Z1205⟩,⟨Z1963,(R Z5630 u96 96),Z1963,Z1963⟩,⟨(R u124 Z2706 124),Z6610,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z679 78),Z3840,Z7633,(R u78 Z679 78)⟩,⟨Z1447,Z5147,Z1447,Z1447⟩,⟨(R u121 Z2126 121),Z5782,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),Z6884,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3341,Z7109,(R u4 Z145 4)⟩,⟨(R u65 Z851 65),(R Z4421 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1618,(R Z5369 u120 120),Z1618,Z1618⟩,⟨(R u48 Z2351 48),Z6182,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R Z328 u87 87),Z3539,Z7280,(R Z328 u87 87)⟩,⟨(R u117 Z1067 117),(R Z4714 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z5536,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6426,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z517,Z3718,Z7474,Z517⟩,⟨(R u121 Z1271 121),(R Z5053 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1999,Z5661,Z1999,Z1999⟩,⟨(R u117 Z2743 117),(R Z6674 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z705,Z3884,Z7661,Z705⟩,⟨Z1497,(R (R Z5193 u87 87) u91 91),Z1497,Z1497⟩,⟨(R (R Z2183 u110 110) u122 122),Z5855,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2944 121),(R Z6928 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3386,Z7160,(R u68 Z167 68)⟩,⟨Z911,(R Z4461 u96 96),Z911,Z911⟩,⟨(R u65 Z1698 65),(R Z5413 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2409 48),Z6238,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3581,Z7356,(R u68 Z361 68)⟩,⟨Z1113,Z4938,Z1113,Z1113⟩,⟨(R u53 Z1874 53),(R Z5587 u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2602,Z6482,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z564 4),Z3775,(R Z7518 u110 110),(R u4 Z564 4)⟩,⟨Z1319,Z5086,Z1319,Z1319⟩,⟨Z2027,Z5700,Z2027,Z2027⟩,⟨(R u53 Z2760 53),(R Z6760 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z722,Z4127,Z7699,Z722⟩,⟨(R u78 Z1532 78),(R (R Z5237 u87 87) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2210,Z5986,Z2210,Z2210⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z6972,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3208 u110 110) u128 128),(R Z7031 u110 110),(R u65 Z25 65)⟩,⟨Z745,(R (R Z4238 u87 87) u120 120),Z7803,Z745⟩,⟨Z1563,(R Z5305 u87 87),Z1563,Z1563⟩,⟨(R u48 Z2243 48),Z6062,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3463,Z7213,(R u65 Z218 65)⟩,⟨(R u4 Z976 4),Z4550,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R Z5453 u91 91),Z1761,Z1761⟩,⟨(R Z2448 u112 112),Z6314,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u65 Z421 65),Z3633,Z7421,(R u65 Z421 65)⟩,⟨Z1151,(R Z4979 u96 96),Z1151,Z1151⟩,⟨Z1939,(R Z5612 u96 96),Z1939,Z1939⟩,⟨(R Z2665 u123 123),(R Z6553 u110 110),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u78 Z628 78),Z3808,Z7576,(R u78 Z628 78)⟩,⟨Z1367,Z5127,Z1367,Z1367⟩,⟨(R u57 Z2086 57),Z5755,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2821 53),Z6850,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3279 64),Z7077,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u48 Z768 48),Z4308,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z5344 u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2319,Z6130,Z2319,Z2319⟩⟩,⟨⟨Z277,Z3498,(R Z7253 u110 110),Z277⟩,⟨(R u68 Z1013 68),Z4648,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1805,(R Z5511 u96 96),Z1805,Z1805⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6378,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u78 Z467 78),Z3682,Z7447,(R u78 Z467 78)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5008 u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R Z1972 u110 110),(R Z5641 u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2725 53),Z6630,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3866,Z7640,(R u78 Z684 78)⟩,⟨Z1471,Z5156,Z1471,Z1471⟩,⟨Z2145,(R Z5792 u120 120),Z2145,Z2145⟩,⟨(R u57 Z2920 57),Z6892,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3355,Z7115,(R u4 Z154 4)⟩,⟨Z873,(R Z4428 u96 96),Z873,Z873⟩,⟨(R u64 Z1622 64),(R Z5378 u120 120),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2359 48),Z6193,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R Z333 u87 87),Z3546,(R Z7287 u110 110),(R Z333 u87 87)⟩,⟨Z1082,(R Z4720 u120 120),Z1082,Z1082⟩,⟨(R u4 Z1837 4),Z5550,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6442,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),Z3724,(R Z7479 u110 110),(R Z543 u91 91)⟩,⟨Z1288,(R (R Z5060 u87 87) u96 96),Z1288,Z1288⟩,⟨Z2004,(R Z5668 u120 120),Z2004,Z2004⟩,⟨(R u117 Z2748 117),(R Z6694 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z709,Z4052,(R Z7669 u110 110),Z709⟩,⟨Z1501,(R Z5206 u87 87),Z1501,Z1501⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5865 u120 120),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2953 57),Z6940,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3413,(R Z7168 u110 110),(R u68 Z171 68)⟩,⟨Z916,(R Z4466 u96 96),Z916,Z916⟩,⟨Z1712,(R (R Z5427 u91 91) u120 120),Z1712,Z1712⟩,⟨Z2414,Z6254,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z371 68),Z3586,(R Z7384 u110 110),(R u68 Z371 68)⟩,⟨Z1119,(R Z4948 u120 120),Z1119,Z1119⟩,⟨(R u53 Z1885 53),(R Z5592 u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2611 u122 122),Z6502,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z580 68),Z3783,Z7533,(R u68 Z580 68)⟩,⟨Z1326,(R (R Z5098 u91 91) u120 120),Z1326,Z1326⟩,⟨(R u48 Z2032 48),Z5707,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2784 117),Z6782,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z729,(R Z4140 u96 96),(R Z7719 u110 110),Z729⟩,⟨(R u78 Z1536 78),(R (R Z5245 u87 87) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2216,Z5998,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6979,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39040 ok39040)
