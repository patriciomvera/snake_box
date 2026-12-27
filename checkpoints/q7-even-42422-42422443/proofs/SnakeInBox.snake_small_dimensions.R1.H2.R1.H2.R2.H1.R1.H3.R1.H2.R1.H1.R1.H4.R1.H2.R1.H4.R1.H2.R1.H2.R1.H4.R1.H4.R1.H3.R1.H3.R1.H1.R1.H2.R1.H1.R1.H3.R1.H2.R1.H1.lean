import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s11066 : Store4 := (node (node (node (node (node (lf 548875) (lf 5436448837) (lf 1121531563521933528) (lf 548875)) (node (lf 1243039678253408274) (lf 52232641372183) (lf 3375481) (lf 1243039678253408274)) (node (lf 11611234443) (lf 1013431976446263456) (lf 131956831289446) (lf 11611234443)) (node (lf 68723570860077) (lf 7449731119) (lf 114362497499206) (lf 68723570860077))) (node (node (lf 9597722763) (lf 114912858267791) (lf 140203773386943) (lf 9597722763)) (node (lf 12416393367) (lf 136903762043081) (lf 1474612) (lf 12416393367)) (node (lf 105015105904783) (lf 1108016365787996326) (lf 7674638246268285353998) (lf 105015105904783)) (node (lf 12819308721) (lf 132507057856689) (lf 12819308721) (lf 12819308721))) (node (node (lf 95667176464522) (lf 123709085573265) (lf 3359023) (lf 95667176464522)) (node (lf 15100813465) (lf 1024097) (lf 113263388508236) (lf 15100813465)) (node (lf 837768498751226002) (lf 909421) (lf 103364159832086) (lf 837768498751226002)) (node (lf 14295867589) (lf 8121131093) (lf 14295867589) (lf 14295867589))) (node (node (lf 10805715085) (lf 14430134419) (lf 3359079) (lf 10805715085)) (node (lf 11342766245) (lf 139652943757518) (lf 123156980039726) (lf 11342766245)) (node (lf 12416622761) (lf 16175177933) (lf 8560289137286418513952) (lf 12416622761)) (node (lf 14564270279) (lf 991351) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1335443) (lf 1062963875027697860) (lf 1121530463204868280) (lf 1335443)) (node (lf 116558434312338) (lf 8191327264458147414166) (lf 3473785) (lf 116558434312338)) (node (lf 97318390243469) (lf 16443580613) (lf 138555109113976) (lf 97318390243469)) (node (lf 16980091067) (lf 16175194287) (lf 122059750096976) (lf 16980091067))) (node (node (lf 11476787339) (lf 8781650092566125297806) (lf 1148555359906676926) (lf 11476787339)) (node (lf 12416458905) (lf 136903762026697) (lf 1736788) (lf 12416458905)) (node (lf 11879686313) (lf 16175145191) (lf 122055320911886) (lf 11879686313)) (node (lf 12685025441) (lf 1085498367919390896) (lf 12685025441) (lf 12685025441))) (node (node (lf 2214731791) (lf 132506252353737) (lf 3359035) (lf 2214731791)) (node (lf 11476983971) (lf 1826911) (lf 123159530176596) (lf 11476983971)) (node (lf 101716973625493) (lf 1941707) (lf 8560009910810986151962) (lf 101716973625493)) (node (lf 127008023060679) (lf 2040053) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14027202705) (lf 119311307415701) (lf 3359083) (lf 14027202705)) (node (lf 12416524453) (lf 6510338081) (lf 102266661453876) (lf 12416524453)) (node (lf 16711622809) (lf 1941677) (lf 107763951239216) (lf 16711622809)) (node (lf 15638012101) (lf 974935) (lf 15638012101) (lf 15638012101)))) (node (node (node (lf 1188989886728962064) (lf 1062963875027648652) (lf 1711436585663037500) (lf 1188989886728962064)) (node (lf 117657945956498) (lf 9076798001593970114710) (lf 3416479) (lf 117657945956498)) (node (lf 130303739076749) (lf 134156258181316) (lf 14898978910) (lf 130303739076749)) (node (lf 139100905971885) (lf 17114718383) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 7453250302387237781643) (lf 62127843434573) (lf 3260681) (lf 7453250302387237781643)) (node (lf 1269787) (lf 9150593986187843240136) (lf 1966192) (lf 1269787)) (node (lf 16174686353) (lf 132506789404873) (lf 101165002326036) (lf 16174686353)) (node (lf 103366442483872) (lf 2023669) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 3288473613) (lf 8855378520966094717072) (lf 3522875) (lf 3288473613)) (node (lf 12148121765) (lf 8523604055) (lf 136355548954736) (lf 12148121765)) (node (lf 9002839869819446395028) (lf 1663147) (lf 7674638256163890004000) (lf 9002839869819446395028)) (node (lf 1035945575462789314) (lf 16980549845) (lf 1035945575462789314) (lf 1035945575462789314))) (node (node (lf 10403094675) (lf 1098997070630109332) (lf 3375473) (lf 10403094675)) (node (lf 15637881001) (lf 123710025179345) (lf 138550948364346) (lf 15637881001)) (node (lf 105016045559963) (lf 7584211047) (lf 7305757431078695960632) (lf 105016045559963)) (node (lf 5302231115) (lf 17114783959) (lf 5302231115) (lf 5302231115)))) (node (node (node (lf 1384601) (lf 52232104501263) (lf 139105000063164) (lf 1384601)) (node (lf 2214797335) (lf 123709622509781) (lf 3441023) (lf 2214797335)) (node (lf 97318524510375) (lf 108203214782563847118798918) (lf 107761535320076) (lf 97318524510375)) (node (lf 17114325179) (lf 13577312605488510992464) (lf 17114325179) (lf 17114325179))) (node (node (lf 918828891648401546) (lf 101553310987325458780586000) (lf 3211543) (lf 918828891648401546)) (node (lf 102264984453258) (lf 778267) (lf 95669054717996) (lf 102264984453258)) (node (lf 483379) (lf 16712016041) (lf 84672461881366) (lf 483379)) (node (lf 14161633475) (lf 2023603) (lf 14161633475) (lf 14161633475))) (node (node (lf 9731956877) (lf 712787) (lf 3440975) (lf 9731956877)) (node (lf 126455515512999) (lf 140202833862863) (lf 123156845821996) (lf 126455515512999)) (node (lf 1515577) (lf 8389501005) (lf 7969930276531855818784) (lf 1515577)) (node (lf 7047028807) (lf 16443416757) (lf 7047028807) (lf 7047028807))) (node (node (lf 12013723795) (lf 48934106587207) (lf 3482023) (lf 12013723795)) (node (lf 3959808043) (lf 123709958062288) (lf 126458199326806) (lf 3959808043)) (node (lf 9224227824150619963546) (lf 8523735143) (lf 108864268189756) (lf 9224227824150619963546)) (node (lf 13758980235) (lf 136905775325369) (lf 13758980235) (lf 13758980235))))) (node (node (node (node (lf 1204363) (lf 5436448781) (lf 1121531563521933496) (lf 1204363)) (node (lf 117110136283283) (lf 103367511432038939215151174) (lf 3408249) (lf 117110136283283)) (node (lf 6862972516324592599178) (lf 123709555343520) (lf 136354877866086) (lf 6862972516324592599178)) (node (lf 68723570810925) (lf 16175194343) (lf 122059079008326) (lf 68723570810925))) (node (node (lf 10403029131) (lf 122609439695047) (lf 1148555360443678942) (lf 10403029131)) (node (lf 14563877015) (lf 123709622493385) (lf 1523770) (lf 14563877015)) (node (lf 1450033) (lf 1108016365720617126) (lf 96766553096206) (lf 1450033)) (node (lf 12819308705) (lf 132506789224625) (lf 12819308705) (lf 12819308705))) (node (node (lf 113259362508938) (lf 123709085556937) (lf 3457327) (lf 113259362508938)) (node (lf 15100813457) (lf 696397) (lf 116561923440716) (lf 15100813457)) (node (lf 101716973740181) (lf 892971) (lf 114359276273686) (lf 101716973740181)) (node (lf 954875284611965122) (lf 8121131061) (lf 954875284611965122) (lf 954875284611965122))) (node (node (lf 11879456909) (lf 1744981) (lf 3408231) (lf 11879456909)) (node (lf 11879653543) (lf 1843297) (lf 131953073193006) (lf 11879653543)) (node (lf 12416622745) (lf 16175177901) (lf 127554087092256) (lf 12416622745)) (node (lf 15638012103) (lf 8523800663) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 1597587) (lf 936861435992506508) (lf 2072827) (lf 1597587)) (node (lf 116560313385109) (lf 9076798002144061571222) (lf 3219847) (lf 116560313385109)) (node (lf 103915728511117) (lf 16443580581) (lf 846777891659677752) (lf 103915728511117)) (node (lf 139100906021037) (lf 17114718439) (lf 127557308317776) (lf 139100906021037))) (node (node (lf 13624270987) (lf 8781650092566125265038) (lf 3416479) (lf 13624270987)) (node (lf 14563942553) (lf 136903762026649) (lf 1753174) (lf 14563942553)) (node (lf 11879686289) (lf 16712016103) (lf 82473304375316) (lf 11879686289)) (node (lf 12416589985) (lf 1085498367650955440) (lf 12416589985) (lf 12416589985))) (node (node (lf 3288473615) (lf 132506252353681) (lf 3391803) (lf 3288473615)) (node (lf 801734203301724323) (lf 6510338135) (lf 138552693194836) (lf 801734203301724323)) (node (lf 103915996881045) (lf 1941675) (lf 96767358402586) (lf 103915996881045)) (node (lf 127008023109831) (lf 16712114389) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1543675923) (lf 134704738771093) (lf 3391851) (lf 1543675923)) (node (lf 15637749925) (lf 6510288977) (lf 126455917625396) (lf 15637749925)) (node (lf 1116994424494424216) (lf 16980484301) (lf 108863462883376) (lf 1116994424494424216)) (node (lf 14564335817) (lf 17114800375) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1253521) (lf 52232238784583) (lf 139105000128748) (lf 1253521)) (node (lf 14362542231) (lf 1777753) (lf 3441021) (lf 14362542231)) (node (lf 8707709976289488486564) (lf 134156258181284) (lf 5903597691702104670220) (lf 8707709976289488486564)) (node (lf 1135011022429913260) (lf 16040714415) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 112711552835723) (lf 62128917192783) (lf 3326217) (lf 112711552835723)) (node (lf 10403070090) (lf 9150593986187843240088) (lf 2031736) (lf 10403070090)) (node (lf 8855234388183685070992) (lf 16712081641) (lf 114359142055956) (lf 8855234388183685070992)) (node (lf 13356277955) (lf 2007251) (lf 13356277955) (lf 13356277955))) (node (node (lf 3288604689) (lf 8855446076609906966672) (lf 3350935) (lf 3288604689)) (node (lf 810742502202319010) (lf 8523604047) (lf 95669054717996) (lf 810742502202319010)) (node (lf 3825524759) (lf 1126030764565676202) (lf 96767761055776) (lf 3825524759)) (node (lf 1035945575865450695) (lf 16980549813) (lf 1035945575865450695) (lf 1035945575865450695))) (node (node (lf 12013707411) (lf 9002984002601856041108) (lf 3408241) (lf 12013707411)) (node (lf 8560118009301034123428) (lf 123710025179297) (lf 138552156323916) (lf 8560118009301034123428)) (node (lf 103916399648923) (lf 8523751535) (lf 114361557975096) (lf 103916399648923)) (node (lf 647243) (lf 16577781975) (lf 647243) (lf 647243)))) (node (node (node (lf 1646745) (lf 100949364644900102929465414) (lf 1139548161054703804) (lf 1646745)) (node (lf 2214797333) (lf 119311441764553) (lf 3473791) (lf 2214797333)) (node (lf 97318524510351) (lf 108203214782563847118798886) (lf 114358605185036) (lf 97318524510351)) (node (lf 17114325167) (lf 13577312605488510992432) (lf 17114325167) (lf 17114325167))) (node (node (lf 112161729912970) (lf 123709085573325) (lf 3277079) (lf 112161729912970)) (node (lf 102264984453258) (lf 1558297153620230170) (lf 123156845821996) (lf 102264984453258)) (node (lf 12550840499) (lf 136905372803273) (lf 96767089967126) (lf 12550840499)) (node (lf 945866985711370435) (lf 1728691) (lf 945866985711370435) (lf 945866985711370435))) (node (node (lf 10805715087) (lf 14430150867) (lf 3342673) (lf 10805715087)) (node (lf 126455515504802) (lf 140202699579599) (lf 126455380754476) (lf 126455515504802)) (node (lf 8120639541) (lf 8389500973) (lf 8191291205416773091360) (lf 8120639541)) (node (lf 7047094345) (lf 8523817079) (lf 7047094345) (lf 7047094345))) (node (node (lf 14161207443) (lf 52232775721031) (lf 3359091) (lf 14161207443)) (node (lf 11745468587) (lf 1013431976446263456) (lf 126458870415456) (lf 11745468587)) (node (lf 1548349) (lf 7449927759) (lf 114361826410556) (lf 1548349)) (node (lf 13893198019) (lf 136905641238745) (lf 13893198019) (lf 13893198019))))) (node (node (node (node (lf 1335435) (lf 5167947789) (lf 1121531563521802424) (lf 1335435)) (node (lf 117110136316053) (lf 122610110881943) (lf 3424633) (lf 117110136316053)) (node (lf 97318390292621) (lf 843875) (lf 138553901154406) (lf 97318390292621)) (node (lf 12685107381) (lf 17114734831) (lf 127556637229126) (lf 12685107381))) (node (node (lf 11476770955) (lf 8781650092566125297862) (lf 1148555360443678910) (lf 11476770955)) (node (lf 10805780629) (lf 136904298930389) (lf 1671244) (lf 10805780629)) (node (lf 62125695688749) (lf 1908841) (lf 108861181181966) (lf 62125695688749)) (node (lf 12819243169) (lf 1085498367919587536) (lf 12819243169) (lf 12819243169))) (node (node (lf 113261375783055) (lf 132506252353741) (lf 3408183) (lf 113261375783055)) (node (lf 123156108083344) (lf 1024085) (lf 123158993305676) (lf 123156108083344)) (node (lf 103915996995733) (lf 13355938164704931299370) (lf 122055857782806) (lf 103915996995733)) (node (lf 56630687948871) (lf 8389566517) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 14026940557) (lf 5704818709) (lf 3424615) (lf 14026940557)) (node (lf 15637749927) (lf 6510338137) (lf 136351119769646) (lf 15637749927)) (node (lf 16711622837) (lf 2072813) (lf 103365233573926) (lf 16711622837)) (node (lf 14027399365) (lf 7986798679) (lf 14027399365) (lf 14027399365)))) (node (node (node (lf 1597603) (lf 1062963875027697804) (lf 2089211) (lf 1597603)) (node (lf 1252047977019793426) (lf 9076770979996205891734) (lf 3375485) (lf 1252047977019793426)) (node (lf 130304007577741) (lf 15637979301) (lf 12348842040) (lf 130304007577741)) (node (lf 12685058221) (lf 16040911055) (lf 122060286967896) (lf 12685058221))) (node (node (lf 11476885643) (lf 8781650092016033906830) (lf 3383707) (lf 11476885643)) (node (lf 14564139161) (lf 136904298930377) (lf 1835104) (lf 14564139161)) (node (lf 16174686381) (lf 15638257865) (lf 91269397528596) (lf 16174686381)) (node (lf 104466222612640) (lf 1085497268139327664) (lf 104466222612640) (lf 104466222612640))) (node (node (lf 5435957263) (lf 8855446076609906966728) (lf 3440955) (lf 5435957263)) (node (lf 99517413499043) (lf 6510338127) (lf 136354475212896) (lf 99517413499043)) (node (lf 9002857885867424759972) (lf 1958091) (lf 114359544709146) (lf 9002857885867424759972)) (node (lf 963883583378350274) (lf 16712114357) (lf 963883583378350274) (lf 963883583378350274))) (node (node (lf 1812111379) (lf 1098997070630109380) (lf 3457387) (lf 1812111379)) (node (lf 12416589993) (lf 6510223393) (lf 138550545711156) (lf 12416589993)) (node (lf 11584834534455804051498) (lf 16980484269) (lf 114361021104176) (lf 11584834534455804051498)) (node (lf 15638077641) (lf 16712130775) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1384593) (lf 44535523106831) (lf 1139548161054703804) (lf 1384593)) (node (lf 14362534034) (lf 66526426882133) (lf 3539325) (lf 14362534034)) (node (lf 8707655931444491223180) (lf 134155989450916) (lf 6493893502061884063756) (lf 8707655931444491223180)) (node (lf 1564735) (lf 1974385) (lf 1564735) (lf 1564735))) (node (node (lf 94567664820362) (lf 62127843418185) (lf 3260687) (lf 94567664820362)) (node (lf 12483518610) (lf 9150562459341049888920) (lf 2064508) (lf 12483518610)) (node (lf 434227) (lf 16175145161) (lf 127553281785876) (lf 434227)) (node (lf 13624729795) (lf 2007219) (lf 13624729795) (lf 13624729795))) (node (node (lf 5436088337) (lf 8855446076609906933904) (lf 3547567) (lf 5436088337)) (node (lf 6912598055) (lf 69825364418639) (lf 98967589650476) (lf 6912598055)) (node (lf 11437512784544570687526) (lf 8389533805) (lf 101165807632416) (lf 11437512784544570687526)) (node (lf 1646665) (lf 2007253) (lf 1646665) (lf 1646665))) (node (node (lf 14161191059) (lf 1098995421161226388) (lf 3441009) (lf 14161191059)) (node (lf 3154485291) (lf 123710025113761) (lf 131955220676686) (lf 3154485291)) (node (lf 9224227824150620029098) (lf 7584211023) (lf 118759604551736) (lf 9224227824150620029098)) (node (lf 13893214411) (lf 13872496543863466164312) (lf 13893214411) (lf 13893214411)))) (node (node (node (lf 1646761) (lf 114912858300559) (lf 1720444884563640414) (lf 1646761)) (node (lf 3825410069) (lf 136903762043093) (lf 1409068) (lf 3825410069)) (node (lf 105015240155303) (lf 108203214782563297027211302) (lf 6493974567954688507918) (lf 105015240155303)) (node (lf 140200551866543) (lf 13577312605488510795824) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 112161729937549) (lf 132505178595533) (lf 3211553) (lf 112161729937549)) (node (lf 158331889188880) (lf 794709) (lf 131952938975276) (lf 158331889188880)) (node (lf 12148170915) (lf 136905372803241) (lf 6936804516513626652694) (lf 12148170915)) (node (lf 117111747289283) (lf 1126035163149123762) (lf 117111747289283) (lf 117111747289283))) (node (node (lf 11879456911) (lf 14295916739) (lf 3424599) (lf 11879456911)) (node (lf 1384489) (lf 123160269340878) (lf 131952938975276) (lf 1384489)) (node (lf 8120639529) (lf 1974509) (lf 114359947362336) (lf 8120639529)) (node (lf 13490512069) (lf 8121147495) (lf 13490512069) (lf 13490512069))) (node (node (lf 12013756563) (lf 48934106488855) (lf 3391859) (lf 12013756563)) (node (lf 11611234467) (lf 123709958062240) (lf 131956428636256) (lf 11611234467)) (node (lf 33539064504365) (lf 7449927727) (lf 114362363281476) (lf 33539064504365)) (node (lf 13893197963) (lf 136905641107641) (lf 13893197963) (lf 13893197963))))) (node (node (node (node (lf 1597579) (lf 114912724033677) (lf 1121531562716496056) (lf 1597579)) (node (lf 98966248267922) (lf 9076798002144061571270) (lf 3449251) (lf 98966248267922)) (node (lf 95119232770189) (lf 15906709701) (lf 138554572243056) (lf 95119232770189)) (node (lf 12685107373) (lf 16175194319) (lf 8560289163674697580624) (lf 12685107373))) (node (node (lf 13624254603) (lf 8191291231262545068174) (lf 1148555360443547838) (lf 13624254603)) (node (lf 14563877013) (lf 123709622493337) (lf 1687630) (lf 14563877013)) (node (lf 16174686383) (lf 66528037642343) (lf 114358739402766) (lf 16174686383)) (node (lf 12685090977) (lf 1085498367919587504) (lf 12685090977) (lf 12685090977))) (node (node (lf 1140973581) (lf 123709085556881) (lf 3424567) (lf 1140973581)) (node (lf 11208532131) (lf 1024077) (lf 138552156323916) (lf 11208532131)) (node (lf 99517816152213) (lf 1958125) (lf 127553416003606) (lf 99517816152213)) (node (lf 12027664488512367419458) (lf 16980582645) (lf 12027664488512367419458) (lf 12027664488512367419458))) (node (node (lf 14027071633) (lf 119311307530389) (lf 3457383) (lf 14027071633)) (node (lf 11879653541) (lf 6510338129) (lf 138550143057966) (lf 11879653541)) (node (lf 16711622825) (lf 1941709) (lf 114360350015526) (lf 16711622825)) (node (lf 14564270277) (lf 974951) (lf 14564270277) (lf 14564270277)))) (node (node (node (lf 106663500726410) (lf 1062962225558880396) (lf 2056379) (lf 106663500726410)) (node (lf 10201784466) (lf 9076798002144061472918) (lf 3391869) (lf 10201784466)) (node (lf 103915460010125) (lf 15906414757) (lf 13959454800) (lf 103915460010125)) (node (lf 16980091061) (lf 17114718415) (lf 127558247841886) (lf 16980091061))) (node (node (lf 13624369291) (lf 1712209) (lf 3211529) (lf 13624369291)) (node (lf 7969822190145161576596) (lf 136904298930329) (lf 1884262) (lf 7969822190145161576596)) (node (lf 16174686377) (lf 15638257833) (lf 96766955749396) (lf 16174686377)) (node (lf 104466222547104) (lf 13651122103079349665842) (lf 104466222547104) (lf 104466222547104))) (node (node (lf 2214731789) (lf 8265082710607389065360) (lf 3473723) (lf 2214731789)) (node (lf 11611185315) (lf 6376054863) (lf 138553498501216) (lf 11611185315)) (node (lf 9002857885867424759956) (lf 1958059) (lf 127553684439066) (lf 9002857885867424759956)) (node (lf 1035941177416278210) (lf 2072821) (lf 1035941177416278210) (lf 1035941177416278210))) (node (node (lf 10134659219) (lf 972894631594852500) (lf 3285391) (lf 10134659219)) (node (lf 15637815465) (lf 53332287299617) (lf 131953878499386) (lf 15637815465)) (node (lf 11584834533905444192282) (lf 15906480301) (lf 122057602613296) (lf 11584834533905444192282)) (node (lf 15638143177) (lf 17114783975) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 1646737) (lf 52232238784527) (lf 139105000128700) (lf 1646737)) (node (lf 1677910037) (lf 66526963769431) (lf 3383707) (lf 1677910037)) (node (lf 91277957943850287122169894) (lf 134156257886372) (lf 6493974566855176880140) (lf 91277957943850287122169894)) (node (lf 4228341807) (lf 62129454063665) (lf 4228341807) (lf 4228341807))) (node (node (lf 112159850864778) (lf 62127843418129) (lf 3195157) (lf 112159850864778)) (node (lf 12483518602) (lf 9150593986187843141784) (lf 2080894) (lf 12483518602)) (node (lf 3959857203) (lf 16175145129) (lf 8559982887014198624278) (lf 3959857203)) (node (lf 14161600707) (lf 2023635) (lf 14161600707) (lf 14161600707))) (node (node (lf 5436219409) (lf 8855446076609772716176) (lf 3260743) (lf 5436219409)) (node (lf 95668787273890) (lf 140202833862871) (lf 102266124582956) (lf 95668787273890)) (node (lf 11437512784544167936022) (lf 7584194605) (lf 103364830920736) (lf 11437512784544167936022)) (node (lf 5436416071) (lf 2007221) (lf 5436416071) (lf 5436416071))) (node (node (lf 10403111059) (lf 1098997070629994644) (lf 3457393) (lf 10403111059)) (node (lf 3959791659) (lf 123709622460577) (lf 138552290541646) (lf 3959791659)) (node (lf 9224227824150620029082) (lf 7584210991) (lf 127555697705016) (lf 9224227824150620029082)) (node (lf 13758980291) (lf 13872496543863466164280) (lf 13758980291) (lf 13758980291)))) (node (node (node (lf 109962438312080) (lf 131405666967751) (lf 140204310257855) (lf 109962438312080)) (node (lf 10268893333) (lf 119311441764505) (lf 1425454) (lf 10268893333)) (node (lf 131403519221903) (lf 1108016365787996358) (lf 7674566188674247294990) (lf 131403519221903)) (node (lf 12819341489) (lf 132507192074417) (lf 12819341489) (lf 12819341489))) (node (node (lf 1216014781417381898) (lf 132506252353743) (lf 3277089) (lf 1216014781417381898)) (node (lf 1297089471455625232) (lf 794701) (lf 123157785346106) (lf 1297089471455625232)) (node (lf 12148170899) (lf 9150666052579047833768) (lf 101165136543766) (lf 12148170899)) (node (lf 13758963909) (lf 8389599349) (lf 13758963909) (lf 13758963909))) (node (node (lf 14026940559) (lf 14295916691) (lf 3473755) (lf 14026940559)) (node (lf 3825606697) (lf 139653010940110) (lf 138550008840236) (lf 3825606697)) (node (lf 8120639513) (lf 16980517101) (lf 8191327234213792120864) (lf 8120639513)) (node (lf 14027399367) (lf 8121147479) (lf 14027399367) (lf 14027399367))) (node (node (lf 14161240211) (lf 47834326425623) (lf 3424627) (lf 14161240211)) (node (lf 12550774955) (lf 123709957996704) (lf 138553498501216) (lf 12550774955)) (node (lf 68723570860085) (lf 8523735119) (lf 127556503011396) (lf 68723570860085)) (node (lf 927853687049044106) (lf 136904835801273) (lf 927853687049044106) (lf 927853687049044106))))))
set_option maxRecDepth 524288 in
private def p11066 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa8619182a1063d183e18b80eb0621101e1f5860e8577096415d41ab875606ac20344498892007c19e84068b8b0e14307438d84b60e321d6c27707570eb41a383aa88df0c14237426186ea0c1419382608143028404943e387c61712307c199084916561ea85948c1b0e142d744b985b211ea1d7c135075d03de07b816c878b03dc25c425787a2105a068c36f01a108461e2817f0821017e126825700be08b203dc07b00f20ef207dc02100b200d401b8043008207d41c980fa841708441a4820a8c170294044460986d20c4a217c42f086e0202115c34b06a20832113c2270455181e177858c8c0b0cfc00c82b68c07004c15b460183c6074a2ffc347069a083207dc36f01f517f605582b68bf70ffc19f45f986920d4408945e386da178a0b9c07d004605cc05c45f780fa0ef22e0c06b010105e604081790b81051e0a3808681c3038406b45f580da02022f9c023006d010e01080590085131616384c487b30f6412f82728aa3012c024855080ab0154026851c86830f741df83f70912120c233842b06320d04208447783ba11da2f8c0a7011517be030803c8873016c0224179886e10e20bbc023016502460bb817907720d3c212407780ee02421c6c3d90779072e1c683f30395164e0bf85928bc70f4c20d4189833206241da85e3083517b61ee847e8bd70f4c0c7841a81f703ec1a94175884e10a41dc817483d30d9c1eb8310836f16fc14e81e9036d17a61f58426881f06640c28429069e103a1e6c3eb079a059420245e7813e023a07ac38101e903461ea80d0886310c405e45e58146024a2f1c347069611721dac3b1076a10940bac34f02e909b612d8270837b06f413645e18026095a0b8c1710169177e07f81748b9303fc2dec185081d0cae19585bc8b3f0fbc1c58422836706cc0e642a181ca035a130c46f07ea118424041e987da0a8400e801b002e0f2c12d85c90b3e07a413041bf86ce06fc18843cf86ca0f3a2eec3cb05521012130c273051a01bc04741b787da06dc050808f04c2002c0e745db818611222dec3670b7917660e082730baf01cc04345d587aa0c421e7c3cf0621174e0e0825b05320f5413645b3847607d422ac3670b650de61f5842285070f9424d849908ce11541bc8283064a0a4c2034391872216ba2e7c19b072210a22e5c36707aa16f60e0831088db0d942364497871e16ba1b5c36b0825121e1e7836508250a260958129003d0986144828704c2023a1e3c3c708251216077833e88f70fac23cc38f0845116622c845505050d1602e804481eb03d41a24227869a089a23bc1b303a111ae235846288830494220446f87ca16f222ec40d08b90de6182837882df065c0b74319860a0c6218dc30506350ebe24b83ae88c3125c230443588de10d222bc46f08ad0d1623c834488b711e423b4453890e1212219c45308b50ebe23d83ae802310cc008442f885e00422e1c40d0b8516de11e85ce88170d842e542b1881a0ac21afc40b06bd16d620685b68b5f10342da4591881616422d3c40b0b5d0b561bf82d4881f103c2d34599881a1662213c40d084d10962068424885310342144423881a108a0bac40f02e905de207817682f3103c0bc441988161062209c40b082517460cc80b4805707d41064029808200a40158352843b017c10e802b00850aae1e582ab080916fe1f683cb053a1012204c00703fa16fa0dbc3ed05120a2c0db81ce880f101c1d88408855f0ab415745cd8b9a131a2e7c38703ea08a22e6c2c30995172e1c3823d075117261e582a90801171e182837d07ce035418d459381f2164a2e2c2d1083905060a083bc889f03e40cb816c8887110c22745c3870a1092248c29d050d0de61bc83188917028400f42af855e007a23ec49108fa0eba21bc48b086d1706035808c8b7f0744116424b8496007a223c487088d11fe243847f075d16ae233844e816f02b400f40b5816e000c05a4277826204bc00f426f84de0ecc13b442d881a0e44216448d881a0fbc1c5842488db102c2d5445d88da109222ac48708b9114622a845088cf11e423341cb83960c7a129c253091916b618285ac8b7b071418c45bb84da10560de800e86bf0d7c20a420f8382083a21fc1e9003d10c621f8431002116e6075833e88d30a64234446d877205d21c4c38907510d1623683448b6f0e1421145b587e2108a247c1c50b0510ae215848e8b670704104446984b60a2a159c01700360312158c38508510a3e158801b0565097e12e825f001d0a2614783b705110c76182831c885b067421241f9885a11a41a241f783f207dc00741b9805e06e403f800e8b63119424c42d587c60b5420e45af86d61062220c3570b5e0e6c220849708e1119624384648b5f03d4092811688d711ac1a245ad838a0c720b7c0f9027205ba2d5c3d10825110e23c8442886311bc21845a98366073a08ec0e3023a035a03ac437091610f2039c07500e60ef22d3c13b02e916961e583cd01150eee1dc83bb050d088e11181b50399168e20780ff06a5168603880868b3f078c00f45638ac60e5c2ae459d881a0fbc1de40d9823a038c06c459b8486007a2ccc39103361092224c16702d2007a129c49708910936126801704a5165e20780ff030e05e220bc40b082d0346068859583820c5a225c4910895164e09b816c8837102c20d446b892211aa2c8c3d10835) (ReplayFast.packedGroup 6 0x54c296411985b2130a072c18b0b4d019e17e82f90152019c08c40d786d20d4a05cc25b053609ca052c4c900e202942d085c90171031e06380e501ad0bde00c838885df15542ba82ef0ae509e6072801e8493181c2c4401d802e007409940e387da038a10ec54b0a9a0e5c2a74103800e00340814121824208741a941ab818603040d5833b055a0bdc1d641ab81860304224833b049206aa138c3df08ca114c1b8831904f20fd20a8c01b0bc1053607580f102a104f61e8827081af053409e80d6826f05fc09b439d87920ef21a1c3c90805072612781c885d70d1c211402b8b6e01640154239824a08e2069c0690c2e06fc12a4009810e002406942d587f217b2150c3cb054a091e1f5840484370194128416988de16c416a416782d2059c2ed82470605071e1f281c506f60b3c0f9825908b2086a035c59b00d612020dac0ab038d02260538088832f0d340da4155832e05520a6c3d70299053e1eb814e842300b4059409f801a0a82046c3d7013d01ae1e1839c8003025c03582810002023209bc42b089604dc108834302d90ace175855a82a30f5c0a841c785660ada040c0a7098e022201fc0490101000621a8457007e00040e3410d8c0600dc08680248923096c1f684908b9b005c00a833e853b0fb41e5829c816f007c05b80ef080516b62f78461035d16ae1aa8545832e094a08bc0f9022d0c8606a832084eb0ec41db82748a5311e42cf81d2811317c41eb8088898f099c13583bc810301b4040443f81e210fa1b6c09706d9131603080c488c70294062444f814e07ac15b444388c6131c267433d83d6095205ec09b01790b6e1ad82da853b0a74200433b86760cf400f43e78a4e08642c042158b12160c10a852883eb0e3c0fa822c844b07840f5822484fb08ec105427b84f609f42a2411786fa045a190c3e5098905561f38154836b0c8c19081b50bb1045e0cb844f01aa110c08b416b81e205aa262c37b0b5910761228302874301a4128437f87420d4a169c37f05a610721f9c38f04490ea611283a783c207421a8c3d50382082c3078246823307b42e640e384b60a7414540c981c6032408c80d68217042c1a8438386c20ea21b6c06b085d0ca60f784c4863f0db42c8424f8652172a0e5c44f0b5605020aac13902aa113a0e4c35d06520fcc1c181cb074e0e9418f81310392093a20dc42708520ec41a3841a87370fbc1cd43a9848a0ea22f6c1e70569025604a811e877709141c280a08523121c14a40a386ea08cc1cc407b881a0fc41de82910776028c03d444f8272113a2f3c0f902d9171e1ea8612898f0afc26345b5858a12a22cdc3c30b690f460f3827486bf0f441af4127848a049a223c5a904e5110614c82fc824f0d8409343e185fa0e8c17f43d3836204740d643ab848a0eaa1c3c24505fd0bee1fa839905260bea0c7c32701aa110204ac18f07a6105a02ec38700b901e603c8094829305240d84389802604ca0aac0d5089a111c0aa416f82de16ac2e3414181aa0502093c12707110f762128427071e0b721d7c35d062108f6131829480bb0174205402b86c208f401540bb805a02ea1cec3e1075d0e6e1c5831e86cb0d9418b428787e20a1a1b8c3050bd90bee11782fa86370dc41cd414186e20c9c1ee831a8017002c0068140819b03341ce40b9804602e2065c13d019511c61c583ef0641070e1c7847081fb079c0e140cb81fa032a238c1f508e102ee2f180ba87370c9c1cd4471847608a2230c063007910ce1a3834d041108e61bb839a8023004421982388783118423843638bc602ca150c2a1069a06ea130c60f067e0c420fcc3c104c103360fc8470814304b41b183a8813f0284049809f029d032e06680ca848f091c2cd45d983c607322c9c005001202ca125c2490495094e10882530b2503de09b817d01ed16d60ad83e107ed0c76182831c8b4b0f542ec40818136020204cc0990b4901be03785e68aa307bc302444186ee1102262c0f10bf5118e16084c487b302ac231408381060f62237c37b08dd0cae026855080ab015c02a41dd87920caa0d9c1dd036516a60ee85a881ff0fac2da40ed81fe061c0cc845c816f03b405b460380ca00f22fbc3d506290e8e0f582b486270f24189435180c60af2089c34f06a208b2017c347069e044a016c02f005a0d4a070c06901de0e8c09940c7818e038208dc3f10b8501761b081f50b6e046c02e802887670ecc1db84048997005c30143b583320ed225fc181097d132603082bd804600d214ac4c9057a0b04265426187ca0a54130410186aa0842018c101006117d61db83b30801132626782c50991170604b85c08bc701fc2fb459586ce1652083c10706a50ffe0f0801e87b3000c00483d8815b02b41ff81ef056901d603a80bc8b9b03c400f45a580d60202261c38f085102fe14080be88c707ac17b82b6811301cc044431d88fa118c18e4285810e16940394027813617d2012c025004e0d4a03bc285014601da24bc4a705a612da21dc25b05210e4e030801e8043089c0fa82250bfe0e4c01042db877e10420c8c2db092d05e60c885e2823f173416282c70985046e08d811f06a502fe04b806b02f1020605f80750101016602c802180420102046c43b0119186e052808a8c33000c01b461783da0e8c30ac06904a9184e1b4831080f701ec047436b87a20daa308c0630069)) (q (ReplayFast.packedGroup 6 0xe405f821300ae130411a803e809b001c03085f3001e012c0da82e30b3e173c02d83d9000302ac000404b800e018405580c5055a012c19c801e8097003c2f483eb03460d0a01fc18b007e0db403685388023084c1f382148003001c021800f0b3e078418b80010022098c13282b503ce15fc1cb856880230c5c000821d00da02fc008839701be15da008c04f012e00040088237085d0106114828e8003013c29385810a8616242b6804b000100461098011009a015c291402d8996019417f40298332061c0ba4007801e001c0168029051e00ec2cf82ff047607e201dc0ab07b2027415a4029800e0e540168027801e167c12940078bca003c03884790772130c003819f0342053c2e781990762105c0294007801e167c01685cf00e2130c0cc847907620e3c20683950102011c120802700520104003803b01fa075c08f407f896612bc24f81cb094500ee00280db03d60a9c13a801f060e0c3c23680f302c2014a013c2c3001e167c01685cf00e2016c04081eb071e0e5423c83b7098606641dc83b104ea11dc11681130692104c01381db0652053408a807e804f098c01d80b50432009c1024081801e167c01685cf00e2016c1ca82ff00bd01fe0c981b080bf132c02f405b871e0f640e8805b0082001c0fe83a880fb0bfc221407784a20bfa038c00f0526167c0e3405185fe0a8c1d04029824200a2023c1eb02a100fe1b681fb0a7d00b601683ce80770144023402d801e00b41bc834d068e083a016c00f06f20d1c1e3833a801f00fc007807102ee00b201cc5430ace054c2b9400f881a00b407d8395007e01fc01d802d00ee005c01c82bd003212340b8838b03de103404c80ef001e02d403e809b0bf100e61ca803b00fe01dc00c83ef0716123414782d9002e00fc0168023081a00e4040810501ae07fc0cb800d0239020601d8077015a00fc1ca807f003212340b881ef063206c2007c36907de0e2c011840d061a0c2c06781070bc602ec00781b90446067404f4077872a00fc03f803b005a01dc07583ef010205da04cc36f0421020620683d50bc501de03f803b007e00b41ca80230be617341f783d5028900ee01f802d007601fc03b8017057901de040826300760bc417982e3007e00b401180770c22026201dc03b007e02d407285cb0791026e08581990bbd026602a8273062e026404d403b807e174401f802d00fe00ec00b85f2807700fc016802300760204179802d0222043c08481ae81df0dbc2d180b4810301fc14785cb010102760f3820a805b020403f803f081a0e5404e82f10bfe082c07780eb06120c1c01640ef810202ce2e583ce805b0fbc0168144813b01fc0408389051d020604080b5007d0206040819905b2123414981c681030624221407f807e02d401f808100460fac206807f07fa0d8a03fc03f0102008c1f5840d00fe0fec1b1407f807e020403f83eb076a100a03fc02307d610340b980b300fe0e72040c08105e202741a383c70bfe0a9408f409d807e101c05a4081807e0fac2e883dc807f08c414882f305e200fc0538125083e02740df81ef056a070410580ef081a029c0f782b504d6099c1de82170102050c0d841bf881a172c044409d881a0272092c291007e0bc41188125072a123407580a706d60ad40f38433084a0ec40df436b872a094e2e580eb83de006419f80eb0b29049620683eb013b0a94044403f84620a4416c82f305e202741e782e3054e0a8c0218371032a066c0cc803f01de172a01fc36b04c600fc25a849f09460d540928253093a0344250437183820dc21e8c2a507910276118829105e202741e7c487079316d425a409d8382082a04bc097013a14fa1d3c4ed09aa06042744291874e0a42013c0270a690eb622782690415014e25084a3096a16ac24f405180a601421d3c23107130dac1134371886609d4212409b8a8e14ec1cb854280ab015404d40ef80c603ba03ac55d00ea15321b2c28908c10cee15284428657064c0a585f6862f0c5c2974231890e08c218cc2f30bf905460a882b6862f14d41cb853280eb01d42994231894a0b1c25a41c7894e08c425581c7095d0b0e25482c3094909ce2b1855280bf0e3c20681d1005201041a48007044a0e9c02f41f9895e12ac25484a703f212ca01cc023007108c62538231094906ee0fb8415037505162068362802f005c00982b4803307bc19f8019056902060a2808084c30da41304145828a085a114c47704e9017e1c7805f07e5089e25682c10969051e16384a480e70f541348317014e01cc0a3808083b307642564219895e0c9c25941e183c2074a10bc0a70bad08162b082b90a91080e1b7820c82230f5430441078222041a0bfc4d702fe137a0ddc00f04be06ea0fdc09d085d076e0f785b883af0f3c0f781d683b30bb4174858683a3089c0f081d0817b007417b82b6804f02f421e84370b82009c29b41d7867e03ac1b241d1871e08a411381fb03a1015602980548137015402b809a81df03bc00f404f809e162c0ec8580809f076c0eb8584808f013c28e80470a2d015619580550a41013e02780490a2902fe2b5852f0a7602fc2b7403f8a46154c297803f0a9505361eb814d0b3a0cfa04dc04b0a3d014602580510a2501d604d8075004d000610c80008403081410182010a3108162be82050a35084e10a8217042614920c5c5310a56) (q (ReplayFast.packedGroup 6 0x126000828905ba0c0c03480e10b960942007c013083e011404381390342067c0cd81a5032a16fc16b84b1012a01241aa809701320a2404d800f0aae11442bd849508220efc17684cc8137060424e409985ae0254221819b083e004c12d829b003a103406885a4812f096c034833d00a218540f2828d00de09ba024c5bf068a139c27b84ff0a1203e411981f3057e13cc04b828903aa012430b85ca8093149c2b9855d0092057c0ae8430812f13fc27b823309ce0e04091801d09be18541ab850f019902560cf82568027107c02280870342067c0cd81a50556025c25882f7063e0b5c009829f012a0a7c1eb808504d9025e0cf819b0342021c0d284b1000201d404b4095812a13fc28484ed02b60bba04bc2f7063e12d404ac355093e1514250408d893a060425a40798272003c228849500f2045c281850505b6136a03cc4e509ce0b6c2694045834a0114148808900f1011625881a5008a067c12b8226806b0b5c2204025804a00d2045c4d1099a000400b4089854e0a8c13b404583220b64022405f87de0e1420684710646065c19881cd0206017a043c1990945010e1aa8043028102062a081530ac901fe15585dd04ed01f61ad841080f308fc16c830080ef12d425784a30956129c252849f060a0dec07c835903e211ac1904057853a16fc078805680eb01940384073896e0b442554071810a02ba036c42d093d015e02b85be80cb01e4046406186ce0d4202fc39f06fd00de098834f069609dc01b83a503ca0eba02dc2dd02360b7a02cc4e30a020554277405781c60a7424881e30915015612d843b07fe0a2a029c25b088e0a1a028c1df04a9013e23e831d088a0a040ab404d86b603d2025c24506c20832023c1c50681011600082fc80870f0418d404187aa0eba01fc38b080d00f61e08398807709740de403986920d341d240138036004c12a4037866e0cd400f4033874e05fc0be818309e100b612f85ba804f133c25f84ba8043060425e401981a6093200bc01704920acc2af401785ca0ba41738558802b00cc0dd400f8bce0f140b64009858212b2003c3570471000e1aa80a280030e54007859f0002029c001847908f60e3c1d8800700320ad40f3822506920c42003c0150002003c00185cf0012121c0034009871e11ec2cf840d00b200b40e881eb089e08ec01f4007800209a4007800308f6001c13e83ac800f000c000800f0b9e0054134847b0b3e0e54004800700860bfc12083950b8e04cc07385f68013000c00784c30332173c00a847b0b3e0e540048329036205ec03f40098006000400784c3033200541348479076211ec053859f072a01f40f58017036217dc0748008802f171c19540158006003c23d859f0b9e016a001c00f0002029c0108015051e0f840108001014e005415a81e70746005c001800f004e00dc0d28038804f003c0018021002a00ec0d48027023d00e62198428802b00541ca800f0b3e008400180070072172c0284039800209a41ca800f0b3e008400180070b8e173c05e4015800209a40108003072a003c2cf8007034a10a41a385d4800700840078001014e000c14783e1004200040538003072a003c2cf8019002a0ad40f381e90c3500de30c860a802b00040018014804f105c20c83b105d5005605380950115000e0018021072a009a001c00f0002008400a8039005a029c1ca8037007a000c043817900fa07ac10d4039802a000413582690042003c2cf80a7072a1314151825304c217ba00ac021001e167c1ca8253001e000413582690042167c0538395008207ac1ec8251007200542cf83950013098418a804502920022022c261062a052c0044041801e173c00082690042167c0f0804705fe132c0228040808f003c2e78439000209a42cf81e10083080400884c0807307bc2a885cd00ed00a60c081168043003c1bc834707d600042068073011100062f28000800f07bc24240018082001c01480630002003c2cf803908f20084003802900c610340078039071e00041ca80410086043417f40438b3e011c2e7805e807301c4020800f072a00e2020c029008207ac1ca800f08f618541528379068e0f1c1e44041801e0de40208001068e0f1c1a6845505fe0a52020c00f00020de41a383c700f900fe07d803e80430084103823b04ea0a3a010c2ff00820082014c0290002001c007859f005a012c0f5804303c2087c294822108ee102413a803703860a3a021c04b03d6003c0038029000200b42cf85cf00b201341c78042809b0e54025800f000e00a4000802d03d6094401cc59f01d600e2025c0290002003c2cf839505fe1544139821903b1010e0fa803f881200da01cc5cb03f100a60078379068e167c23d81e1000e010c2f48001072a0f1c0cc80b5005207ac03283d104a900be16784a68053015417f823d00ea084c25340018002003c0d28429069a0d1c2f483d9000e02ac0da80290412079c15a81a508520d3422a40298352069420d80ab06ca0a8c08f4001801e00040d18429069a0d1c213804b07b2001c05581b5005208240e082d48053069c0d1841b085202ac2d6811f005e0a8c07483928003001c0078001099200a405a4001872a012c007859f007203ac1ec81b505c6173c02d80008073003c2cf85cf0096016c0f083d9000e016403080ab072a17cc02681ef00320cfc13c826301ba) (ReplayFast.packedGroup 5 0x167c25783cf090e12d40c8860d0722007425384b1093e12b41aa8233036e0054259401b803612ac0c884a7003a0b34256401d83220fc41e7825b0b3e11a414c806f050e16a4137401b8b3e12bc1828487096a0f9400e84b101fe0ac42598195077e173c00d849f01aa0df412c804e803b0b2c256859f0b9e00bc24f84af097204642598199064e0ae40b784a2803704d409c84a1081e128a002c185000a0e141c1840b0332016c1584005800a0e1422e809105620f5c098801b02c600da00dc13b029e06b423182f50b7a0294115401983c21804200401787960aa409e826f0bea10fc1d9401586ee0c9c01e81408027030c060801e80170ccc005400f87d60e142e180050705002e0d583ab048a0c0c01c804b06c2018c15780e7062500161e780870342067c0cd8199034a048c0ca8045000a167c06c800f0016005c00985bf0b5e0d1c2c88014802f167c09180ff06be005601980788027167c09182f7003a024c0e980150542095c17e80130066000408b84e2802b007417b859f0c2a01241f5848707961014019800101020162005c005033601141a281a1033e0694091812d02560c7c005801507aa01c41238019002d005617e82a705460a22005c1290256003c002859f008a06641ea825b07e21034005807b039e16a400d80b900de0152007c0050b3e011404381a1033606640d2840d001e0fc42df8035071a16bc09f83470bd6005409581290042023c02a402187ae0a7c0428052802b048c0ca8079096a0b04013400f801e00142cf80d9008a021c0d0819f033606640d28123032a019400a825705fa000415382a309c6140428382890042045a00ac345024600a4095831f0196017c0348071002e093402881e5010606ec00a81f7016a00c200bc59f0116005c27e84e109f6010c27f40718b3e000419e81e1002213d2034c59f051218540e980710022000427a405f87ae0fac15585dd016e0f32014c59f02460bdc00e86150092121c1e6800109c6140426e80290a0d01262cf82b70116005c27e84e109b2063c27d400f800a167c043819f0336048c0ca812d01fe0d7c0468078800b067c007835f000a003616b8226800b0014007804505ba04bc0d0819f034a022403a824b060500160cf800f06be107c0d0807f025a10840228087033606640d28123032a00cc0248079024604b403f8069081a017c1e980c9001a00141a982dd011210740ff406986be00cc16b81c900f101261ae800e802704e427c850309b613ac1f4815b078603dc0be853d0a1615c4226827f08fd003e022819f033606640d28013001e12c4024801d063e0b74000830303da090c0ef839b00ed)))) (q (q (ReplayFast.packedGroup 4 0x34255800308ea119423784af07160fbc24384b5000e12cc1df835508e610ac208817b07be114c1fb8159000208c41e7859b094216641eb80c7007617641914003894e121c25a8019064a000c256800d0956096400083cf04620d541ba8399045e0c0c20680c30182003c0e0806106ce03442198024801f001c2598019064a12840b5815b0a1a01aa003c00d0462006419284a7002a0f3c24384b5081a0fac16e82a1054a003c258835506ea001c00d8399045e0c0c054816502ce030c14280168037128c24384b508e610ac08083cd0941001e00d84a70462003400a82dd001e12c41ba83cf054a0a841f584ab00320c9424384b500da001c23a846508de00fc257400786aa0e64003822f093a0c0c0d185968037129c118800d002a0b7400784b106ea121c25a8355079e0a940f983cb07d612ac00c83250592103405880b50b26178c15d806d03ee00b422f802308b60e64003822f04061272006c015090e003200cc0b3046100561e7859f095e006c00a84ab003a0fac1e5847b0032123c253401d802a12ac00d859f095e0f3c00f84b10042129c0e2801d0b0611dc0204021890e12d4206801f096201740a3401f890e12d425980150956006c2cf84af079e0004193858d0b1e0a5c256801d0b66051a00ec4ab095e129c300848e802b) (ReplayFast.packedGroup 3 0x129424d84990b96116c2298325065a0cbc00982fa8007051c004800300020b8416285b30951000e16382c5094a174c2544001802a000416c82908003005424384b50462003400084b10006128c0028181093a0eec16e4005800a128400184a30272121c25a800709660efc00684ab00320c94253800f095e18041bd81c504e215e4249818d00fa1272007c001096208c412783ce800b000c2518007096600342558019064a129c24384b50b3612242418467026e11bc0ca848d095d000e00084b1070a001c259800d095608c400c8325094e121c25a85c5000a03b41f784a1093a12bc0ad8183008d000600c8325094e)) (q (ReplayFast.packedGroup 2 0x49c01540058b6a000c00282a505fa030c06080570126001c16384af03ba1292003c4ab054a000425b837300e60b1c1f182590b1a129413d85cb00ce0a0a002c001096e12cc00284af064e0b1c25285d30b6612ac0b484a6800b12cc0018005058e129c2d984a4800b000425b83db077e0dcc1aa82c705a6) (q (ReplayFast.packedGroup 1 0x425b800509620b1c252800b048a049c259849f07b6001c2538497058a07cc16985110952126c026838705f2127421c8299014200440d98432800f) (ReplayFast.packedGroup 0 0x121c25a80090006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11066 : (runProg 5 (evenMask 217) (s11066,get4 s11066 0) p11066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h91 h96 h109 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3973 u14 14) u15 15) u78 78) u79 79)
  have u66 := (R (R (R (R Z3974 u14 14) u15 15) u78 78) u79 79)
  have u3 := (R (R (R (R Z3975 u14 14) u15 15) u78 78) u79 79)
  have u67 := (R (R (R (R Z3976 u14 14) u15 15) u78 78) u79 79)
  have u27 := (R (R (R (R (R Z4736 u14 14) u15 15) u78 78) u79 79) u91 91)
  have u45 := (R (R (R (R (R Z4743 u14 14) u15 15) u78 78) u79 79) u109 109)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s11066 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u46 Z1935 46),(R Z3099 u128 128),(R u1 Z14 1)⟩,⟨(R (R Z462 u2 2) u14 14),Z2207,Z3858,(R (R Z462 u2 2) u14 14)⟩,⟨(R u117 Z1059 117),(R Z2505 u128 128),(R (R Z5047 u15 15) u79 79),(R u117 Z1059 117)⟩,⟨Z1509,(R u53 Z2822 53),(R (R Z7822 u64 64) u128 128),Z1509⟩⟩,⟨⟨(R u65 Z202 65),Z2010,Z3257,(R u65 Z202 65)⟩,⟨(R u68 Z580 68),Z2276,(R (R (R (R Z4735 u14 14) u15 15) u78 78) u79 79),(R u68 Z580 68)⟩,⟨Z1169,(R Z2661 u113 113),Z6976,Z1169⟩,⟨(R u96 Z1637 96),Z2898,(R u96 Z1637 96),(R u96 Z1637 96)⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),Z2065,Z3536,(R (R Z328 u67 67) u79 79)⟩,⟨(R u96 Z803 96),(R u46 (R u45 Z2351 45) 46),(R (R Z4838 u14 14) u78 78),(R u96 Z803 96)⟩,⟨(R Z1282 u91 91),(R u53 Z2721 53),(R (R Z7256 u64 64) u128 128),(R Z1282 u91 91)⟩,⟨(R u114 Z1755 114),(R u57 Z2949 57),(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩,⟨⟨(R u68 Z371 68),(R u121 Z2125 121),Z3784,(R u68 Z371 68)⟩,⟨(R u68 Z999 68),(R (R Z2453 u79 79) u109 109),(R (R Z4930 u15 15) u79 79),(R u68 Z999 68)⟩,⟨(R u96 Z1431 96),(R u117 Z2782 117),Z7486,(R u96 Z1431 96)⟩,⟨(R u68 Z1853 68),(R u57 (R u27 Z3003 27) 57),(R u68 Z1853 68),(R u68 Z1853 68)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1971 u110 110),(R Z3104 u128 128),(R u65 Z31 65)⟩,⟨(R (R Z488 u66 66) u78 78),Z2237,Z3862,(R (R Z488 u66 66) u78 78)⟩,⟨Z1114,(R u114 Z2600 114),(R (R Z5054 u15 15) u79 79),Z1114⟩,⟨(R u96 Z1530 96),(R u117 Z2836 117),(R (R Z7841 u64 64) u128 128),(R u96 Z1530 96)⟩⟩,⟨⟨(R u65 Z213 65),Z2027,(R Z3261 u128 128),(R u65 Z213 65)⟩,⟨(R u68 Z589 68),Z2282,(R (R (R (R Z4741 u14 14) u15 15) u78 78) u79 79),(R u68 Z589 68)⟩,⟨(R u96 Z1219 96),(R u114 Z2693 114),(R (R Z7035 u64 64) u128 128),(R u96 Z1219 96)⟩,⟨(R u96 Z1646 96),(R Z2909 u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩,⟨⟨(R u4 Z339 4),Z2073,Z3589,(R u4 Z339 4)⟩,⟨(R u65 Z849 65),Z2401,(R (R Z4861 u14 14) u78 78),(R u65 Z849 65)⟩,⟨Z1328,(R u117 Z2740 117),Z7305,Z1328⟩,⟨Z1799,(R u121 (R u114 Z2974 114) 121),Z1799,Z1799⟩⟩,⟨⟨(R u68 Z379 68),Z2177,Z3801,(R u68 Z379 68)⟩,⟨(R u68 Z1010 68),(R u46 Z2458 46),(R (R Z4938 u15 15) u79 79),(R u68 Z1010 68)⟩,⟨(R u96 Z1439 96),(R u117 (R u114 Z2786 114) 117),(R (R Z7666 u64 64) u128 128),(R u96 Z1439 96)⟩,⟨(R u68 Z1860 68),(R u57 (R u27 Z3015 27) 57),(R u68 Z1860 68),(R u68 Z1860 68)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z1976 u110 110),(R (R Z3180 u61 61) u64 64),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R (R Z543 u67 67) u91 91),Z2241,Z3875,(R (R Z543 u67 67) u91 91)⟩,⟨Z1121,(R u114 (R Z2607 u113 113) 114),(R (R Z6705 u64 64) u128 128),Z1121⟩,⟨Z1544,(R u117 Z2847 117),Z1544,Z1544⟩⟩,⟨⟨Z225,Z2033,Z3355,Z225⟩,⟨Z599,Z2289,(R (R (R (R Z4747 u14 14) u15 15) u78 78) u79 79),Z599⟩,⟨(R u96 Z1228 96),Z2698,(R (R Z7127 u64 64) u128 128),(R u96 Z1228 96)⟩,⟨(R (R u96 Z1658 96) u128 128),(R u121 Z2930 121),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z2079,Z3596,(R u4 Z346 4)⟩,⟨(R u114 Z908 114),(R u45 Z2413 45),(R (R Z4898 u14 14) u78 78),(R u114 Z908 114)⟩,⟨Z1338,(R u117 Z2751 117),Z7428,Z1338⟩,⟨(R Z1815 u67 67),(R u121 Z2978 121),(R Z1815 u67 67),(R Z1815 u67 67)⟩⟩,⟨⟨(R u65 Z418 65),(R Z2185 u110 110),Z3826,(R u65 Z418 65)⟩,⟨(R u68 Z1016 68),Z2485,(R (R Z4977 u15 15) u79 79),(R u68 Z1016 68)⟩,⟨Z1476,(R u53 Z2807 53),Z7690,Z1476⟩,⟨(R u53 Z1874 53),(R u121 Z3037 121),(R u53 Z1874 53),(R u53 Z1874 53)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z1995,(R (R Z3208 u110 110) u128 128),(R u68 Z171 68)⟩,⟨(R u4 Z551 4),Z2269,Z3883,(R u4 Z551 4)⟩,⟨Z1156,Z2634,(R (R Z6862 u64 64) u128 128),Z1156⟩,⟨(R u96 Z1583 96),(R Z2880 u64 64),(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨(R Z277 u66 66),Z2052,Z3424,(R Z277 u66 66)⟩,⟨(R (R Z650 u78 78) u109 109),(R u46 (R u45 Z2299 45) 46),(R (R Z4751 u14 14) u78 78),(R (R Z650 u78 78) u109 109)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u114 Z2707 114),(R (R Z7187 u64 64) u128 128),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u65 Z1703 65),(R u121 Z2938 121),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u68 Z361 68),(R u57 (R u45 Z2095 45) 57),Z3683,(R u68 Z361 68)⟩,⟨(R (R Z968 u67 67) u91 91),Z2435,(R (R Z4914 u15 15) u79 79),(R (R Z968 u67 67) u91 91)⟩,⟨Z1394,(R u53 Z2761 53),Z7474,Z1394⟩,⟨(R u4 Z1828 4),(R u121 Z2982 121),(R u4 Z1828 4),(R u4 Z1828 4)⟩⟩,⟨⟨(R u65 Z427 65),Z2191,Z3830,(R u65 Z427 65)⟩,⟨(R u53 Z1038 53),(R (R Z2501 u110 110) u128 128),(R (R Z5024 u15 15) u79 79),(R u53 Z1038 53)⟩,⟨Z1497,(R u53 Z2817 53),(R (R Z7753 u64 64) u128 128),Z1497⟩,⟨(R u117 Z1907 117),Z3088,(R u117 Z1907 117),(R u117 Z1907 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u46 Z1939 46),(R Z3100 u128 128),(R u65 Z28 65)⟩,⟨Z476,Z2210,Z3859,Z476⟩,⟨Z1070,(R (R Z2506 u110 110) u128 128),(R (R Z5048 u15 15) u79 79),Z1070⟩,⟨Z1518,(R u117 Z2833 117),(R (R Z7831 u64 64) u128 128),Z1518⟩⟩,⟨⟨(R u65 Z206 65),Z2014,(R Z3258 u128 128),(R u65 Z206 65)⟩,⟨(R u68 Z581 68),Z2279,(R (R (R (R Z4737 u14 14) u15 15) u78 78) u79 79),(R u68 Z581 68)⟩,⟨Z1182,(R Z2665 u113 113),(R (R Z6981 u64 64) u128 128),Z1182⟩,⟨(R u96 Z1638 96),Z2904,(R u96 Z1638 96),(R u96 Z1638 96)⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),Z2067,Z3540,(R (R Z329 u67 67) u79 79)⟩,⟨(R u96 Z804 96),(R u46 (R u45 Z2353 45) 46),(R (R Z4839 u14 14) u78 78),(R u96 Z804 96)⟩,⟨Z1317,(R u53 Z2725 53),(R (R Z7282 u64 64) u128 128),Z1317⟩,⟨(R Z1760 u66 66),(R u57 Z2950 57),(R Z1760 u66 66),(R Z1760 u66 66)⟩⟩,⟨⟨(R u68 Z372 68),Z2136,Z3786,(R u68 Z372 68)⟩,⟨(R u68 Z1002 68),Z2454,(R (R Z4933 u15 15) u79 79),(R u68 Z1002 68)⟩,⟨(R u96 Z1432 96),(R u117 Z2783 117),(R (R Z7488 u64 64) u128 128),(R u96 Z1432 96)⟩,⟨(R u68 Z1854 68),(R u57 Z3011 57),(R u68 Z1854 68),(R u68 Z1854 68)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1972 u110 110),(R u121 (R u117 Z3136 117) 121),(R u65 Z32 65)⟩,⟨(R (R Z492 u66 66) u78 78),Z2238,Z3868,(R (R Z492 u66 66) u78 78)⟩,⟨Z1116,(R u114 Z2601 114),Z6493,Z1116⟩,⟨Z1535,(R u117 Z2843 117),(R (R Z7842 u64 64) u128 128),Z1535⟩⟩,⟨⟨(R u65 Z214 65),Z2028,Z3331,(R u65 Z214 65)⟩,⟨(R u68 Z590 68),Z2284,(R (R (R (R Z4742 u14 14) u15 15) u78 78) u79 79),(R u68 Z590 68)⟩,⟨(R u96 Z1222 96),(R u114 Z2694 114),(R (R Z7052 u64 64) u128 128),(R u96 Z1222 96)⟩,⟨(R u96 Z1649 96),(R Z2910 u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R u4 Z340 4),Z2076,Z3591,(R u4 Z340 4)⟩,⟨(R Z859 u113 113),(R u45 Z2402 45),(R (R Z4866 u14 14) u78 78),(R Z859 u113 113)⟩,⟨Z1331,(R u117 Z2741 117),(R (R Z7342 u64 64) u128 128),Z1331⟩,⟨Z1808,(R u121 Z2975 121),Z1808,Z1808⟩⟩,⟨⟨(R u1 Z389 1),Z2178,Z3803,(R u1 Z389 1)⟩,⟨(R u68 Z1012 68),(R u46 Z2465 46),(R (R Z4947 u15 15) u79 79),(R u68 Z1012 68)⟩,⟨(R Z1444 u91 91),(R u117 Z2787 117),(R (R Z7672 u64 64) u128 128),(R Z1444 u91 91)⟩,⟨(R u68 Z1862 68),(R u121 Z3026 121),(R u68 Z1862 68),(R u68 Z1862 68)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z1982,(R (R Z3205 u110 110) u128 128),(R u68 Z168 68)⟩,⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z2242,Z3876,(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨Z1124,(R u114 (R Z2608 u113 113) 114),Z6716,Z1124⟩,⟨(R Z1551 u78 78),(R u117 Z2848 117),(R Z1551 u78 78),(R Z1551 u78 78)⟩⟩,⟨⟨Z264,Z2038,Z3359,Z264⟩,⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z2291,(R (R (R (R Z4748 u14 14) u15 15) u78 78) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1231,(R u114 Z2703 114),(R (R Z7162 u64 64) u128 128),Z1231⟩,⟨(R u65 Z1689 65),(R u121 Z2933 121),(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u4 Z351 4),Z2080,Z3613,(R u4 Z351 4)⟩,⟨(R Z911 u66 66),(R u45 Z2415 45),(R (R Z4904 u15 15) u79 79),(R Z911 u66 66)⟩,⟨(R u27 Z1349 27),(R u117 (R Z2752 u113 113) 117),(R (R Z7433 u64 64) u128 128),(R u27 Z1349 27)⟩,⟨(R Z1816 u67 67),(R u121 Z2979 121),(R Z1816 u67 67),(R Z1816 u67 67)⟩⟩,⟨⟨(R u65 Z421 65),Z2186,Z3827,(R u65 Z421 65)⟩,⟨Z1018,Z2487,(R (R Z5000 u15 15) u79 79),Z1018⟩,⟨Z1479,(R u53 Z2808 53),(R (R Z7722 u64 64) u128 128),Z1479⟩,⟨(R u53 (R u45 Z1885 45) 53),(R u121 Z3039 121),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z1998,(R Z3209 u110 110),(R u68 Z172 68)⟩,⟨(R u4 Z557 4),Z2270,Z3884,(R u4 Z557 4)⟩,⟨Z1158,Z2635,(R (R Z6873 u64 64) u128 128),Z1158⟩,⟨(R u96 Z1588 96),(R Z2881 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z2058,Z3427,(R (R Z279 u66 66) u78 78)⟩,⟨(R (R Z651 u79 79) u109 109),(R (R u45 Z2321 45) u61 61),(R (R Z4761 u14 14) u78 78),(R (R Z651 u79 79) u109 109)⟩,⟨(R u121 Z1268 121),Z2709,(R (R Z7237 u64 64) u128 128),(R u121 Z1268 121)⟩,⟨(R Z1706 u113 113),(R u121 Z2944 121),(R Z1706 u113 113),(R Z1706 u113 113)⟩⟩,⟨⟨(R u68 Z365 68),(R u121 Z2112 121),Z3696,(R u68 Z365 68)⟩,⟨(R (R Z969 u67 67) u91 91),Z2444,(R (R Z4916 u15 15) u79 79),(R (R Z969 u67 67) u91 91)⟩,⟨(R u27 Z1398 27),(R u53 Z2762 53),Z7476,(R u27 Z1398 27)⟩,⟨(R u4 Z1837 4),(R u57 Z3000 57),(R u4 Z1837 4),(R u4 Z1837 4)⟩⟩,⟨⟨(R u65 Z428 65),Z2194,Z3833,(R u65 Z428 65)⟩,⟨(R u117 Z1053 117),(R Z2502 u110 110),(R (R Z5037 u15 15) u79 79),(R u117 Z1053 117)⟩,⟨Z1500,(R u53 Z2818 53),(R (R Z7758 u64 64) u128 128),Z1500⟩,⟨(R u117 Z1909 117),Z3092,(R u117 Z1909 117),(R u117 Z1909 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u46 Z1942 46),(R Z3101 u128 128),(R u65 Z29 65)⟩,⟨Z482,Z2222,Z3860,Z482⟩,⟨Z1105,(R u57 (R u53 Z2518 53) 57),(R (R Z5049 u15 15) u79 79),Z1105⟩,⟨(R u96 Z1527 96),(R u117 Z2834 117),(R (R Z7832 u64 64) u128 128),(R u96 Z1527 96)⟩⟩,⟨⟨(R u65 Z207 65),Z2024,(R Z3259 u128 128),(R u65 Z207 65)⟩,⟨(R u68 Z583 68),Z2280,(R (R (R (R Z4739 u14 14) u15 15) u78 78) u79 79),(R u68 Z583 68)⟩,⟨Z1186,Z2666,(R (R Z7021 u64 64) u128 128),Z1186⟩,⟨(R u96 Z1640 96),(R Z2906 u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),Z2070,Z3574,(R (R Z332 u67 67) u79 79)⟩,⟨(R (R Z806 u78 78) u79 79),(R u46 (R u45 Z2354 45) 46),(R (R Z4842 u14 14) u78 78),(R (R Z806 u78 78) u79 79)⟩,⟨Z1320,(R (R u53 Z2736 53) u61 61),(R (R Z7291 u64 64) u128 128),Z1320⟩,⟨Z1782,(R u57 Z2953 57),Z1782,Z1782⟩⟩,⟨⟨(R u68 Z373 68),(R u46 Z2154 46),Z3787,(R u68 Z373 68)⟩,⟨(R u68 Z1006 68),(R u46 Z2455 46),(R (R Z4934 u15 15) u79 79),(R u68 Z1006 68)⟩,⟨(R u96 Z1433 96),(R u117 (R u114 Z2784 114) 117),(R (R Z7596 u64 64) u128 128),(R u96 Z1433 96)⟩,⟨(R u68 Z1857 68),(R u57 Z3013 57),(R u68 Z1857 68),(R u68 Z1857 68)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1974 u110 110),(R u121 (R u117 Z3142 117) 121),(R u65 Z33 65)⟩,⟨(R (R Z515 u3 3) u15 15),Z2239,Z3873,(R (R Z515 u3 3) u15 15)⟩,⟨Z1118,(R u114 Z2602 114),(R (R Z6529 u64 64) u128 128),Z1118⟩,⟨(R u96 Z1537 96),(R u117 Z2844 117),(R (R Z7847 u64 64) u128 128),(R u96 Z1537 96)⟩⟩,⟨⟨(R u65 Z218 65),Z2029,Z3341,(R u65 Z218 65)⟩,⟨(R u68 Z592 68),Z2285,(R (R (R (R Z4744 u14 14) u15 15) u78 78) u79 79),(R u68 Z592 68)⟩,⟨(R u96 Z1223 96),(R u114 Z2695 114),(R (R Z7106 u64 64) u128 128),(R u96 Z1223 96)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z2911 u128 128),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z2077,Z3593,(R u4 Z341 4)⟩,⟨Z895,(R u45 Z2403 45),(R (R Z4886 u14 14) u78 78),Z895⟩,⟨Z1336,(R u117 Z2744 117),(R (R Z7387 u64 64) u128 128),Z1336⟩,⟨(R Z1813 u67 67),(R u121 Z2976 121),(R Z1813 u67 67),(R Z1813 u67 67)⟩⟩,⟨⟨(R u1 Z392 1),(R Z2183 u110 110),Z3806,(R u1 Z392 1)⟩,⟨(R u68 Z1013 68),(R u46 Z2469 46),(R (R Z4950 u15 15) u79 79),(R u68 Z1013 68)⟩,⟨(R Z1469 u61 61),(R u117 Z2788 117),(R (R Z7677 u64 64) u128 128),(R Z1469 u61 61)⟩,⟨(R u68 Z1863 68),(R u121 Z3028 121),(R u68 Z1863 68),(R u68 Z1863 68)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z1984,(R Z3206 u128 128),(R u68 Z169 68)⟩,⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z2245,Z3879,(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨Z1125,(R u114 (R Z2610 u113 113) 114),Z6719,Z1125⟩,⟨Z1553,Z2859,Z1553,Z1553⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z2042,Z3386,(R (R Z275 u66 66) u78 78)⟩,⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z2292,(R (R (R (R Z4749 u14 14) u15 15) u78 78) u79 79),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u114 Z2704 114),(R (R Z7172 u64 64) u128 128),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u65 Z1698 65),(R u121 Z2934 121),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u4 Z352 4),Z2081,Z3620,(R u4 Z352 4)⟩,⟨(R u27 Z935 27),Z2418,(R (R Z4905 u15 15) u79 79),(R u27 Z935 27)⟩,⟨(R u27 Z1363 27),(R u53 Z2755 53),(R (R Z7443 u64 64) u128 128),(R u27 Z1363 27)⟩,⟨Z1818,(R u121 (R u114 Z2980 114) 121),Z1818,Z1818⟩⟩,⟨⟨(R u65 Z422 65),(R Z2187 u110 110),Z3828,(R u65 Z422 65)⟩,⟨(R u53 Z1027 53),Z2489,(R (R Z5008 u15 15) u79 79),(R u53 Z1027 53)⟩,⟨Z1495,(R u53 Z2809 53),(R (R Z7726 u64 64) u128 128),Z1495⟩,⟨(R u117 Z1900 117),(R Z3073 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z2007,(R (R Z3232 u61 61) u64 64),(R u68 Z173 68)⟩,⟨(R u4 Z560 4),Z2271,(R (R (R (R Z4733 u14 14) u15 15) u78 78) u79 79),(R u4 Z560 4)⟩,⟨Z1160,Z2639,Z6934,Z1160⟩,⟨Z1594,(R Z2883 u64 64),Z1594,Z1594⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z2059,Z3470,(R (R Z280 u66 66) u78 78)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R u46 (R u45 Z2349 45) 46),(R (R Z4764 u14 14) u78 78),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u121 Z1270 121),Z2710,Z7238,(R u121 Z1270 121)⟩,⟨Z1743,(R u121 (R Z2945 u113 113) 121),Z1743,Z1743⟩⟩,⟨⟨(R u68 Z366 68),(R u121 Z2117 121),Z3719,(R u68 Z366 68)⟩,⟨Z970,(R (R Z2449 u79 79) u109 109),(R (R Z4917 u15 15) u79 79),Z970⟩,⟨(R u27 Z1403 27),(R u117 (R u114 Z2780 114) 117),(R (R Z7478 u64 64) u128 128),(R u27 Z1403 27)⟩,⟨(R u68 Z1848 68),(R u57 Z3001 57),(R u68 Z1848 68),(R u68 Z1848 68)⟩⟩,⟨⟨(R u65 Z430 65),Z2198,Z3835,(R u65 Z430 65)⟩,⟨(R u117 Z1056 117),(R (R Z2503 u110 110) u128 128),(R (R Z5038 u15 15) u79 79),(R u117 Z1056 117)⟩,⟨Z1505,(R u53 Z2819 53),(R (R Z7807 u64 64) u128 128),Z1505⟩,⟨(R u117 Z1913 117),Z3094,(R u117 Z1913 117),(R u117 Z1913 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z1963,(R Z3103 u128 128),(R u65 Z30 65)⟩,⟨(R (R Z487 u66 66) u78 78),Z2236,Z3861,(R (R Z487 u66 66) u78 78)⟩,⟨Z1108,(R u114 Z2598 114),(R (R Z5052 u15 15) u79 79),Z1108⟩,⟨(R u96 Z1528 96),(R u117 Z2835 117),Z7840,(R u96 Z1528 96)⟩⟩,⟨⟨(R u65 Z208 65),Z2025,(R Z3260 u128 128),(R u65 Z208 65)⟩,⟨(R u68 Z587 68),Z2281,(R (R (R (R Z4740 u14 14) u15 15) u78 78) u79 79),(R u68 Z587 68)⟩,⟨(R u96 Z1217 96),Z2671,(R (R Z7026 u64 64) u128 128),(R u96 Z1217 96)⟩,⟨(R u96 Z1644 96),(R Z2907 u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R u4 Z335 4),Z2071,Z3575,(R u4 Z335 4)⟩,⟨(R u65 Z840 65),(R u46 (R u45 Z2356 45) 46),(R (R Z4847 u14 14) u78 78),(R u65 Z840 65)⟩,⟨Z1322,(R u117 Z2737 117),(R (R Z7292 u64 64) u128 128),Z1322⟩,⟨(R Z1787 u3 3),(R u121 Z2973 121),(R Z1787 u3 3),(R Z1787 u3 3)⟩⟩,⟨⟨(R u68 Z378 68),Z2166,Z3789,(R u68 Z378 68)⟩,⟨(R u68 Z1008 68),(R u46 Z2456 46),(R (R Z4935 u15 15) u79 79),(R u68 Z1008 68)⟩,⟨(R u96 Z1438 96),(R u117 (R u114 Z2785 114) 117),(R (R Z7622 u64 64) u128 128),(R u96 Z1438 96)⟩,⟨(R u68 Z1859 68),(R u57 (R u27 Z3014 27) 57),(R u68 Z1859 68),(R u68 Z1859 68)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z1975 u110 110),(R u121 (R u117 Z3149 117) 121),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z2240,Z3874,(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨Z1119,(R u114 Z2605 114),(R (R Z6669 u64 64) u128 128),Z1119⟩,⟨(R u96 Z1539 96),(R u117 Z2846 117),(R (R Z7852 u64 64) u128 128),(R u96 Z1539 96)⟩⟩,⟨⟨(R u65 Z219 65),Z2030,Z3352,(R u65 Z219 65)⟩,⟨Z595,Z2287,(R (R (R (R Z4746 u14 14) u15 15) u78 78) u79 79),Z595⟩,⟨(R u96 Z1226 96),(R u114 Z2696 114),(R (R Z7117 u64 64) u128 128),(R u96 Z1226 96)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z2078,Z3594,(R u4 Z345 4)⟩,⟨(R u114 Z897 114),(R u45 Z2412 45),(R (R Z4887 u14 14) u78 78),(R u114 Z897 114)⟩,⟨Z1337,(R u117 Z2745 117),(R (R Z7397 u64 64) u128 128),Z1337⟩,⟨(R Z1814 u67 67),(R u121 (R u114 Z2977 114) 121),(R Z1814 u67 67),(R Z1814 u67 67)⟩⟩,⟨⟨(R u65 Z415 65),(R Z2184 u110 110),Z3823,(R u65 Z415 65)⟩,⟨(R u68 Z1015 68),Z2472,(R (R Z4975 u15 15) u79 79),(R u68 Z1015 68)⟩,⟨(R Z1473 u61 61),(R u117 Z2789 117),(R (R Z7686 u64 64) u128 128),(R Z1473 u61 61)⟩,⟨(R u68 Z1864 68),(R u121 Z3036 121),(R u68 Z1864 68),(R u68 Z1864 68)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z1986,(R (R Z3207 u110 110) u128 128),(R u68 Z170 68)⟩,⟨(R u4 Z548 4),Z2248,Z3881,(R u4 Z548 4)⟩,⟨Z1151,(R u114 (R Z2611 u113 113) 114),Z6781,Z1151⟩,⟨(R u27 Z1564 27),Z2878,(R u27 Z1564 27),(R u27 Z1564 27)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z2046,Z3413,(R (R Z276 u66 66) u78 78)⟩,⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z2293,(R (R (R (R Z4750 u14 14) u15 15) u78 78) u79 79),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u57 Z1242 57),(R u114 Z2705 114),Z7186,(R u57 Z1242 57)⟩,⟨(R u65 Z1700 65),(R u121 Z2937 121),(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩,⟨⟨(R u4 Z353 4),Z2082,Z3647,(R u4 Z353 4)⟩,⟨(R (R Z964 u67 67) u91 91),Z2433,(R (R Z4907 u15 15) u79 79),(R (R Z964 u67 67) u91 91)⟩,⟨(R u27 Z1367 27),(R u53 Z2757 53),(R (R Z7452 u64 64) u128 128),(R u27 Z1367 27)⟩,⟨(R u4 Z1825 4),(R u121 (R u114 Z2981 114) 121),(R u4 Z1825 4),(R u4 Z1825 4)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2188 u110 110),Z3829,(R u65 Z424 65)⟩,⟨(R u53 Z1032 53),Z2498,(R (R Z5010 u15 15) u79 79),(R u53 Z1032 53)⟩,⟨Z1496,(R u53 Z2810 53),(R (R Z7732 u64 64) u128 128),Z1496⟩,⟨(R u117 Z1903 117),(R Z3074 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z2009,Z3256,(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u68 Z574 68),Z2272,(R (R (R (R Z4734 u14 14) u15 15) u78 78) u79 79),(R u68 Z574 68)⟩,⟨Z1165,(R Z2660 u113 113),Z6940,Z1165⟩,⟨(R u96 Z1634 96),Z2892,(R u96 Z1634 96),(R u96 Z1634 96)⟩⟩,⟨⟨(R (R Z303 u3 3) u15 15),Z2064,Z3472,(R (R Z303 u3 3) u15 15)⟩,⟨(R (R Z780 u14 14) u15 15),(R u46 (R u45 Z2350 45) 46),(R (R Z4819 u14 14) u78 78),(R (R Z780 u14 14) u15 15)⟩,⟨(R u121 Z1271 121),Z2717,(R (R Z7247 u64 64) u128 128),(R u121 Z1271 121)⟩,⟨(R u114 Z1750 114),(R u57 Z2947 57),(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩,⟨⟨(R u68 Z367 68),(R u121 Z2119 121),Z3738,(R u68 Z367 68)⟩,⟨(R u4 Z987 4),(R (R Z2451 u79 79) u109 109),(R (R Z4919 u15 15) u79 79),(R u4 Z987 4)⟩,⟨(R u27 Z1404 27),(R u117 Z2781 117),Z7480,(R u27 Z1404 27)⟩,⟨(R u68 Z1851 68),(R u57 Z3002 57),(R u68 Z1851 68),(R u68 Z1851 68)⟩⟩,⟨⟨(R u65 Z431 65),Z2204,Z3837,(R u65 Z431 65)⟩,⟨(R u117 Z1058 117),(R (R Z2504 u110 110) u128 128),(R (R Z5040 u15 15) u79 79),(R u117 Z1058 117)⟩,⟨Z1507,(R u53 Z2820 53),(R (R Z7817 u64 64) u128 128),Z1507⟩,⟨(R Z1919 u109 109),Z3098,(R Z1919 u109 109),(R Z1919 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11066 ok11066)
