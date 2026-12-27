import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23086 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10604290078) (lf 155653) (lf 155653)) (node (lf 88521290481808) (lf 917558) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416071) (lf 936826794127523854) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 8560262136579375169606) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 1089632) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 136354072559706) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465414) (lf 6936696430122569564182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2040023)) (node (node (lf 83418980840614172431630340) (lf 7527082316872943042590) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 797232803100295312) (lf 139646433362016) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769431) (lf 8560136011600552755226) (lf 66526963769431) (lf 66526963769431)) (lf 3277079)) (node (node (lf 6241345557) (lf 139649520484396) (lf 6241345557) (lf 6241345557)) (node (lf 104466155389082) (lf 6936804511016068513804) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825364418639) (lf 7674674288259443916838) (lf 69825364418639) (lf 69825364418639)) (lf 3178841))) (node (node (node (lf 1335435) (lf 1035922479140667399) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 693635712783958036) (lf 14564335817) (lf 14564335817)) (lf 16980484325)) (node (node (lf 918828891447050372) (lf 17046741118) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 16643981424) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434573) (lf 6936804516513626652694) (lf 62127843434573) (lf 62127843434573)) (lf 16711884985)) (node (node (lf 963857191877664902) (lf 117658348077086) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93091568025196665124454420) (lf 8117206980551277395980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357895706) (lf 6789149504627947126816) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457325)) (node (node (lf 10478164998020239884300) (lf 117659421818926) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 103916332548268) (lf 8560262104693537964044) (lf 103916332548268) (lf 103916332548268)) (node (lf 12986944728738600452128) (lf 8117414165925346115632) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391845))) (node (node (node (lf 188423) (lf 102263507337270) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 136353133035596) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 7969786154746709934100) (lf 14698504331) (lf 14698504331)) (lf 7449731119)) (node (node (lf 7600842271574581174406) (lf 9060614228) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637770711055) (lf 8043744299713359953998) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912656949392) (lf 936831192174034966) (lf 114912656949392) (lf 114912656949392)) (lf 2089087)) (node (node (lf 14563877015) (lf 963857188119035934) (lf 14563877015) (lf 14563877015)) (node (lf 11437260579666835947558) (lf 8117243009348296425484) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 6241869909) (lf 828750298675085344) (lf 6241869909) (lf 6241869909)) (lf 3359035)) (node (node (lf 52228882915343) (lf 112162266251316) (lf 52228882915343) (lf 52228882915343)) (node (lf 140200551866527) (lf 675618015739559950) (lf 140200551866527) (lf 140200551866527)) (node (lf 129757741613220) (lf 8117414170323392626744) (lf 129757741613220) (lf 129757741613220)) (lf 3408241))) (node (node (node (lf 1187973) (lf 13691297868) (lf 1187973) (lf 1187973)) (node (lf 3959791659) (lf 917588) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 8117504222524730900500) (lf 114912724033677) (lf 114912724033677)) (lf 811091)) (node (node (lf 14026940559) (lf 1117019160351539302) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715651750) (lf 138546787385428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 8117306067439661121562) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 102815008776331) (lf 918828887084285996) (lf 102815008776331) (lf 102815008776331)) (node (lf 136351858360472) (lf 7674566187574735667212) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332690034775) (lf 8117540257918819696672) (lf 53332690034775) (lf 53332690034775)) (lf 3440973)) (node (node (lf 105014031999119) (lf 963869282746941492) (lf 105014031999119) (lf 105014031999119)) (node (lf 918844288368394372) (lf 720654012013346830) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117020816129425576) (lf 8117540273311982485564) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 86870478979102) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 981897974504865846) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 1044913185855619086) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 8560262142076933308496) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 15436128358) (lf 11476787339) (lf 11476787339)) (node (lf 90671650296583557193433100) (lf 15435874400) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912858267791) (lf 8117288050842128351254) (lf 114912858267791) (lf 114912858267791)) (lf 2039929)) (node (node (lf 98966248267908) (lf 9371756724247253647390) (lf 98966248267908) (lf 98966248267908)) (node (lf 97318457376912) (lf 972874283179769904) (lf 97318457376912) (lf 97318457376912)) (node (lf 66526963769369) (lf 8117459189826991996954) (lf 66526963769369) (lf 66526963769369)) (lf 3522845)) (node (node (lf 2214764557) (lf 9371927868729675431980) (lf 2214764557) (lf 2214764557)) (node (lf 68723570860085) (lf 7674692288364302270476) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051161) (lf 7969840207837843128358) (lf 53332690051161) (lf 53332690051161)) (lf 3440987))) (node (node (node (lf 1597603) (lf 95666437537838) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 9150548933142830039098) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 6936696429023057936404) (lf 5302231115) (lf 5302231115)) (lf 16980484269)) (node (node (lf 81604190059559036492267526) (lf 1135019265209892940) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488486564) (lf 139654889193596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 828744801116946454) (lf 62128917192781) (lf 62128917192781)) (lf 1007707)) (node (node (lf 2214797335) (lf 126454441230366) (lf 2214797335) (lf 2214797335)) (node (lf 846777897163456660) (lf 6493920523659648335884) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14765744330) (lf 747685505382268960) (lf 14765744330) (lf 14765744330)) (lf 3244337)) (node (node (lf 34636831121435) (lf 126455514972206) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576148527) (lf 5903624714399380570126) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 7969849220534656024624) (lf 843875) (lf 843875)) (lf 3359079))) (node (node (node (lf 1237127) (lf 7516635143) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 117661569302606) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 7010591491709087449108) (lf 51132458639373) (lf 51132458639373)) (lf 17114718415)) (node (node (lf 2214731791) (lf 1117010364258517078) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155307) (lf 9371909873022863589454) (lf 105015240155307) (lf 105015240155307)) (node (lf 5704933395) (lf 8560280124589605617686) (lf 5704933395) (lf 5704933395)) (lf 14093884496544365527102)) (node (node (lf 12416458905) (lf 981871586628550686) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136309) (lf 6789095450437302304780) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767885) (lf 8117414157129253093408) (lf 53332555767885) (lf 53332555767885)) (lf 3506491)) (node (node (lf 52231030431767) (lf 119858847760436) (lf 52231030431767) (lf 52231030431767)) (node (lf 139650796044446) (lf 6936669404126758780942) (lf 139650796044446) (lf 139650796044446)) (node (lf 13208364209366475784230) (lf 7969930289725995352120) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3359091))) (node (node (node (lf 1253521) (lf 688133) (lf 1253521) (lf 1253521)) (node (lf 3959775267) (lf 119861129461846) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 990873288190951444) (lf 121509793800333) (lf 121509793800333)) (lf 8389599349)) (node (node (lf 11879587985) (lf 139646433361927) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 1144052852273938516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641470487) (lf 8117360110635189665818) (lf 52232641470487) (lf 52232641470487)) (lf 3260681)) (node (node (lf 120409073868939) (lf 837764096207568940) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665770) (lf 6493992581253686394892) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001999) (lf 6936768495413189017636) (lf 53332690001999) (lf 53332690001999)) (lf 3457359)) (node (node (lf 855771900802154638) (lf 12482723894) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 56630151012419) (lf 747675609777618958) (lf 56630151012419) (lf 56630151012419)) (node (lf 909421) (lf 7969930293024530235454) (lf 909421) (lf 909421)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870479208478) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 113262180548666) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 675621314274443284) (lf 7047159881) (lf 7047159881)) (lf 7584194637)) (node (node (lf 7453250302387237781643) (lf 917511) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 17046683744) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071971074416656582) (lf 6936723451720333836310) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1693419988130136120)) (node (node (lf 47832447049751) (lf 102265185058846) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 101161714303032) (lf 3959873587) (lf 3959873587)) (node (lf 119311374549144) (lf 972862188216320026) (lf 119311374549144) (lf 119311374549144)) (lf 3195173)) (node (node (lf 6241394701) (lf 98967723868206) (lf 6241394701) (lf 6241394701)) (node (lf 4094074925) (lf 8117423153333391573004) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018337) (lf 855775194974240806) (lf 53332690018337) (lf 53332690018337)) (lf 3318163))) (node (node (node (lf 303109) (lf 11677319175) (lf 303109) (lf 303109)) (node (lf 1035923583082487942) (lf 1135009369001164858) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893214411) (lf 7969714097152671875092) (lf 13893214411) (lf 13893214411)) (lf 8523751535)) (node (node (lf 113810124972175) (lf 113257214492679) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488437388) (lf 1117004865827668044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 8117414151631694954518) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 14020088513050675347516)) (node (node (lf 3825410069) (lf 139648580960286) (lf 3825410069) (lf 3825410069)) (node (lf 103366241058964) (lf 7305577262904345001996) (lf 103366241058964) (lf 103366241058964)) (node (lf 14698496154) (lf 7969786161343779700768) (lf 14698496154) (lf 14698496154)) (lf 3424565)) (node (node (lf 52229017165847) (lf 95665028595758) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823216705583) (lf 5903633721598635327502) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280612) (lf 8117540266714912718896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506535))) (node (node (node (lf 139271) (lf 12482723847) (lf 139271) (lf 139271)) (node (lf 11879653541) (lf 13825343566) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 7969840197942238478356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129454063665)) (node (node (lf 3288473613) (lf 136348368306272) (lf 3288473613) (lf 3288473613)) (node (lf 131404458762415) (lf 9371927887421373104206) (lf 131404458762415) (lf 131404458762415)) (node (lf 46734814781461) (lf 6789122479731647971354) (lf 46734814781461) (lf 46734814781461)) (lf 17114718399)) (node (node (lf 3959676955) (lf 1026907583976079390) (lf 3959676955) (lf 3959676955)) (node (lf 94300641405253634983526424) (lf 8117261023746805940236) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389402717) (lf 8117423164328507850784) (lf 8389402717) (lf 8389402717)) (lf 3195205)) (node (node (lf 88521357615247) (lf 12080513076) (lf 88521357615247) (lf 88521357615247)) (node (lf 13624713411) (lf 6125039686479826386958) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 972878680890736696) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 1646745) (lf 14362001413) (lf 1646745) (lf 1646745)) (node (lf 11611234443) (lf 14362214486) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 6789095455934860443670) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566565)) (node (node (lf 1204243) (lf 94568603549726) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 9371927891819419615318) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564384919) (lf 8117396139432208695322) (lf 14564384919) (lf 14564384919)) (lf 3162383)) (node (node (lf 981886983952621706) (lf 117659287601196) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 94905178124557991190806554) (lf 7010510422517748121612) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332689936415) (lf 7674728330355460833316) (lf 53332689936415) (lf 53332689936415)) (lf 3391829)) (node (node (lf 6509830175) (lf 1116994970222805046) (lf 6509830175) (lf 6509830175)) (node (lf 127008023109831) (lf 828740403070435342) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 990896377935134782) (lf 909411) (lf 909411)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 11543814188) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 12483035194) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012103) (lf 6936669407425293664276) (lf 15638012103) (lf 15638012103)) (lf 7315693613)) (node (node (lf 112711552835723) (lf 16912449541) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460059277) (lf 139653278580836) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416623758) (lf 747680007824130070) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2039993)) (node (node (lf 84023517546408279848181766) (lf 9150422816960100646942) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339638464533) (lf 990910671921840216) (lf 31339638464533) (lf 31339638464533)) (node (lf 136354006106264) (lf 6789140497428692369440) (lf 136354006106264) (lf 136354006106264)) (lf 3227943)) (node (node (lf 6241624085) (lf 837765194645454894) (lf 6241624085) (lf 6241624085)) (node (lf 103916399665325) (lf 8117504218126684389388) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555735073) (lf 972868785286086694) (lf 53332555735073) (lf 53332555735073)) (lf 3473761))) (node (node (node (lf 1351813) (lf 1116988374025961518) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 119860458373196) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 8117315071340380995604) (lf 13893198019) (lf 13893198019)) (lf 7449927759)) (node (node (lf 113811198828687) (lf 8926265428) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 8486529206778466173004) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912791199944) (lf 855766398881218582) (lf 114912791199944) (lf 114912791199944)) (lf 16980484317)) (node (node (lf 5973155865) (lf 927828391100006430) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 6124994649384040972300) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057755) (lf 7010591498306157215776) (lf 68725987057755) (lf 68725987057755)) (lf 3211577)) (node (node (lf 17044242358287) (lf 102266661453876) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216672799) (lf 7010438366023221690382) (lf 69823216672799) (lf 69823216672799)) (node (lf 129757943210180) (lf 8560280138883256778800) (lf 129757943210180) (lf 129757943210180)) (lf 3457387))) (node (node (node (lf 1187975) (lf 102262098051079) (lf 1187975) (lf 1187975)) (node (lf 15637815465) (lf 14630469716) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 855765299369590804) (lf 114912724082829) (lf 114912724082829)) (lf 13577312605488510795824)) (node (node (lf 5436219409) (lf 125351842578439) (lf 5436219409) (lf 5436219409)) (node (lf 131404458746023) (lf 1035945568885194836) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762089264516544363790356) (lf 7674566195271317061658) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2064632)) (node (node (lf 6107389979) (lf 98967589650476) (lf 6107389979) (lf 6107389979)) (node (lf 136901614280857) (lf 6789122472035066576908) (lf 136901614280857) (lf 136901614280857)) (node (lf 8389369933) (lf 891800693458386976) (lf 8389369933) (lf 8389369933)) (lf 3260743)) (node (node (lf 105014166282383) (lf 963869282075836468) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042086981) (lf 7010483402019495477262) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 855787289602146364) (lf 66528037642341) (lf 66528037642341)) (lf 3449251))) (node (node (node (lf 1006739467) (lf 14630469637) (lf 1006739467) (lf 1006739467)) (node (lf 12550758563) (lf 14630518874) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 693636812295585814) (lf 52232238784583) (lf 52232238784583)) (lf 7852564533)) (node (node (lf 10403094675) (lf 783713204097630238) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 9372062999808240975958) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 7674692296060883664922) (lf 53332287348821) (lf 53332287348821)) (lf 3195157)) (node (node (lf 4093911067) (lf 126455380754476) (lf 4093911067) (lf 4093911067)) (node (lf 104466222637226) (lf 7010555458514021908492) (lf 104466222637226) (lf 104466222637226)) (node (lf 52232909938719) (lf 7969786164642314584102) (lf 52232909938719) (lf 52232909938719)) (lf 3539285)) (node (node (lf 88521290481808) (lf 14362001462) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486466157489772093574) (lf 8117459183229922230286) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 8560262135479863541828) (lf 811051) (lf 811051)) (lf 3506559))))) (node (node (node (node (node (lf 548869) (lf 10603446279) (lf 548869) (lf 548869)) (node (lf 10805772432) (lf 16643981366) (lf 10805772432) (lf 10805772432)) (node (lf 5973286983) (lf 8117540248023215046670) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 990900775981645894) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 15301910628) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 138553095848026) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 7010483406417541988374) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2089191)) (node (node (lf 810731505810817156) (lf 7896017198347805163550) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318457409704) (lf 1144052852273938528) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332287348761) (lf 8117423161029972967450) (lf 53332287348761) (lf 53332287348761)) (lf 3293463)) (node (node (lf 4093861901) (lf 8043744281021662281772) (lf 4093861901) (lf 4093861901)) (node (lf 1548349) (lf 7969822179145682452492) (lf 1548349) (lf 1548349)) (node (lf 52232641437727) (lf 8117396146029278461990) (lf 52232641437727) (lf 52232641437727)) (lf 3342681))) (node (node (node (lf 1597579) (lf 94565516541959) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 138550948364346) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638077641) (lf 6051252713483388846100) (lf 15638077641) (lf 15638077641)) (lf 15906676941)) (node (node (lf 918828891648401540) (lf 17046683655) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812884133) (lf 16912449648) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434569) (lf 7674674279463350894614) (lf 62127843434569) (lf 62127843434569)) (lf 136904835801273)) (node (node (lf 963857191810515078) (lf 119857371365406) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916265447589) (lf 639588119208902668) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584816600607743361050) (lf 7010510433512864399392) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522861)) (node (node (lf 1302559) (lf 119858445107246) (lf 1302559) (lf 1302559)) (node (lf 138551150198964) (lf 990868890144440332) (lf 138551150198964) (lf 138551150198964)) (node (lf 12986944728738332016672) (lf 846773493277622320) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424613))) (node (node (node (lf 319495) (lf 1089590) (lf 319495) (lf 319495)) (node (lf 3825606697) (lf 138552156323916) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 8117360107336654782484) (lf 1679437) (lf 1679437)) (lf 17114718439)) (node (node (lf 7600842271574514024582) (lf 138547525812308) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943850287122169894) (lf 963883576398102606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 972859989193064470) (lf 5839167571) (lf 5839167571)) (lf 1720444884832075870)) (node (node (lf 10805780629) (lf 963857189192777758) (lf 10805780629) (lf 10805780629)) (node (lf 11437260579116744491030) (lf 675616916227932172) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 68725718605901) (lf 7010609512704666730528) (lf 68725718605901) (lf 68725718605901)) (lf 3391803)) (node (node (lf 52231030431771) (lf 113261777895476) (lf 52231030431771) (lf 52231030431771)) (node (lf 140200551768223) (lf 8559964868217642598414) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892455) (lf 7674701319752812838968) (lf 1892455) (lf 1892455)) (lf 3441009))) (node (node (node (lf 1253509) (lf 13690830855) (lf 1253509) (lf 1253509)) (node (lf 3154468899) (lf 16643981396) (lf 3154468899) (lf 3154468899)) (node (lf 130306960662733) (lf 936830092662407188) (lf 130306960662733) (lf 130306960662733)) (lf 811059)) (node (node (lf 10805715085) (lf 1135033558861054054) (lf 10805715085) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 139646433230932) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721031) (lf 7010510430214329516058) (lf 52232775721031) (lf 52232775721031)) (lf 3383707)) (node (node (lf 120407194820747) (lf 1035922479140749356) (lf 120407194820747) (lf 120407194820747)) (node (lf 1116994424494424216) (lf 7969714092754625363980) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690034767) (lf 972865486751203360) (lf 53332690034767) (lf 53332690034767)) (lf 3457357)) (node (node (lf 720663361889681550) (lf 9150548929844295155764) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8412634141899923931268) (lf 8560009904213916385294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 972880879913992252) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 963857190736281630) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 1117005965339246646) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 5903633724897170210836) (lf 7047028805) (lf 7047028805)) (node (lf 130857723052202) (lf 990906273539784784) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 13624270987) (lf 15435874311) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 917600) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405666967695) (lf 720658410059857942) (lf 131405666967695) (lf 131405666967695)) (lf 66527500640313)) (node (node (lf 1237015) (lf 10603642910) (lf 1237015) (lf 1237015)) (node (lf 97318323159184) (lf 855785090914435128) (lf 97318323159184) (lf 97318323159184)) (node (lf 103971162662587912732344344) (lf 8117504225823265783834) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3490079)) (node (node (lf 4093911061) (lf 1135001672419639340) (lf 4093911061) (lf 4093911061)) (node (lf 4094124077) (lf 7969840193544191967244) (lf 4094124077) (lf 4094124077)) (node (lf 53332690051153) (lf 7674701309857208188966) (lf 53332690051153) (lf 53332690051153)) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 837765197128482862) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 981886979791339578) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107537483) (lf 7010483405318030360596) (lf 6107537483) (lf 6107537483)) (lf 15906480301)) (node (node (lf 81605370651179753903570950) (lf 113255335444487) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707655931444491223180) (lf 9371873843126332932172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 7010609507207108591638) (lf 62128917192777) (lf 62128917192777)) (lf 1007675)) (node (node (lf 3825410071) (lf 10604118046) (lf 3825410071) (lf 3825410071)) (node (lf 103366442524836) (lf 6789068428839538032652) (lf 103366442524836) (lf 103366442524836)) (node (lf 14765744282) (lf 6789194540624220913696) (lf 14765744282) (lf 14765744282)) (lf 3309873)) (node (node (lf 52229017165851) (lf 11677859886) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638576148511) (lf 8117234003248553295886) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 855780692532379696) (lf 1876069) (lf 1876069)) (lf 3408231))) (node (node (node (lf 1368199) (lf 136348368306230) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 119860592590926) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 8117396136133673811988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114718383)) (node (node (lf 3288473615) (lf 1135024762902249558) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510351) (lf 981897974907617358) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 1044917583902130198) (lf 6107619411) (lf 6107619411)) (lf 14093884496544365527102)) (node (node (lf 14563942553) (lf 9150566932148176764958) (lf 14563942553) (lf 14563942553)) (node (lf 66524279136297) (lf 6936669403027247153164) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 846764697184600096) (lf 68725987057749) (lf 68725987057749)) (lf 3522875)) (node (node (lf 52231030431759) (lf 12080382004) (lf 52231030431759) (lf 52231030431759)) (node (lf 139650795946142) (lf 7010456380421731205134) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108608413863) (lf 8117504242315940200504) (lf 128108608413863) (lf 128108608413863)) (lf 3391859))) (node (node (node (lf 1384593) (lf 1089620) (lf 1384593) (lf 1384593)) (node (lf 3959775243) (lf 14362083414) (lf 3959775243) (lf 3959775243)) (node (lf 130306960629901) (lf 5903651740395191353366) (lf 130306960629901) (lf 130306960629901)) (lf 8121131109)) (node (node (lf 14027071633) (lf 139647037456496) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 981902372954128470) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 792718203121172506) (lf 52232641372183) (lf 52232641372183)) (lf 3293449)) (node (node (lf 837756402512576650) (lf 112161729380396) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550665754) (lf 7674584201973245181964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 7010555471708161441828) (lf 69825498701911) (lf 69825498701911)) (lf 3244369)) (node (node (lf 855771350710796430) (lf 918836583665713206) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 56630687948871) (lf 7674638246268285353998) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 936853182406590526) (lf 893027) (lf 893027)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 1134993976576671774) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 12482936890) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 5903651739295679725588) (lf 13490512069) (lf 13490512069)) (lf 7584194605)) (node (node (lf 1155085) (lf 1106032) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 126459138850916) (lf 97318390292621) (lf 97318390292621)) (node (lf 936862535504150670) (lf 7674593214670058078230) (lf 936862535504150670) (lf 936862535504150670)) (lf 13872496542763149099064)) (node (node (lf 84022336846697872777953286) (lf 7600896314765679738910) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 972880880249536572) (lf 1482805) (lf 1482805)) (node (lf 136354006220952) (lf 990876586725834778) (lf 136354006220952) (lf 136354006220952)) (lf 3227941)) (node (node (lf 6241624097) (lf 11677384750) (lf 6241624097) (lf 6241624097)) (node (lf 68723570810925) (lf 855760901323079692) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332689952801) (lf 8560145025396877279270) (lf 53332689952801) (lf 53332689952801)) (lf 3375457))) (node (node (node (lf 565253) (lf 95666437783598) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 113263388508236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 8117288049742616723476) (lf 13758980291) (lf 13758980291)) (lf 7584211023)) (node (node (lf 113811198713999) (lf 1144027564110495822) (lf 113811198713999) (lf 113811198713999)) (node (lf 1433647) (lf 9150548943038434689100) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 7674701301061115166742) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 14020088513050675216444)) (node (node (lf 5972893717) (lf 918821192918990878) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930803) (lf 7674512144379207122956) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810525) (lf 8117360113933724549152) (lf 1810525) (lf 1810525)) (lf 3473717)) (node (node (lf 34636831121423) (lf 1135002771931267118) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216705567) (lf 6124994650483552600078) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 972874282844225584) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309929))) (node (node (node (lf 204807) (lf 102263641767994) (lf 204807) (lf 204807)) (node (lf 12416524453) (lf 136353267253326) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 8117414150532183326740) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13577312605488510992464)) (node (node (lf 5435957261) (lf 138546787385349) (lf 5435957261) (lf 5435957261)) (node (lf 131403519221903) (lf 1144027563506270286) (lf 131403519221903) (lf 131403519221903)) (node (lf 51133264076821) (lf 6936696432321592819738) (lf 51133264076821) (lf 51133264076821)) (lf 17114833145)) (node (node (lf 6107160603) (lf 1035914783230836766) (lf 6107160603) (lf 6107160603)) (node (lf 11511308765289750265880) (lf 693631314737446924) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556749) (lf 855771896439357472) (lf 68725718556749) (lf 68725718556749)) (lf 3342661)) (node (node (lf 105014166282395) (lf 136351522422836) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624729795) (lf 6493974567954688507918) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 990893079400251448) (lf 62129454243941) (lf 62129454243941)) (lf 3375481))) (node (node (node (lf 1646761) (lf 14362386518) (lf 1646761) (lf 1646761)) (node (lf 11745452195) (lf 136353804124246) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 6936669408524805292054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566549)) (node (node (lf 1543675923) (lf 774706004842872862) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 117655261151318) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430036119) (lf 828747000140202010) (lf 14430036119) (lf 14430036119)) (lf 3211535)) (node (node (lf 981886983751221386) (lf 119858310889516) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 7969741114352389636108) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 990882084283973668) (lf 69825498701855) (lf 69825498701855)) (lf 3424597)) (node (node (lf 6509830169) (lf 13690830902) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 7969840194643703595022) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 8560280146579838173246) (lf 909387) (lf 909387)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 918828887084204039) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 125356808634426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 7010456383720266088468) (lf 14027399365) (lf 14027399365)) (lf 8389501005)) (node (node (lf 112711552868493) (lf 16912523388) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511141) (lf 15435956326) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071970524325265550) (lf 7010555464011580047382) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16711884985)) (node (node (lf 711652314142883974) (lf 112160789856286) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661720085) (lf 5460875833932270125068) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 6936714450018637217824) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 6241624077) (lf 112161863598126) (lf 6241624077) (lf 6241624077)) (node (lf 139100906021045) (lf 936825694615896076) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 990883183795601446) (lf 53332287299617) (lf 53332287299617)) (lf 3490145))) (node (node (node (lf 1613957) (lf 1144009971924451374) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 13690994764) (lf 7046766631) (lf 7046766631)) (node (lf 14698537163) (lf 6936768486617095995412) (lf 14698537163) (lf 14698537163)) (lf 7449927727)) (node (node (lf 6420178585566483398790) (lf 125353251864660) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 9150611993433217990732) (lf 26941189316623) (lf 26941189316623)) (node (lf 941365585509941392) (lf 882787996645490710) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980484285)) (node (node (lf 10268893333) (lf 927828392173748254) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680295) (lf 6936651388628737638412) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321755) (lf 7674674284960909033504) (lf 6510321755) (lf 6510321755)) (lf 3227961)) (node (node (lf 34636696870935) (lf 7896044232040197341236) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216607263) (lf 7674521152677973508110) (lf 69823216607263) (lf 69823216607263)) (node (lf 129757943210148) (lf 7010609525898806263864) (lf 129757943210148) (lf 129757943210148)) (lf 3539307))) (node (node (node (lf 1253511) (lf 102263641997370) (lf 1253511) (lf 1253511)) (node (lf 15637881001) (lf 786516) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 7674728321559367811092) (lf 121509793849485) (lf 121509793849485)) (lf 958563)) (node (node (lf 9731956877) (lf 1117018060839911524) (lf 9731956877) (lf 9731956877)) (node (lf 131403384938639) (lf 1117012562409111636) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 7969714100451206758426) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162371)) (node (node (lf 50031738740763) (lf 810742498443296812) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716906541208) (lf 6936696424625011425292) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103053766861) (lf 7969930276531855818784) (lf 139103053766861) (lf 139103053766861)) (lf 3342663)) (node (node (lf 87421577519247) (lf 98962489638964) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926090784102505085681668) (lf 7674566188674247294990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751488355205487591464) (lf 7969930291925018607676) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473785))) (node (node (node (lf 1812045835) (lf 14630821978) (lf 1812045835) (lf 1812045835)) (node (lf 12550758539) (lf 125358956118106) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 6125039690877872898070) (lf 44535523106831) (lf 44535523106831)) (lf 7852433461)) (node (node (lf 10403111059) (lf 810734797969588254) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795094032) (lf 1135026961187078234) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882133) (lf 7969840201240773361690) (lf 66526426882133) (lf 66526426882133)) (lf 3162391)) (node (node (lf 6241394715) (lf 11543642156) (lf 6241394715) (lf 6241394715)) (node (lf 104466222637210) (lf 7969786150348663422988) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825364451407) (lf 792724800190939174) (lf 69825364451407) (lf 69825364451407)) (lf 3408215)) (node (node (lf 88521290481808) (lf 14630469686) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486466157489704943750) (lf 891790797853736974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 8117504250012521594950) (lf 614443) (lf 614443)) (lf 3539327))))) (node (node (node (node (node (lf 286727) (lf 10604306462) (lf 286727) (lf 286727)) (node (lf 2617548835) (lf 17046683702) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 972855591146553358) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 8117540284307098763344) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 15301640199) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 139652607492186) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644899552838074382) (lf 7674566193072293806102) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2089175)) (node (node (lf 83572884127876) (lf 8043591150937750011934) (lf 83572884127876) (lf 83572884127876)) (node (lf 797232803100295312) (lf 936826794463068174) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769429) (lf 855768597904474138) (lf 66526963769429) (lf 66526963769429)) (lf 3326231)) (node (node (lf 6241345549) (lf 9371909854331165917228) (lf 6241345549) (lf 6241345549)) (node (lf 33539064504365) (lf 8117396131735627300876) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 8560118003799113007142) (lf 69825364418591) (lf 69825364418591)) (lf 3359067))) (node (node (node (lf 1335443) (lf 1116987273641295879) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 6493974571253223391252) (lf 15638143177) (lf 15638143177)) (lf 15906676909)) (node (node (lf 1171471) (lf 112159112200268) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 17046683760) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 7969822184643240591382) (lf 62128917192783) (lf 62128917192783)) (lf 1024123)) (node (node (lf 1253401) (lf 10603986974) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 5682263784414951669772) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825607806998102042) (lf 7969741125347505913888) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3457327)) (node (node (lf 18144022454295) (lf 11677728814) (lf 18144022454295) (lf 18144022454295)) (node (lf 138551150198956) (lf 8560280119092047478796) (lf 138551150198956) (lf 138551150198956)) (node (lf 12986944727638820388896) (lf 7231979457584931782704) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3457381))) (node (node (node (lf 581639) (lf 113258757996598) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 139651667968076) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 792714904586289172) (lf 42336231399437) (lf 42336231399437)) (lf 16040911055)) (node (node (lf 1187857) (lf 139647037456468) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 963883577471844430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107603027) (lf 8560262110191096102934) (lf 6107603027) (lf 6107603027)) (lf 1720444884832075838)) (node (node (lf 12416393365) (lf 9150548917749667250206) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 5903651734897633214476) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 7674692299359418548256) (lf 6241869901) (lf 6241869901)) (lf 3440955)) (node (node (lf 34636696838159) (lf 12080283700) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015844126878) (lf 5903651735997144842254) (lf 105015844126878) (lf 105015844126878)) (node (lf 13208364209916567371846) (lf 7969849224932702535736) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3457393))) (node (node (node (lf 1384581) (lf 13825515598) (lf 1384581) (lf 1384581)) (node (lf 3959808043) (lf 16912449620) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 8117540251321749930004) (lf 121510062301325) (lf 121510062301325)) (lf 679987)) (node (node (lf 11879456909) (lf 138547391594608) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 1144039658134208596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775720983) (lf 8117315074638915878938) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 120409073901723) (lf 102266124582956) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 8117288045344570212364) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 990879885260718112) (lf 69825498701915) (lf 69825498701915)) (lf 3490125)) (node (node (lf 855771900802187414) (lf 981883681256456244) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1630279) (lf 7674593210272011567118) (lf 1630279) (lf 1630279)) (node (lf 1117020816129196200) (lf 8560262131081817030716) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 1035914784774340638) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 139646433230902) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 6789077440436839301140) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 990910671586295896) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 917509) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 16643981408) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 8560009908611962896406) (lf 113813078204559) (lf 113813078204559)) (lf 1693419988130267224)) (node (node (lf 47832447000599) (lf 1026907583170396190) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 972878681226281016) (lf 3691421747) (lf 3691421747)) (node (lf 103972048137830297584074776) (lf 936833391197290522) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3178785)) (node (node (lf 6241394709) (lf 1135001672419770412) (lf 6241394709) (lf 6241394709)) (node (lf 68723570860077) (lf 8117414146134136815628) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051105) (lf 7969849215037097885734) (lf 53332690051105) (lf 53332690051105)) (lf 3490139))) (node (node (node (lf 106501) (lf 11677319173) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 9150566947541339553850) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 7305631310497920057364) (lf 6107553867) (lf 6107553867)) (lf 1957999)) (node (node (lf 81605370723245044590043142) (lf 963883579015348302) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8707709976289488486540) (lf 963882476215369804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192721) (lf 7674692293861860409366) (lf 62128917192721) (lf 62128917192721)) (lf 2072701)) (node (node (lf 5972893719) (lf 136350046027806) (lf 5972893719) (lf 5972893719)) (node (lf 103366442524820) (lf 6936642381429482881036) (lf 103366442524820) (lf 103366442524820)) (node (lf 120960977551514) (lf 6936768493214165762080) (lf 120960977551514) (lf 120960977551514)) (lf 3375413)) (node (node (lf 18144022421519) (lf 136351119769646) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216705591) (lf 666610816484802574) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 7969930285327948841008) (lf 57731139018789) (lf 57731139018789)) (lf 3424615))) (node (node (node (lf 1630343) (lf 12482723845) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 13825212494) (lf 12416524455) (lf 12416524455)) (node (lf 100344237589254090412032012) (lf 7010609506107596963860) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040714415)) (node (node (lf 5435957263) (lf 1144031962157006934) (lf 5435957263) (lf 5435957263)) (node (lf 97318524477583) (lf 981897975981359182) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586627) (lf 6051252716781923729434) (lf 6107586627) (lf 6107586627)) (lf 2089199)) (node (node (lf 14564139161) (lf 9371927861033094037534) (lf 14564139161) (lf 14564139161)) (node (lf 66524279136281) (lf 7674539165976971395084) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321749) (lf 7674701306558673305632) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 86441664369572614550798358) (lf 125356405981236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4765294659) (lf 8117261024846317568014) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 936849883871707192) (lf 131407143297191) (lf 131407143297191)) (lf 3424627))) (node (node (node (lf 1646737) (lf 688135) (lf 1646737) (lf 1646737)) (node (lf 11745468587) (lf 125358687682646) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 6125012669280108625942) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121131093)) (node (node (lf 14027202705) (lf 1144050653720461432) (lf 14027202705) (lf 14027202705)) (node (lf 26941189365801) (lf 981902374027870294) (lf 26941189365801) (lf 26941189365801)) (node (lf 12617996333166656897094) (lf 6936804518712649908250) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3326217)) (node (node (lf 981871590588432522) (lf 113261241024556) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 94905178124558541550600218) (lf 8117306059743079727116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690001951) (lf 7231916400593078714404) (lf 53332690001951) (lf 53332690001951)) (lf 3342673)) (node (node (lf 1318945) (lf 981886979388424246) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 7969786151448175050766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 8117540274411494113342) (lf 893003) (lf 893003)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 1144001175697211422) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 117660227125306) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 6493947549655459119124) (lf 14027399367) (lf 14027399367)) (lf 8389501029)) (node (node (lf 5167751181) (lf 16643981317) (lf 5167751181) (lf 5167751181)) (node (lf 103915460059301) (lf 15301738596) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781587041621250719886) (lf 7969741119849947774998) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2040041)) (node (node (lf 84023517438318590189256710) (lf 8043618172535514284062) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538930286629) (lf 972880881860149308) (lf 33538930286629) (lf 33538930286629)) (node (lf 1117012018962432152) (lf 8560280126788628873242) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3309861)) (node (node (lf 4093812749) (lf 95663954509870) (lf 4093812749) (lf 4093812749)) (node (lf 8389107765) (lf 8117450174931155845132) (lf 8389107765) (lf 8389107765)) (node (lf 53332555800657) (lf 7969930279830390702118) (lf 53332555800657) (lf 53332555800657)) (lf 3408225))) (node (node (node (lf 1155205) (lf 963865986829303854) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 13690896460) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 720657310548230164) (lf 14698520779) (lf 14698520779)) (lf 7584210991)) (node (node (lf 113810124955787) (lf 117653516222471) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189349415) (lf 1135019264605683788) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858317001) (lf 7969849206241004863510) (lf 114912858317001) (lf 114912858317001)) (lf 14020088513050138345532)) (node (node (lf 3825475609) (lf 7896134291938117009438) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930791) (lf 8117234002149041668108) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332555817045) (lf 792721501656055840) (lf 53332555817045) (lf 53332555817045)) (lf 3424567)) (node (node (lf 52229017165839) (lf 1144009971320225838) (lf 52229017165839) (lf 52229017165839)) (node (lf 34638307647519) (lf 6493929531958414721038) (lf 34638307647519) (lf 34638307647519)) (node (lf 130307766132933) (lf 8560262124484747264048) (lf 130307766132933) (lf 130307766132933)) (lf 3359083))) (node (node (node (lf 598023) (lf 963872583899070522) (lf 598023) (lf 598023)) (node (lf 15637749925) (lf 139651802185806) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114897932) (lf 846758100114833428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13577312605488510992432)) (node (node (lf 3288604689) (lf 138546787385351) (lf 3288604689) (lf 3288604689)) (node (lf 96218744414351) (lf 1144027563506401358) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 7010483408616565243930) (lf 48933972254741) (lf 48933972254741)) (lf 2081020)) (node (node (lf 3959644179) (lf 1134993975838375966) (lf 3959644179) (lf 3959644179)) (node (lf 11511308765289616048152) (lf 8559982881516640485388) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6241820749) (lf 8117450185926272122912) (lf 6241820749) (lf 6241820749)) (lf 3162439)) (node (node (lf 88521357582479) (lf 138550545711156) (lf 88521357582479) (lf 88521357582479)) (node (lf 111063963566275) (lf 6789122473134578204686) (lf 111063963566275) (lf 111063963566275)) (node (lf 66527500755045) (lf 8560280143281303289912) (lf 66527500755045) (lf 66527500755045)) (lf 3408249))) (node (node (node (lf 7379454317793767374980) (lf 14362001415) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 138552827412566) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 7010456384819777716246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389566517)) (node (node (lf 1812127763) (lf 6641611579735509680158) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 1135024762163822678) (lf 62125695672337) (lf 62125695672337)) (node (lf 118761685827734) (lf 7010609509406131847194) (lf 118761685827734) (lf 118761685827734)) (lf 3244303)) (node (node (lf 2214813717) (lf 11543511084) (lf 2214813717) (lf 2214813717)) (node (lf 103916399583387) (lf 8117315066942334484492) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909938767) (lf 6789194543922755797030) (lf 52232909938767) (lf 52232909938767)) (lf 3473749)) (node (node (lf 6509830161) (lf 13825065014) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 7674701296663068655630) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 7969930296323065118788) (lf 909355) (lf 909355)) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 94563637493767) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 126456320278586) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270277) (lf 7674539170375017906196) (lf 14564270277) (lf 14564270277)) (lf 8389500973)) (node (node (lf 774698310208405636) (lf 16912449543) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 136354877866086) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7969786155846221561878) (lf 1712209) (lf 1712209)) (lf 16712016089)) (node (node (lf 7895918115861830975622) (lf 113260301500446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337380) (lf 5903597691702104670220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608357357961290) (lf 8117306070738196004896) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309863)) (node (node (lf 10478164982626674442252) (lf 113261375242286) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 139100906021037) (lf 8117540246923703418892) (lf 139100906021037) (lf 139100906021037)) (node (lf 12986944728738600517712) (lf 8560118009296671146032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795))) (node (node (node (lf 1105927) (lf 12080685108) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 125358016593996) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 7010555462912068419604) (lf 13893197963) (lf 13893197963)) (lf 8523735119)) (node (node (lf 7600770206283894702214) (lf 126450682986503) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 9150621000632472748108) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912791199888) (lf 891795195900248086) (lf 114912791199888) (lf 114912791199888)) (lf 16980353213)) (node (node (lf 10805780631) (lf 9371873817837565493278) (lf 10805780631) (lf 10805780631)) (node (lf 34638307680279) (lf 7010438364923710062604) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133398294605) (lf 7969822190140798730272) (lf 51133398294605) (lf 51133398294605)) (lf 3277113)) (node (node (lf 52228882915351) (lf 8043618184630142189620) (lf 52228882915351) (lf 52228882915351)) (node (lf 105015911243935) (lf 7969669057857863204878) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062977070777794724) (lf 7674692312553558081592) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3285391))) (node (node (node (lf 1384583) (lf 1116994971095728186) (lf 1384583) (lf 1384583)) (node (lf 1400875) (lf 15301640276) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 8117450179329202356244) (lf 121510062301381) (lf 121510062301381)) (lf 958547)) (node (node (lf 10805715087) (lf 1135032459349426276) (lf 10805715087) (lf 10805715087)) (node (lf 131404458745999) (lf 1135026961187029076) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726246480931749908) (lf 8117288053041151606810) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3195139)) (node (node (lf 102815008776339) (lf 837764092583657516) (lf 102815008776339) (lf 102815008776339)) (node (lf 136351858458792) (lf 7010483400919983849484) (lf 136351858458792) (lf 136351858458792)) (node (lf 14832845004) (lf 8117504229121800667168) (lf 14832845004) (lf 14832845004)) (lf 3375437)) (node (node (lf 105014032031895) (lf 1116991671688134708) (lf 105014032031895) (lf 105014032031895)) (node (lf 125907840311491) (lf 7969714093854136991758) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 8117504244514963456060) (lf 136904835916005) (lf 136904835916005)) (lf 3506553))) (node (node (node (lf 1812062219) (lf 14630469639) (lf 1812062219) (lf 1812062219)) (node (lf 6862972516324592599178) (lf 126458467762266) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232238784527) (lf 6493974572352735019030) (lf 52232238784527) (lf 52232238784527)) (lf 2089209)) (node (node (lf 1220629) (lf 6862999530218191224862) (lf 1220629) (lf 1220629)) (node (lf 11216124826914660876304) (lf 1144034160576036954) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106603545) (lf 8117414153830718210074) (lf 48934106603545) (lf 48934106603545)) (lf 3211543)) (node (node (lf 1812111373) (lf 136350985551916) (lf 1812111373) (lf 1812111373)) (node (lf 855787295844155546) (lf 8117360102938608271372) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909873183) (lf 8560081975002093977638) (lf 52232909873183) (lf 52232909873183)) (lf 3424599)) (node (node (lf 10805821592) (lf 786486) (lf 10805821592) (lf 10805821592)) (node (lf 1646665) (lf 7969930266636251168782) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 936857580453101638) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 8926396423))))) (node (node (node (node (node (lf 155659) (lf 927828393717252126) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 963883575726948406) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 990869989656068110) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 972891875030270032) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 15435874309) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 15301640288) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300559) (lf 7969714098252183502870) (lf 114912858300559) (lf 114912858300559)) (lf 1892567)) (node (node (lf 98966046916740) (lf 810734801861902366) (lf 98966046916740) (lf 98966046916740)) (node (lf 97318457409680) (lf 936839988602601510) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 8117450182627737239578) (lf 66526963769417) (lf 66526963769417)) (lf 3490077)) (node (node (lf 6241624091) (lf 981879283209945132) (lf 6241624091) (lf 6241624091)) (node (lf 4094124085) (lf 7010609501709550452748) (lf 4094124085) (lf 4094124085)) (node (lf 69825364353055) (lf 7010609516003201613862) (lf 69825364353055) (lf 69825364353055)) (lf 3391835))) (node (node (node (lf 1597587) (lf 1144008871808172039) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 8043708259921224646714) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 6789122476433113088020) (lf 1663051) (lf 1663051)) (lf 16980484301)) (node (node (lf 43433863667727) (lf 112157702848519) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936768500368374268044) (lf 139654620758136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418185) (lf 8117396137233185439766) (lf 62127843418185) (lf 62127843418185)) (lf 1040507)) (node (node (lf 1677910037) (lf 125354929586206) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 5903624713299868942348) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733373595) (lf 8117315077937450762272) (lf 121510733373595) (lf 121510733373595)) (lf 3178801)) (node (node (lf 18144022454287) (lf 125356003328046) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 5682263785514463297550) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 7305766433879904206896) (lf 827491) (lf 827491)) (lf 3506533))) (node (node (node (lf 1171591) (lf 8926396470) (lf 1171591) (lf 1171591)) (node (lf 7046897705) (lf 13825114190) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 6936804515414115024916) (lf 44535388872717) (lf 44535388872717)) (lf 16040911023)) (node (node (lf 1140973581) (lf 117656804655190) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122137102) (lf 9150548944137946316878) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933443) (lf 990874387702579222) (lf 5704933443) (lf 5704933443)) (lf 1720444884831944766)) (node (node (lf 14563877013) (lf 9371909846634584522782) (lf 14563877013) (lf 14563877013)) (node (lf 31339772813353) (lf 6493947545257412608012) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369947) (lf 7969840204539308245024) (lf 8389369947) (lf 8389369947)) (lf 3473723)) (node (node (lf 52228882882575) (lf 117659824472116) (lf 52228882882575) (lf 52228882882575)) (node (lf 139650796044462) (lf 6493947546356924235790) (lf 139650796044462) (lf 139650796044462)) (node (lf 13208364209916567371814) (lf 8117423177522647384120) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3482023))) (node (node (node (lf 1646725) (lf 13825531982) (lf 1646725) (lf 1646725)) (node (lf 3154468875) (lf 17046683732) (lf 3154468875) (lf 3154468875)) (node (lf 130306155323533) (lf 972858889681436692) (lf 130306155323533) (lf 130306155323533)) (lf 13651140117477859147826)) (node (node (lf 14026940557) (lf 138547525812336) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 136347495825492) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 6936768489915630878746) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 120409073868947) (lf 8043618180232095678508) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064487963) (lf 720652912501719052) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332690034719) (lf 1044923081460269088) (lf 53332690034719) (lf 53332690034719)) (lf 3440975)) (node (node (lf 855771900802187406) (lf 1144013269855109172) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 47834058006599) (lf 7969741115451901263886) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020815994978472) (lf 990895278423507004) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 86868935032839) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 112162668904506) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 8117243013746342936596) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 1044953867785846872) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 1089648) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 16912449632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405532684431) (lf 738672808569372694) (lf 131405532684431) (lf 131405532684431)) (lf 1693419988130267192)) (node (node (lf 47832446984211) (lf 1035914782559354910) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959857203) (lf 972878682836893752) (lf 3959857203) (lf 3959857203)) (node (lf 136354006221000) (lf 8117540254620284813338) (lf 136354006221000) (lf 136354006221000)) (lf 3244321)) (node (node (lf 4093911053) (lf 810743594062610478) (lf 4093911053) (lf 4093911053)) (node (lf 8389107771) (lf 846753702068322316) (lf 8389107771) (lf 8389107771)) (node (lf 53332690018385) (lf 8117423167627042734118) (lf 53332690018385) (lf 53332690018385)) (lf 3539291))) (node (node (node (lf 172037) (lf 11678031918) (lf 172037) (lf 172037)) (node (lf 1035920284480454790) (lf 1144016568389992506) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107521091) (lf 7674566191972782178324) (lf 6107521091) (lf 6107521091)) (lf 7584211047)) (node (node (lf 96217938927759) (lf 113258758144078) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709974640019669132) (lf 981896874993287244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 7969840199041750106134) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 14020088513050675347548)) (node (node (lf 2214797333) (lf 138549069316126) (lf 2214797333) (lf 2214797333)) (node (lf 101167217803412) (lf 7010429357724455305228) (lf 101167217803412) (lf 101167217803412)) (node (lf 120960977551514) (lf 7674638256163890004000) (lf 120960977551514) (lf 120960977551514)) (lf 3391797)) (node (node (lf 34636831121431) (lf 139649654702126) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576082975) (lf 5682272792713718054926) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076773038304280644) (lf 936845485825196080) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457383))) (node (node (node (lf 57349) (lf 12483338298) (lf 57349) (lf 57349)) (node (lf 15637749927) (lf 126457662455886) (lf 15637749927) (lf 15637749927)) (node (lf 100344827885064449117683724) (lf 7674692292762348781588) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129856716849)) (node (node (lf 2214731789) (lf 1117012563281772634) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155279) (lf 9150566958536455831630) (lf 105015240155279) (lf 105015240155279)) (node (lf 51133264076883) (lf 6493974574551758274586) (lf 51133264076883) (lf 51133264076883)) (lf 2089151)) (node (node (lf 1269787) (lf 1144001175227203614) (lf 1269787) (lf 1269787)) (node (lf 11511025036863824265240) (lf 7969687071156861091852) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510321741) (lf 7969849211738563002400) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 88521357615255) (lf 126455917625396) (lf 88521357615255) (lf 88521357615255)) (node (lf 13356277955) (lf 693632414249074702) (lf 13356277955) (lf 13356277955)) (node (lf 15503777959) (lf 8117540271112959230008) (lf 15503777959) (lf 15503777959)) (lf 3506547))) (node (node (node (lf 1384601) (lf 1106004) (lf 1384601) (lf 1384601)) (node (lf 12550774955) (lf 126458199326806) (lf 12550774955) (lf 12550774955)) (node (lf 8707800064226900869260) (lf 6493947550754970746902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121131061)) (node (node (lf 7674638256168252850316) (lf 1144052852877934716) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 26941189365777) (lf 9150566962934502342742) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564384967) (lf 7010591495007622332442) (lf 14564384967) (lf 14564384967)) (lf 3195149)) (node (node (lf 981886983952621714) (lf 11543412780) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178115550791936065562) (lf 6936723446222775697420) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701903) (lf 8560081973902582349860) (lf 69825498701903) (lf 69825498701903)) (lf 3375445)) (node (node (lf 2214846489) (lf 102261024309302) (lf 2214846489) (lf 2214846489)) (node (lf 127008023060679) (lf 792711606051405838) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 972881979425620030) (lf 892971) (lf 892971)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 1144001175831429150) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 119859250413626) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 6789095454835348815892) (lf 14564270279) (lf 14564270279)) (lf 7315693645)) (node (node (lf 81000834017446539126980612) (lf 16644087928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 136354743648356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656526) (lf 8117315072439892623382) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2040025)) (node (node (lf 84023517546404981246148614) (lf 837756398552432670) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538930286613) (lf 103360737558588) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117012018962432152) (lf 6493992592248802672672) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3162407)) (node (node (lf 6241296397) (lf 102266258800686) (lf 6241296397) (lf 6241296397)) (node (lf 8389107757) (lf 8117459182130410602508) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800609) (lf 936839988267057190) (lf 53332555800609) (lf 53332555800609)) (lf 3440993))) (node (node (node (lf 1220741) (lf 95666572230702) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 117661435084876) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 6936714443421567451156) (lf 13758980235) (lf 13758980235)) (lf 8523735143)) (node (node (lf 113811198697611) (lf 117656804573268) (lf 113811198697611) (lf 113811198697611)) (node (lf 26941189349391) (lf 1144026463994642508) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858316945) (lf 8117423158830949711894) (lf 114912858316945) (lf 114912858316945)) (lf 114852565098911132447113276)) (node (node (lf 5972959257) (lf 8043708244528061857822) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930775) (lf 666609716973174796) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332555817037) (lf 6936804522011184791584) (lf 53332555817037) (lf 53332555817037)) (lf 3178809)) (node (node (lf 52231030448159) (lf 12080037940) (lf 52231030448159) (lf 52231030448159)) (node (lf 69823216672815) (lf 6789077437138304417806) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132901) (lf 990888681353740336) (lf 130307766132901) (lf 130307766132901)) (lf 3391851))) (node (node (node (lf 79791760605869320014184452) (lf 102263507779642) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 14362001492) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 8117423157731438084116) (lf 114912724082885) (lf 114912724082885)) (lf 111225344864161882050265136)) (node (node (lf 5436088337) (lf 139647037456480) (lf 5436088337) (lf 5436088337)) (node (lf 105015105872015) (lf 1026938369496236116) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632900) (lf 7231844337501482516506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2081016)) (node (node (lf 3959644171) (lf 95669054717996) (lf 3959644171) (lf 3959644171)) (node (lf 136901614280873) (lf 6493974566855176880140) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369941) (lf 8117459193125526880288) (lf 8389369941) (lf 8389369941)) (lf 3211591)) (node (node (lf 105014166282391) (lf 139650057355316) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 6936696425724523053070) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 8117423179721670639676) (lf 66528037642343) (lf 66528037642343)) (lf 3424633))) (node (node (node (lf 1138699) (lf 14362402902) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 139652339056726) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 8117261029244364079126) (lf 1695823) (lf 1695823)) (lf 7852564565)) (node (node (lf 10134659219) (lf 95668115193886) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 1144031961552781398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 7231970438291049119770) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 2214813709) (lf 125355869110316) (lf 2214813709) (lf 2214813709)) (node (lf 105015911211163) (lf 6936768482219049484300) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 6936768496512700645414) (lf 69825364451415) (lf 69825364451415)) (lf 3490133)) (node (node (lf 10625756950164884619280) (lf 688182) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8486466154191170060422) (lf 855762000834707470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 8560226106682844512324) (lf 811083) (lf 811083)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 1026915279751708679) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 12483166266) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 8117261028144852451348) (lf 15638012101) (lf 15638012101)) (lf 7315497005)) (node (node (lf 918813498284261508) (lf 17046683653) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511117) (lf 139653412798566) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 792716004097916950) (lf 53331750412365) (lf 53331750412365)) (lf 16712016057)) (node (node (lf 963853893275631750) (lf 10603888670) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337364) (lf 7969633027961332547596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961242) (lf 738678306127511584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375405)) (node (node (lf 10478164998020239933452) (lf 11677630510) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 139100905971885) (lf 972854491634925580) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738600517664) (lf 7969840213335401267248) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375461))) (node (node (node (lf 122887) (lf 98964972666932) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 13691125836) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 7674638249566820237332) (lf 14698504387) (lf 14698504387)) (lf 8523735087)) (node (node (lf 7600842263877932630150) (lf 8926396500) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61027123601455) (lf 1144026463994773580) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912791167120) (lf 7969930271034297679894) (lf 114912791167120) (lf 114912791167120)) (lf 139104060407996)) (node (node (lf 12416393367) (lf 8043744273325080887326) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 7969669056758351577100) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718605909) (lf 8117396142730743578656) (lf 68725718605909) (lf 68725718605909)) (lf 3309881)) (node (node (lf 34636696870927) (lf 837768494254080052) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866543) (lf 8117243010447808053262) (lf 140200551866543) (lf 140200551866543)) (node (lf 127558718357668) (lf 7969840217733447778360) (lf 127558718357668) (lf 127558718357668)) (lf 3375473))) (node (node (node (lf 1646727) (lf 1144016568994218042) (lf 1646727) (lf 1646727)) (node (lf 3154485291) (lf 15435874388) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 8117459186528457113620) (lf 130306155323589) (lf 130306155323589)) (lf 958515)) (node (node (lf 11879456911) (lf 126451354222599) (lf 11879456911) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 7516979284) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400518164) (lf 720660609083113498) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3416479)) (node (node (lf 120407194820755) (lf 11543167020) (lf 120407194820755) (lf 120407194820755)) (node (lf 136351858458776) (lf 7305631306099873546252) (lf 136351858458776) (lf 136351858458776)) (node (lf 16913244378) (lf 936836689732173856) (lf 16913244378) (lf 16913244378)) (lf 3391821)) (node (node (lf 105014032031887) (lf 8043744285419708792884) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840344261) (lf 8117288046444081840142) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117020816129425608) (lf 936852082894962748) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 786437) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 14630649946) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 6789122477532624715798) (lf 52232104501263) (lf 52232104501263)) (lf 2040039)) (node (node (lf 5704687637) (lf 98966650126366) (lf 5704687637) (lf 5704687637)) (node (lf 97318524526761) (lf 9372081016405773746266) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348809) (lf 846761398649716762) (lf 53332287348809) (lf 53332287348809)) (lf 3227927)) (node (node (lf 4093861909) (lf 138550008840236) (lf 4093861909) (lf 4093861909)) (node (lf 103366643761306) (lf 792710506539778060) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825364451359) (lf 6936804525309719674918) (lf 69825364451359) (lf 69825364451359)) (lf 3473751)) (node (node (lf 10805821584) (lf 15435874358) (lf 10805821584) (lf 10805821584)) (node (lf 4899528773) (lf 8117504219226196017166) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 972886377472131142) (lf 1958125) (lf 1958125)) (lf 10603446277))))))
set_option maxRecDepth 524288 in
private def p23086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41e01b8106820b00dc08240bf808e02fa061c0470185392601b8e48823b012408e411f8092047a090c0490241030602380c08177011c05d40bd808e02f2051c0350145046e024811a821300dc084421b8072086a10fc039043d0f8e01d83e287c300ec1f04e218d4a3882795c0471e551b6e36d80109e6302ec0448f2f8116182a795c0e1090e3caa796c3d307e93cae04580bc9e531864107828a9e4f10a424f84829e4b052c1014f2382ea06245a84f218862125a78fcf1f031a064459b4f1f98d206245d14f1d8032006c0b64f1b98ba341c0be8b949e3307fc3cf4f179ca60b8278ac5a90c763c5a76bc3b11e291f9676b87e49e2f08942e34f158c7e39ce3528e729e2719c430a86b18d4a1ac2788c26f05551c863e387209e1f154c4354f0d806e00e419846b38d4a1aca70ec2651c393c2e26585770a3d39ce35887ef9ce61fba3b4c7c70ed13c262bb86c29e0f3c145ad817d19a53c160ba818916951e9623988608e671aac13283a906d10c7618e87a50f8e1cca781c7250e8d39de2a48e308f0b1e143f887930b391eb673b844a8ecf1eb43ec87669e031f1c3d24eff92223bf61dc89e88dcf1f443738056896712cc389c71300ad1e8e3d187d90fd11e063c086fb8fbe1bea3e5c7e70f96199a77dc4e711593be602b86e70fa21ca417d4eed9dda1bfa37cc7e10df13bde079811495933bdc2b085630aca2b2277bcef715a615d457b4ef78aee15ec5614ef5959616045754ef395e215a45684ac18ad615bc5604ef1952229e42bb8a6a95eb2c0c57d857715e91cd63ec87349ddf19e43e6c7d90f9a199a397c7e70e5d1bc63ef86f09ddb1f443874eeb8f5e1d1a3bfc4ed0efe1712377c7e10ddd1e3607580748ed71dbc26d47138dce1f443b546cb8fa21c4a0b8c5770996147c3c6879d0e921fe41b685f50d9505be0b8801f02dd384e70986730bda1aba774c23d04213b9e3a5874f0f1d3b962d08e3d9c7a1e123bec7d90ef9393e35581590a8a393a771c74f0e951ebe3e387ae9d031aac1d68e808fdf1fbc74b4ee18f2a167a76fc7410fc53b7626585610a393b6e07684c11db301cc185475f8ebe3b5e3f38794850f0a1c5bc4ed58c6e1b0a769c3eb0b893b462a7861f012a38ea767c5e104ae0d8a766cecd06fd1ba637480569d9b1824297473b8fa21cea39fc7910e7d1b8e37186c28f731ee42fe46df8dbe1f92741c4a10cb11b8e2a386a90fde1fcc37186df0fc61e1c74185ed0d693b2e13a860a9d9309d41df83809d8f02e424b4ec584ea0efc1bc4ec38fe21e123cdc5f30d851b2635386c882d309ec0b4837e8e7b18f436446e18dc21e6a289c0570e7a0d52091c0fb0245143e31886c2860f143c038851286070c1c03583028d8b18fc35383b70d893b0621e843900553afe35386af1d1a3af635386370d8917262d485c89d7710c474f47b58dc61ed42fe4eb98dc21e3275bc57b0d4e3adc35787e30dc61fbc7154eb78af610b431e86a70cba1b0c25e851c9d6b1f9c3c34eb3886e10cc0154eb18d8612f625e87869d5f009c0b64ead873a18a41544eab8ba6171a754ce8b0fe93a9e2c086c28ec71f1c3b14ea58c261284214809508a13a8e3f287e70f813a860ff87be9d3f18ac7344e9b88561a9c74d4e9d898a14f428e4e9b8fe61b7c3c387ef0dc61f8c2a186af0cba147274cc6311d2f1a9c3624e958c4216ea749c0b904ea0ef41724e9184ea0b92747c6251cd13a3673987ee9d171f643d64e8984be0bc4161435f86be17f23bfc7af0f8e1dfa743c0e5061139c63658e7105853a162fe878b0f8e1ee2741c6a90a8e147432e86b29d030c441b44e7f8bde17ec32c82b7090539f6132831106e11b0e35386c29cf712743294e798a3a114473bc7850fe21d7273ac7851ce71fc43f147258f8e1c92738c7250f8e1fda737c22b0c8e08ba39ec73d0dd31ef4374429f81d2080a04ec035053e027272fc5cb0832397a2e6c5cd0c1539b6103821c9cd701341e9843107e539a6137860a9ccf1914218860a9cbf012c72f410381f2040a1e2c3c50c960f22732c243069d398e136862b086a182a730c06d00d6016472fc22f00520fda72ec04d083201d272dc32306b5396601a809c8e231f843884e538096394a72ac2491ca9395e0a482009cab012c103822e9ca708bc00b80749ca3012c12582308eab015c1f686e50fbe1d52727c36f0cca148a726c6a707721b2a725c42300e9392607b81069c8f01a42884e45898613e42764e438c9a126a0afc15f02c600aa3a0c7f10e813906353831106e2387c3624e3f9c4e167271ec7f10f2512f636f87f2897312e403684bc9c77127c71cc42908a138de24f85a0851f187c1474e358d4e0ec431f82650d92387c1b64e1b8b4e19e430c8e1a9c67079416781e29c6313e42ce4e2f8dfe1f4437a4e2d886a14ba715c6a70c7a1b0a714c6270d7d389e0ff8792839b04440e64e2587ba00aa711c43b0a51388633a861d07261ac2363c6a70d8d387e3f987438fce1d0a147c095051d387618783689c37083c2d94e19893e167220fc41f0bc9385e35387850f0e1b8c36f87e30fe61abc2f486c28f6f10ec298435f8fce1eda1aec35f00de0d7270ac31106dd384e35484c50a7e14720ffc7f10fdd07f60fe806903fd0fee1e983fa9c2315a421483eb09011786034806f0615177e2ef80730bc1) (ReplayFast.packedGroup 6 0x1ac25f42c781d20c24037820284cf038c7924263881e194416182c704c6099c0668e5aa03b18a435f445988b2119c305501b849208aa80cc0f90209405e35e8d42a02b020404f501380d212fa808c07f01b602f2807ce97201b387c1b4500b84a2087a3adc2530439003e37480570e021d6c08b800f07d940261e380b90791401e3b9868e95bb132c2618adc89db14042b084eca00b378c6ed85931a8d400e28085611b65400637587d29fff032c0648d2e9ffb01f40554ffb81ae03345e94e1381be0b3c7094f939f2602b27fcc07100e60d827fac06b1fe93fde09f83609feb01a41b04e71882639c27f9c7730fe93fc61c3839112c93fbe2dc83df1ce13fb606f83009fd71b2471385a09fd328fc24f8a509fcf0dfc7ba837a9fcb051c0844fe384de0df27f0ce8d0d69068604a81a09f7b130c7de4fdf89f203fc7eec4c309b53f6e07180a29fb31be437e4fd78c8a182a7eac08102d93f4e0dc8bd89fa30c347cd4fcf8dc2167a7e6c2410dd116ce30b85b29f9701a41844fc98856114a7e3c0ff09b926c631f89b09f8b03ec08e4fbb9d721fe47dd4fc380d2041270ec63f1c393f0610786790b613efe1dc86c69f7b0c343e64fbb87661b1a7dcc3bb1f693ede1c487d09f6b18fc3644fb384da0ab27d8c26d05c93ebe136860a9f5b131428f45b387b216ca7d5c21906613ea6394873b06a93e9e3b887f29f4b07c46a04fa38bee147235bc6750c3a1ada0b8c15902e13d6e33a8f5a9c9b18f47264f458c363d127d0c13b02353e7e10c85ba9f3b103c25846b787261ada7cdc5a90f993e6613d837c9f2f0e5433a86b295cf048c1bd46698cd219cc5734f958dd61f8a7c9c6e70de93e4630482ac9f1f0c441b54f8d849a08c27c5c06b00de07ea7c4c1f11ac53e1e0a483609f0b01a42604f8382a20daa7c0ccc3035a30127bfc2191efb18942e04f7b87361afa7bcc26106d93dde326860a9eeb09d41e54713881e091c258c71309613dce75c8f718ff21b1a3f8c6690fe13dbe3f986df0d5d185630a86710d5d3db604480c29ed709bc1bc4e1781063962383c4c50f35067e383819e8fe3385c28e85ed0be61abc74686c28f3719cc29f87f11c2e14743f9879a9ed307fc3cd851c9ecf3ae428f4f65879e0fca7b1c6b11dbe0daa7b0c61709f219dc261854907b2135c22587630ee93d7e127822a9ebb3ad428e4f5b872a1ada3a6c3db0e9a015a7acced30d1a3d5e3ac87d287bf188c1ef85b89eab09d41744edd87b23b727a9c08701753d4636f87d49e9f04fc08d4ee184b6179229cc53909f21fc47704f4d84ae0d6a139c2e505ce09cc117472b8e561b927a5c27506f13d2604380c29d37185c74d4edd8a7a3b743dc4f4784320caa7a2ce750d6d3cf60f881531e791fc675a86df0fe11bce31085b8802300443794f43822e3d0637d86dc9e7f14dc21587c69e0b14dc7824f3d8a3e3cee71e859e9e73186c35747df893e1f7a79ac2651e693cde30d85431e1639d43574f35871e1adc76f836c9e6303840604f238a0a14d42ce4e318a9638c2785c4cb0a863c16215851c9def1314774c42d0a393b7626b8eab8ea61e2274ec66d0a0a1a3217ec6e50e560bf274dc3d90b5d3a26280868c9cff09941b84e7d8efa13b273cc0df0181124e30284929ce30f3c1fb4e5b8db61b72727c4fb0d191ee621587b89c83190473f4e1d8d4e39c270ac6a91cf1384e0238f308eff16a43bf4e118856393a0b8c6ab02e11fc63528e128fcf183c74d47e1875a39023efc6391c211f660c68f228faf062c78247d18d5638723e7c0411ded1f263538f0a8f8f1aa476e47c580623ba23dec6351d111eee1d48e7c8f731aa474e47a984a6396a1b6c6ab06d916be2d385ae8b8b16a42e242138062084a108c03104210f6e01983da812f00b404b41178082045a08ac041022904660208118822701040894101805e0402054c03f015102ae01f80aa815b00fc05642278086089a3d0c6ab1c290fb602283ec8b8f16a42e347718fce1dc23cec7e70f411bae3f886ea8eb31fc43d4471b8f7a1c6a37bc7bd0ded1d3e3de87588e331f4438c46ff8fa21bfa391c74f0e451c263a787088eef1e743bb47658f3a1d92385c79d0e151c1e3ce87068f671f1c3dc47918f8e1f123b9c7d90fad1cc63ec87308ea71f643b9474d8e9a1d4a3c1c74d0f051db63a6876c8eb71d343ad47518f221eca395c7910e551c763c8871c8e2b1e4438a40118fc2004238bc7e10ea11b6e3ef86da8ddb1f7c38b46678f9e199a375c7c90ccd17f63dd85fc80af1bb402b46e58dd6015a36ec6e500ad004636e80108e971d2c3a787fb0d911e1e31785a91d5514962bf83b302b60dac33286a706da17ec2fa86c90fe61f9c3c385248e7b1a9c39e43698d560da21b8c6ab06e10dae355836a86df1aac1b746af8d4a1aba35bc6a50d6d1ad635286b48a431aa429045258d52149228ec6a90a39147e354851e8a471aa429145b18b4e16c22d9c5a70b653cb60268f2c9cdf012c737409d81ca0272756c26f1d593a4e3268e92824701240914ea78c7a3a9a736c2491cd9397e1278e5e820700dc081422b809608aa116c04b045908be025822e8467012c11943f7809a0fda1fac04d07e90fce02683f287f301341fc43fb809a0fea118c04b0461087601c821c9e67156c71440a1806a028204fc035013d)) (q (ReplayFast.packedGroup 6 0x3eda820c5d31e290e161878385208144de1a4868e800301040004f6f8c1e3dba896c60f1ce5000e2018002a19f08fc86750fd825643f279ec53b1e7938562158e14a23b01a480c50d7882244723abc1b90ead433609490cc9f4303dc7d050498c7a41227f7c6231fdd14e62b085389dbb19dc76e5097862244da08bc12d022d1e36024878c852303441484515825a435a236c12d08d9107620e8514a07b039489644f1828213c27dfc39b1f7d3ffe306903c9da718e476940cd819a3ffa7fdc0d91ff539362c38e4c8f9f049c3e747bb8d561eea17dc0cb05f6425c393471780fe1c5a89dc143203142a606d90a89ecb104c7b24e6d807239b289cc64d01720ba23fdc3ad0ff63a0289bc261075a0da289ac5dd0dad2fc60d681b117e13dbe7b78e96a267056429051319dce0dba897c4bd0d9117a62f485ef201d44b6128829d061544ae128821a89e313c408f5129881a036436e512781ce028a08bc4e701ea045a007c64d1ea5000e02284e70003003c00180010e02045a892c5b90439448e039806d06153cbe13b82db1e5d44863008496a23f193424a511d848e04e4373511b81ca440a88cc6070c12126a88bc0eb04054456073846520293a7e04090151cb23a7c0b95113834e01f21e8c3d107c144460758f249c970964725510f811e0234305510d81d6130280dc0e1097d081e103901a8f1b04f43c6510b8852112a884cf5b061a3e52818c41507e938be0a181f88eaf1d5c07a8e2e85cf01b481842df85ce181c16f42c58c6a0b12883c6210d7d3efe1bc8f8f8c061afa385c7f30e863e3a0e6c5850399168e2878e270b4507367df81cd0e161fe2882c0e32207020472c51019726065c62c47e184ca1f826ffcc051c0e11ec6ff50ff83fe3a9a87ec3511f8a044a83cc06f20f143ee1028226a1f3116404f50f78066101c3744ce782ee339a877cce721de30ea856c40b0dcd0ac607390ac854f0a9c30182b0a1eb122425f4e2f9c5e044a879c01f1cb143c62c78da2829b05341b04eed9dda07da877c1751a5943b60718e58a1d70f3c20983e0a1d3107428850e781ba0802872c12b048e044c1a98fc58e7e1c0a0e7c1cf1f89438e03c80c70155438607d811e902f01fc06d809e902b205c40a8074a1bf03e486550dd802a006c03a50db8026006403a50d980d201b428c506b8d0219fc1fb4ffd810602143054249849241aa3abc1b91ff91c5e06d8e58891f00d407180748917121c245860a87b70ffc1e683ed07b61c5c3ab448d873e4072169c48d091e182a165c2cb05a6182a86bc4e702290a46141809685130a242f78290a1ab10642e58f2ca1a7010c868c6e5219f1cfc1a74fcd806204b402084111f99433611f8337069d432e0a381049c8f01b472350c9804202ea001c74f0dd2000c1f64e4b81da392a863c03308121ba203ec07d01511f5e3eb8b2502f22cb2862c2a9055e039404f4eff9dfe289450283ab12613bfe77f83ad0766242a861ca19075a27f2860c3b311fd42fe09380f3022542f62eb8a92957b174c55e400d801a084285dc0db00fe02ea85cc039006a0aba85bc1470a3142d6082832ca04f01c481350b3827603dc08250b18286080a857c14301c6080a856c465013d42ae0a29018859f037c1678308a15301fc05f50a78f4e1952852c7010229428e3d9874706dd0d8e035806906c5428609e81d703f1427e0a18108a13b04543c0850aa13703e408350998ba62a7284bc6f1015142560a6836285fb035417e50938a9a424629d8a58a11f02c424b508d83e224aa845ceab09b542262b090878996147a3a8c7510dc942160a28108a107106c0738461098142063f9874306d540be073902e8e571cac17b507f873a0f2283ec58112712b0e2c38ac29deb1b045648ef4a0f701c403785e2a0f301ac10150778f1e3b8c1b55075885a1482839c0ed097d41c631285b8a0df10ec24b506d81ee04ec08f506b840e086a834c0e51cb113b626584eca0cf09e41bc50658b8209542dc50638c560aba81ec66b207941865f08c8b038a354a82fc0dd1ea54176024804703d53c8e791837ea0b705947a2c3811e47182429845af87b216ba3cdc4c50af61e6a785c4350a51150e78585431e893b4e2d48ed29c7b38f47914f518d5e3d4434650598f4e194a82bc11119153d6631985a90bae3d6282ac13f0241414e3ac87e2a0a31764346437d81020df2827c1ff1da91fee77187fb1d2d41360b287b68f3b1e742d8472f8e5e1f523d3c7730f851d96780878a8b5f16bc22587650f4d412e18686eaa0930fac75385810fee1da4240504787ae112a822c20d0b81410e31886110952194a820c26106d1096e12d8360839b0ee40e6503f86620cac0a28104a00f401c3fa503d8bb216ba3cec79d0fa91ad62a8838f0d690e2633a83890d613e7e3128f9e9d433a843294fd78a9619cc3574e6b89721304070849a87e70fdc1f98e6b1fad40ee03f80db1cb2027c80880bb08eb10c4326902288db1354080c0f3020111ae23a860108d9116e235845b0c1540e613c837ea06f050c0824499805a034c36e44938926126281ac045008232f2819c06f0a2d40c60348516a05f1194260502d81ce12fa7e5c06f1f9540ae089800d044d40a60a482029e431924790502780da080a812c5ff0c0a11c2811c62b1f5d40860a58516a03f05243d44e5b80e6) (q (ReplayFast.packedGroup 6 0x171a584c55706751cb63a58370899f175c727433b8c623dba199c33323ee27f4267833b15220ee41db892523aa269219dc4cf066647dc8f989fd0cda1a2482d8925076a26948e386850676272c1ae830714d60d242618b0e899f1a248f991f713fa19b45848a910d4e2de41c1839b13960d741a4830d01fe312458591d7063e3f943968dc5099e412a5bcc68923e647dc19989fd16f2272c1ae834901fe3124677d09b06f52de67df91750ab625d41bd8a3b0106059404a892503fa2e4c5c38b5d0362062c59e90b3165d2c2634491f323ee0ccc4fe905b03fa2c241cd89cb06ba0d2407f8d3923ae31240bd8b7896131a248f991f70666416c0fe89fd1612272c1ae834901fe36ec69c8c4902f22de684d8cee96132a2c7df9175238e156c4ba8303134a28ec04182f1012a2de219dc30d1e960e6c4e543338d1229e436b91f723e627f43448a8b0d0a0c1c53584fb0a8237b4199833b07361af44e5835d0692373a19dd1f709f6150454586a90cda3b141bc89a504de25d418182f11612367c3b59149072203f43ea916113950cce4fe866d06660cec8a78683151137b65458ded0d7a3b141bc89a504de25d418182f11b5147ee21a855b0a5147de8fb91f98d121b5a8fbca1913fa1a0c54485a906221aac54585d71c9e1a1453551f5844a171a8f9c6890db147c62eb85c4a3df1f2425e8f08a3db443c0b94fa38d521b0c3fa8fa30fe545868b0832ca3170e2c13086132315393e33684c31c9d46ce26191b2a01f0ec431f8265201d47ae887816aa10305441d990811d2d1dae33684c309f61bac3b551e9897a147a755c7cd0f12147226dc4db1d5614728f3c0b90c9a3b1c30482e4a3cb190421487b4a3c702e40f44e7d9cfa1fd28f0c60705591ace2ab86b2a2830f741ea4441a28211042944ed78c6e172230ec38d0c3a3b5a4a0c577128139d6132836e8d670e3c359453f9cea14fa8efc60d0f6547761d783889e73154c79c51438d7a337209dc13b2285476e75887b89f77056c2bf8fbb0a3d47662c28aeaa3af1af46e351d582ca38427d1c7cd1d6a3e8a7b9c5771ee61f228e9c7f51d4d469e31f8e96a0fb05ec8d34ac39586161483e4ac3958625028e8c4bd1dd1473e25e8fac95971af466949399272473c2c3857f1595473e57e857d15a524e64a789490af624e28e6c24b06013b2e3258ecaa3970f0482d51c98a6a158c79d91b4a38f0e6c76251c5832a2d1279ec5671e79470e1ce8f6aa38314d479d8faca37f1e5c2d250b58736441c246839b1f7e1afc1e08603216938f625285631c7a46d629a91b49c9f40047274faf8c523eba6edcddb0d7a38128dec49d092546ee3c88798a37318842e051b7807600e42e051b58ac63bda823c5d1208d3b762628edc8cf318d433c5161868a45828c9c4c3232511c621a8470a36713ec72791a9a352135a8c5d18b06dd46c6311846e8a7f14fc7d651af881e1b9a8d6c17d16c946ae3268496a35317441eb85b8a34f05d426d471b844e1c6c38051718c5e45c28d2c073045932362628c8c8f7b08943de45c78c5e175c2e351a38bae1a3a2dec6230b7914b621d852ca3431284885519f88763b1a3bbc0fd09b5199e3bb8666a33b3b9c1b64e4f8cda393a8b0c66d22c1466e326843b0c1546660408172a2d705648b551978c9a12428cac7d507ae1dc426b50a78c1a176432946798c1a17648538678a32713ec26d51918d561e243c787cd1dc617e41b8516b8a7a45aa646c42d0a452f8e6b38be3038e32328c7c039006a0a9a8c6c023004e05aa8c5c6630f65462638b81e6a30f025430f828ca30b314c5c681891a91460e69a8ccf037a31f28c0cc87038e2f728bfc195032e35225f8cbdf1912071c6b24bb7976e350463f81c717a92ede5f88ca9036a2eda8beccd11a8206f463f517b981630d40e38ba8a2f305fc668517784de0e641bf517587323daa741c6331d0545ce112914ea2e3175c32a516f988633a40be8b7ca2d713148b5516d99e234fc0bb8b84a2d710ac29151699ffa027a8b2d0c501020aba8b1c0e5014542d685a837e9f1f3e3c1bf515da2ba458c0c69164a2cf18d432a42158c4616e410a85ba895f12bc6965047a08e16e2757c0231d5d339e1de8f4a8edb333c0c18b56895f339c5bb405780ae1db42575165a2c606046675163982a05ec612516189f61a428afc5d1041a16ea8aecd33188605d4674515b989633c40be8b84a2b3039c8815157893a11aa3acc7590f7d2c3e27d8691161e2c3480051558092011c0f45153883241928a8c0ed06150f861f09065a0ca17942dc514f8c5e175c2e38f570d1d4536309828ca29711ac238803b1d65452635484c50f95107e2dd841f0b81451e1b0832e9c4b02e40f34215842a3892763c64d1d8d384613a83bd070117f621585fd0f663b8c3c58e109ebb3c2426585771eba1fca85ac7ed04391d6e04080a0843b087407c83310eb60cb210ed03f043a01bc12990b4a28b0594791514381ee047282ad055024204ec1964441888200aa8a0c43f0a5144fe3f69038a1471aac851513d84be3ca2805c6170b4e083c12f83910f6a1c7c1474fb78afe1b1a33cc6790bb244da710c62b20c6402c15647ed804200940b6437d8d4e18fc13283b10f661d1c3c583710cca148a041c0a101060df2391c39304be0bc47108f290e461fb21c4c3891dbe) (ReplayFast.packedGroup 6 0x79404381e8a11f12dc8474ef395923bca8a3c065007200dc03191469bd3164c6f451d19b3e1af46d851bd943a055c4ff51b58bb2175454d51a9a3522802108c211142946a60ab8a1e8423055c4fc4005847a0bdc39486cb0dce0014108419d8e1206722fcc5f91e021f6c74e5195841209f23d1c7a30bf145fe06f82cd23992b462b88ad0a293055c4f94e7b9cf63b1a894c3b1225144be1dc89fa8f471e8c3565129876e27a2884c1651c59434e06c80d305193da67618f68a14f46d425ec4bd214d3fce2878ff320a13f7627c8fdc9d030e347404fd782de40547dcc26f05591ee607290148c6f0bac17245db8ee21e522d9c56719bd13763fb8fb888a710ac29e84c50c2e0f6435385a70b661ee476e878b0f123c043b187b30ea617e4229844b0c6e1374120840f01a604cc2ed47ad8c1a14d41ec842b0f7212a43d64e318c621b223f2c4a51fae1f94718453f8a7e3f5a3f7c60f1fad1ace31f83b10fde1aca7a8c60f0bae3d42853c63d0af61b0a851c577225e1f22815c42d2055401e803850e9ec32a042ec8a7a94cb298452e85d914c5088e1118a650a8e2962111c55704451d4624f84291ec1176e3a885da8ecb12a471f45b38f721d942d9508b8c92124283ac41707ed3a863188ea10a1d411e074830a8e7b161c39e4e158a8a3852815c63d1eb93f263188f5c9f8310ec9074e158c3e025470a4f838b3a0f948de4e77893e15a473b4f7f8ad6143a7bbd1b501fe13148454f39961e130278fc021004a05ca38cc6ff0e3240aa775c07901513ba614d82489d37037c18441218d0204826f6c42b0c3e025422884070f2d2c66072830a961b2d640cb8c269617158427d85410faa1f7475a87710dc23eb46f681750b3d2a4e050875b04f60dfa18ec3910639275613a8f768aeb132c2ba8ee8810b028438b9127010a125a4e6c53b0ac641d23e3d1ff02ae299a3cbc5451f9114961d985248d6719cc3594761831245fa2d9c6770b651ab63398f388bf319dc74d44cf8c323f02131c63504c5132633a9108898f00c4869434d885614dc228431d8c323f04107831c86973c7c6b28c35032e2d9a1a2c7331dd647d218fc7890f1e1f3477185f906dd055e9068156844715045414157868a130c8fc8f8310ea21c43418a6f14e20c7c33686b30fd21dcc3f587910f5e0e3c1a284c70992183c8d185d70c5e171c585834d069644a41118156863f133c19985051f060d14261831f138d17ae1058232899f0ccc7c183450986131433091f914ea29a453884cf0ab628dc254861120b21a0c53744cf94e20c44246897104c20e2c30985290a56109c21d814f149218cc85143458d5a3e0c3448311099e169c2f585f7068a0d7419983070a0a2c64586834913aa273435e91492352274458989c90ec21e5c8e8855b13810d162678f830d120c4419983071efe1b642828b190be217dc2f591f90d721af45898a9323521d843c487c30f8e429c823838b068a25ac2ad8972a14f0e2c1a2897a952716a42d38a929eff141458c85f70bd6169c53a8a6d0d7a46a48a48a7116261d843cb8a6923a2156c51b44cf8d560c4433687cb1efe429c375876f0db6135c1eb87d50d1a17448fc868906221aac36c86f3152a133c549c6831525429e35583110cda1f2c3ea91f90db61a3485385d50d062a6a7bfc3110cda1aac375876f0db6135c1eb87cb0faa1a342e88f8314ea1bcc53690a714e11b6e282833282af055c36d43458cda0d148ca8f7ea36f3ad43e351498c421aac0ac9148a3671d4c3b991b28d5b1ab48f9510b8c4246da1b0c065007200dc031836106511d7e3af859c9ec70f648854b0b8cda0c443598b0b1ec5483e05c8e42a217127c88547a78bb241443d3920aa0b318bc2eb90589dbf3b7c399520d8a9a0cca7c1c68523f11cbe18883ab1f050c7e3368349063e1cbc348520b8c6612943295149898a46a43c485230bee45227abc5d723ea3d5c74e51a98c42141433687530ee646a2902c3d70ba21bca8a4c505098a19b48a49204a0b3416474e520993a226441788958a40f0d244c8473386221cca902c6eb0faa1dbc8d4d1a91d39429e2d3900120a10da613283689d071844741468f8c661294853434584323e7c2e8868f068a0caa1f1c3cf07c53c163308f04a40712a430886589cc7191c7314e378ade38da84ec12d2139411e25490470ca544de3379136a0a319ac82851d1895216940c78450a39f473c2bd91d092b70e2c1c3895a95bf0ccc56f4fb7893e3eda7d8c64d1f614806280859c9f6f153c9008e3a8a4b149470f8fb69c73025430f8e38a40305dc2d05191a322148a8ffc6c123f138662b78e18a3fb15bc252859ca3ef09848fb51cf8c7a15ec364431f8cda0c4418f4e8186220eb42f486b11d02473a5c0cb811a6e05dc67651f78c621fea0cfc19f0e9144a632a865322521a323f0c63f0fc146ce33691b2a3af097c1789186a16b157485a4333a3f21b3c19951cf8bd239ca740c7e30bea1d047405193812a2cfa8b0c64d1f5d453e10c8f7f08d20a9a7cac15912910c7e1a480ff070e0c7a7b7c55306753a16318912c9c9f15042bf8153239e1b0a6f6c66d2325373e2d4863b1d09371619880f9207d18562d38f950c2931261c5909696f309843fd4aeb898a130c5754b0f80d602bc13944cf8b52133a585c7eb0fd21ebc3b991a3066a)))) (q (q (ReplayFast.packedGroup 6 0x9d4031806100ca019c76286831ca60b8444d806100ca0e7418540db873a013a059d1f911d901561cc8f0c80a7169c3da871f1e5101463078ebe809f09b431490b8807b00f44058581100d00f62c2858711590016021803f206a32645e0803d000a01445a18055009e188c7368053191e332c0598c9f0506208c40f82290b5a330422f8cba8167037c8e6404f807e2f0481a804f1982022e0708ed2809f013c66582290115013e027805500a22d0c002803d007e2f040218c99049e16d42db8cbb191e111c40d82831fda327a045c05500a22d0c4118095114d013e02a80511686010c64c90351cda014c6478ccb0452236445385ad009e0f8c65d405580a22d0c01e8043193240d4315862500a6332c02a8415009e330411488a680ab00f4312862b007e2f0481a83e31976015466080e11d51015681a8043193200f43128053199618ac0288b430452111c4534051800a00f401f8bc10086326481a90a909123304028862b054a18946478053199608a405988d880a7093c20c85cb0bc5014601f87171781013e20a84131982111c65d400581b600f431486250c5609fc0218c9901163954647803f17820b3464f82b3009e0144029805511220014442888b113a218c2ac90530f0d036e0218c9901163954647803f17820b3464f80db05061c5c5a140db8116010c64c90351042208c06d88270cfa1a144128e5f0bae332a06dc043008a23e2059c5ad197602be20983e2811740d40218c990b96332c01f8bc1059a327c4488651198202260708ef8807b00fc5e08043193240d401e806d01c2330404482d505ae0b6c05780b31972182c86a8f2d19961a0c1148a0111d20ee44074089807e2f0401e80e11982036c5a180df193e01ac0218c99206a08ac11882070416172c64782ab19960a0c1148822807b00fc5e08043193240d401e808905a6082c045822a84533bd43288c9e811740d40218c990116172c665803f178200f404484891982092c64f86511121022e81a8043193200f401f8bc1011217ac1694089817e008c0108089011617348d283f4807b00fc5e08043193240d416a82cd05ae0b6c79782d3193e32e430580bd21aa332c7bb903507a6109c01e87fd1162173c1f783fb04521a0c424802b11d20eb442c815d1c210fbe01f8043008a0fbc34288df11d218e424245cf8b9e3cb27bbc03f178240d43288cc11df3105487a4ef58086326401f8bc11d370b341258e9a9da71054754c48909753a8e328840f1df13a3e4d786178766265a149c2931c2d16be30b85ae8e371c6c0894e6b81ba080a730c0f521390bee03c82fa9ca311dc2b789389c5f016c1014ac195823bd20e7c13d039d380e23291269b2b050c88b4d7983aa439a285c50b0db6143265fc02d21a132d61d68996993b19547518f02992b07640fc4b0381ba38ba574c9d7072a2aa24a8c951154919a60a4829e828b05143344ae395d22b8c2ab8b0295d315442a68ae895e747e45534adf944a0ea45024955849e08b2180c06500c20c024a9c06d00d6178a4a8c9af05e226024a1c561150924ee21084be92672a341998ae291f33b547548ed691e722e48488a5a917315342a08a7890df268c17889728fbf0ccc45c47b18a9a3dda3b3d0171aa119a6192835a8c771f7c3b38ed28c2b382c603847b1c05172621d92188b4b1924218849a89d310a482444b79d8e477c9074463872a3c0a173c2e708c612dc4958aa50ae61a0456f44b788c60b9c5528a710b0a24aa231c2e7154a287c0b28a8b0ade1edc52842e78d9e21bc50f868505cd0cf62c78d4c85cf0b9c19e892b0b062bca19ec5710ad2250a173d22305ce24ec2b68ac485cf488c34186491c4610ec33e85311402489c4a185a50b920cfc274833d05ce118c25b906e88c710ec29886490cfa388c3418463093612de9128f5288c714cc73884150982156c23189550cd24194352861512a10b9e55089430a0210ec036806b05ce18ec25b80e101da39ac1398e6111f22f9c15e8d788c7710ec837849101ba398469285931b291726324867d1542488c711843b0a62489c4a185010d06254c09185c900da01ac17385e5198a17544a88e8f11e618ec8378cbf01ba164c643463b896e44548c989328b93169433e8aa12446388c21d8531244e250c280868312a6048c50085c9244a23e47a98225177a325415e8e511939172633e83068b4b19f45509223087614c491389430a02048c2d28307196916969119227128613ac84686490cfa2a844a185010d06254c21d85311402388c299922511f218ec11285c90f621b842d2849d20de417c7a982e71a9d489e2b68a70a44b3b1435e86d8a44719f456fcadf154121be8e58a1e90d721ac4378074833f0e2c04a819f1ef10bf612182fc9ef30e2c7bc42c38c760b0a32fc63f0cbd48861cd8f4aa43f18a41ce86bea43b053c8f74b8783122e1a79bc6751e6d486e0d38bf6a433192424d5217886246aa8dfc753237d477e20a83f6a01b15047d644558b4e477a226c4550bda113232fce731d2e197c8065215875a3a62781c60f0d610b0e1d48733044a3c0c1615213840e08ac126832a813b3ff404e521186620cb41298f86a41b3b0c0ff85210be61b227adc67b01fe0c8230dd09b06fd15662ac861b1eb53eae1cc91771f5642ac7a34e7f8cca0ec43a58e7e890b3b5c3b38484a3e7) (q (ReplayFast.packedGroup 6 0x4e03182ab002600d42e8801511ca22a411488dd0ba61a0c47140158026218400b8819002a20bc41e80350ba208a44478723110500d644780b3002620f403186351136218433a860f002e20641c982f11939005e00a806100ca0c2403185cf0639004e15388650166223c18084a10c22018403382a7088612ec41e8037007200ec352867500261ac43578017089235c418d8c5a802f00dc01a803916660c6c5b5401389421844320806100ce0a9c22184bb0556004c00a80bf002e01943f587e30f22196415b8b0523ca1a0c15a822d17c90ade2508611002a005c03282b7057647941158b06860b0bc489e42a780a6228400a882f06c2223c1788013002a018415380bb05d6192441e806300ce226c40088190c1e477442785cf060a130489042a780c6226c153888f107a183c1cc80150cfa20e4425838910b90e6641e86750d4a005401c803b00ca019c34291cb0d0619f446488cf0bca238441c884b099616fc2d4830d044a1f2c46d87ab0f0d0a9e1808015105e223c1cc836105d60bc4307883d0cde00d401c8819054e0c141c186250d62220c3f485d90ee644dc4214399911e20f40318015113620bc42788430c1e0e261d4838886c320f400a80390076019403386830cfa17942df888f105e210c44b867911050d163379172863b0e8c8c74305806a00e478843019136018e03182ab22160054030803500720194369836106120a9c03280670bce00544178883107a206444b888f0bb20c12031c2ab22160054031806100ca019c18e839f06021b4c35e85e7068a20bc4418819112e223c43585d905e215346dc43458fbe234218ec2ab0d060c72161c26505850c7618e8399070600541e98897105e2224427834510850f4e42b8aa1108e055c45f431d87320aac885839d0d06225c4418889107a210c40c866f0baa0c341a4831c87331b4c155432181fe15342828c64860b0054030803900ca09fc178820f060a35ba155c05311410a1e35e8d3e81b71aa42fe405381660c8405980db111e00540308065061218fc36086a7006a00e4155881904be0bc40298399109e210c1e38b79050e35aa029d10b110600540308065061200e441e820f00a60e446b4405387061aec02942ab8166036c00a806100ca0c2431f8035007218a48c78ead05560e0c427825d0ff6210a19dc30f201d014e885827f002a00d401c803b060220f44418619041e014c6b48b691ada109c35e84450f49036e06d889a845300e401d85bc81b7134406d888f0c7208a41e9861d05e20cec42043d3845218e426880db002a0f4c41542298c72134406d888f002a08a4419882b10520eb458442298c72223c307865f0452210232fc4d101b6223c318803500720edc19d912d05d60e0c15388188c73134406d85cf0c72206206dc6730ce2036c45d4639911e02cc178884306771344447860f0c6200d401d86c5076e1fdc19d87910a66455c32c4553876e154a2e7c01500c200d401c80650c5609bc18482aa89a302cc190806300c2019403384d11e1a0e0c2e7867310d5173e742888e89a3173c78785cf09a219d419d888e8b9f223c45285538ce62c22114c38f04511346447883f0ce63dba114c3b104510f4e740882886430edc421422984ca197a059c015105d01561868580809f30d4631859b18cd0056027801507a6015413682290166210c447884f113648547468320809f0f4c00a839f009d0c86190803500723c0c356838320c621821e9c01501662064421822906420f4c44d8e81109e3c341c1806100ca223c1858e85077220048ea8e9310f61e6c43243d3903200541cc884f071600544218399109e02cc40c8b790c62223a190c6770ce6220c885889a81b700e401d86230b8101463188654802b08a431c80b300c6018401c803b00ca019c41e867b002a036c441910b0b7e170431185dd1136223c18585ff0c062184444855300a20e9c78b40db9032083c190889b01b608a403080390076019c43083d9110213041e9888e8643206410785a7045202cc1c98f130fd61fa43f18f010e62386c421867b0d4e0c3437584d10641036e10782290166173c43d88810a6a159406d820f006e00e41c880ff0d7a30da06dc0391ae5005641e82290166018401b8035002a004c00b803900ce09b444787b511061e8c430862b1c420aac1c182eb0fca226c06d85cf109e05cc23a887b110203fc43284bf02b2129460e47e58c1a18c401a803b1e261fac3c88659093a11ac2378533086210d44328eb710f51ed601c803b1ef91e8e4478229006e00ec1ec87a31136013c07f85550d7a31723d1c5a7045219ec05986a70d5a1e8c3f485d311121a1c4218fbd10e5114e33b84528c7318e444b45cf8c4e00d401d85ce8c7347fc05945cf886a156c23945cd85ca39bc16f45b780823d0a2dac56f1c5516062d38eee8ab33b9479f41b9838206e4645455797c206f45d844859a320c6c69b445f99aa3f4c64140b3816619f445043fb8ada415a1fad0770a3d0b4e30782d287df30cc8d68cdc87c715b47c443d3895235c21ccc39b1e190b6e5968c2902ee306216ac0b9223244e2059c0b3112d0b4e2b487e4816702cc114884f02ae210a152c5d71d3908a6031806100ca019c43540b380c60184032806710d602cc11486730d0a21cc44b888f09f6155c7a88683111108a6059864b077e) (ReplayFast.packedGroup 6 0x35f244ecd41047234a239cc247235d1cde1668711849608aa006c23f066e433439b87390df61c44006811291373f141a748999f3200aa44bc6510bf6387244ac62122a61bca447c4c50e351f5e16d818f0fad222e0bf8183164d0b6e78382da911331d466a81ad1795221e44381bf035206ec5d8488788be069c0d28bb8800f0aec00341b98aae06e40d281ab1781155e44381b90aad221e5e28c6b038e337a442c8ff03e2272a031c12b00c5002e200847900151e162b185010f0a15d22f8c5f11f45220e20d84c0910318443c8876308964814329487f8cf63f1a43dc0f91fa921ce35484a9085619643e08eb51e0a0d7a286c0f5081a398436d850c85cb021c04682e490e3108c25f486b829614422dad1fd1c4e16d20dcc1a7037121965e38ccf035a31ba13ec025003e09f2431c54d1efe3e9c7ee486189f23dfc2b58e3e8ecb13e47bf856b0ec91f260ac836f1dce1f2242ec131026a302a42cc17b02ea31a242bc273161e01cc260484f909e15942b58982909f26242b08984909712a470a4849a3e605ca394c7291f2a245a394c15102a628aa2bcc8270e52253c57b857915f9211e4238ba3166e06045a94847908e344c0cb8c20908f05f40c28c688def098437b48438862191424a4841a0ba07ac0f280dd00e9193e3c9859e899302543098261085645ac0ac878b0f1e1d8c3908ee308a2461c32784c8907f0c347d1483d9c3e38c2127c04b049e01d2061c7631d6a1b8406148399c7e38c2419c195031e30d2417c6010bfe011c026849a8e531ca48ec89488e5315fc4a0434d869a2d746a1819518550d361a6818b0e5120ae5c78c550312352a352c38b0d4920a631886c4904f209c2b9856d0ace2bc2413c827129a15844a348278ad6159449f4825904a263c1dd88fa904b0edc1dc88f4904715943d64821904228bc50683a9136920864108999076e27ba410c3b1075a265240fd0c90455206e29d881982b247ba00bc3d7002d203e56185730ade15ac49a47eb95921faa403c1590e35173e2e785650ae624da400d0db21ba05ca3fecc79035a2f3a3f5cac11de62bf2352c2610c3e036a28fc7431d6a0564346851f0bf61a923f2c39b1f1d0cee1c3833a8f6319ec3d8416d8a4e05b21a6cb871899030e215861109520d3429040c181860304010806b04551f8e13283b106d91f762a787dc8e171c2c90a435b80d20d6a0aec15d06f51f7e07c816c8fbb10ac25487c68f971b6c8e047c78ace054c0f88ee50a411f162b38fa48e5330ac0c78b2e8d230d243484727832a2d62378c0711f091b2e06587290e4e1b2c37887c500130024054429781ce0a5c7fe90f88f03010408b84031e81142e096840309ce142a286c12d0a1a1e0401b47138aca1b0a1a6c5a102ee0d32346c53b226517e634486d9134a17644cf85f90d1a266c8fd89a28d1b26944d586890cda141436b87130f8e0a9434647c78a6a13143ea87dd1d6a1dc43708fad20fa167a346c68d13511c4e2b0868513411a3634486830dad0c7606b86910d1a0c7438945f18be617c475547b5a25232d44c947a7947e0bc44cd471b8f0e15947b34719848a3a8a003c2370e321bd4054800700121c6a3d2c14721d11e8e0f2900903c51e6e1d88fb48f1b094419547878aca3dc21b8c31102b20dc23b9d19d19191d3e5658cdc8d2719ac3ce86928e4716748dd86528def3cfc0ac91308dd70bc48b34667873219ec33346b18c1e3f847bf46678986199a356c887112a1ab434088708d5b21fc35888990d5a1b4c44f46ad8d5a21a2226c02d00661132362c42b1eb91ab62b584f90d5a00cc017854d002d1ac643f86b10fd221a43f7888c8d6300bc3a988690ce6152c7ee46af810205aa25dc41b09751ab6827876e889f00b401984290c221284227444d89521132352c66506dd04fe0dd812b066e179c7e28e64807304fc0eb803882bf04b40998c0e8027004c0af44418026110210ac013042919e6009878c8ce3004c725465f80263b0231cc0131d6518960098e5c8057004c0154075802601d230ec63f2145185e156827104de05aa2fec63d0ad21b0c7138e768bcf04ac0894301836a0c021ccc54d07310196250806480c314dc03045d58776185a2e7c6c11ca1118e33a84628b7f18fc73f45bd8862423a26fc5451bd900d621e8034846b08d487d44d98192444a268c0c71dd50016020800489931aac8c544c78d4a1322224c23d098d111e0718e9e888b19bc8254003825a000a1f6c61123410f4e1938ee881e70a7488d400b838e049c07984eb001642921c6c92f12220e3447843a3874624c42b88a54874715cc2b7891c873319ec7ef43938a1e3c647ff4389836607146424361888e3552100c20105690d4e1cd9106863b04dc09a86908637139c6ff4301809a01240d682b7997a11ec66042b5809a011c6af8be108f63562155c5951abd0a9e3f78e8d1efd09de3e3892c845b11dc72889390ac62532114c1a50229002e37b874f0156002c1f640d381e6145205bc02d01a61b92059c0b90c9a0ef47aa40918c1a14043d340678a024142032c4290c661202031c23906720d4c7e2811880c312a479f85611d861e4c90040538c26097c178828a8077008c0138172807304847fb4037825a045201ac277016e024200bc4df0cba136200acbd51a420aec695401380a62284009867d228d))) (q (ReplayFast.packedGroup 6 0x244a49cc0fb1fa9173e54683338666296a116c22d1272173c49e4ab79f1a2eaa447c535111d06e60a781b88dd7184c3754229825208a2080c1270201236e06a88da886710cc8a0471981b21c62250cad309422ada41ec3b310792efe0d881b5177d22a657b8a048bab24e42e788a8875f3a3c2ea83af144920f641e836a98bb07f41f74c5b83d2455407d802a98ab0dcc1e34c43a166078a619cc5f1866342261bcec7078d30ce0be8b9698532f0c23e8b20983303ac25f4933951a47fc499493b81c224ea608c6970a312abe29d854f0a9a2aba606c6850dad30263428be38d021b5a5e8cb1d032e2ea25e3ca670a6a2a1257ec8c912a21594437497f866e0cd464b4947928e345c11f8d2a8fb32bf43ec4935926a25fa5ddd0112176205c38b843122c12ece81d819896632cc46854b779ace34d43288d5e83332eec0cc817b03222d4a0ccccdf030a2d9a0c3cbc70332061c6198179183d061e5bb8187182506665e3819903162eca5e3cbc718522ddc6294bc7833235240ba8cfc90b32f1c42c8cdf030230d242cc859031a30825e3cd1318d205d46b24bbb9746344c0bb8d649757081c195419b978e2f440cd4b3199d2194468a4a2b92d625c44ba8f3f12e5237e51588de964f446c3b0407d80fa13445a6436186c22d923eccb310322317a1f7c3ef0fb22c9c5a2819718252c9e0c28181164d2e964ba8a1923ee27f2592c60d0c2625da590cbab164205f45e64abd957a2eec0d581b118ed2af666e8c89037a359255dc0e11ea525fe55e8aba929b03e40b9447f88fe37ea46cc8d917c511fe23f8bfe9117222c8c1422b87160e3c4bf419983322ddc0c08cd28417082c11542998c560a6430547d98fb20fbc0bd819116490336066894c800f032c00348df91be28ea5b0ccc91be60cdc6ea419b96c2066c6a249ef93de30225aacba516aa064468a4ba582ee05ec5d24bf582ee05ec5cc49ef97ea27bc617481f85ae207a5facbf51811302e464886f0a6e1e9a604cd0b18c205d46ae4bf5831a05ec60e4bc398c22e640be8d0a9777344c0d28cc696ef06340c9817b18312d2e5a58b7703262eea5bbcb57033634ca5a5cda11a5a06445bb4b2997862d2c594818f18752f0e6968b57032a30925b5c7170c92125c790843d01412cd64dc89c5136e055c4e948d991b22cd45e14b6982562e3a5a5c18903162dda596cb2d16d62d2c5c6817719f92cb65968b69030e066c5a24b6b82f2064c5b54beb9caa0cba5e8c19303222e22487c90f17a206440c68b2897ab05bc16d4b07960e2eaa5e8cb7d0312310a44cd06702ba22625e3cd5d1bba063c5cc4bbb831e2df25dac13f1b412ece0bf8cdc976346f452f4bafa0da07925c7c339000d2cd60d88c0892931a5c183488b929206c40d28cea87df0fbc3ec8c1f02ee2cd23ebcc2f032a2d8216dc7d705b6222c8e28c12970f24440f88a189667062c0c78b3280e701cc8194b4b832205ec5a54b6b831e2d425b4cb2d16ca060c66e4b5b968206246074b43991235440dd8cdc95fb06240c68b96921f34cc57e8c248a2704d4289490d921e174c4864b2f96c2060c66c4b2d96b6334c0c28d489613313c0ba8cf8957318047c845ff8bfe47823b0cb0915721d84593819b18652c26584818f0316064c59a4b09a30a06340c88b2c8ec306643b08b6495732d6c3b08c28926b17642eb8ab8825f04bc49a4b07831206345904b05a1c207a257ec19716ad1e76306866b0f3a41424d3c5f9134d2bde1d98efc90bb21744be4af193e612a44fe433f994236ec19f8d7e95a3174c50d4319933a0bc44b643158632308c613831518512b2e030896a959306bc0d68bf4926b24d4605812b184d26164c290bd152d2b0e72d915095830fdc84548f591ee0bc447848e391ea238a517c9a1133601844d64a2b894a12a451949ef830233624ccc9991b8632cc19c8d8a9333266465183351925266619b833f1b01262619b833f1b05222619b833f1a41071644481c491f723ec5ed49858bb2426249bc041126d260e0da8bae84ab17942ef825523710e265dd83891965221e324845f892e124c21c83f6819b035406642738d06192c13941c588be221c5e281c518d5253e19a8c7a929b236c066494998de06ac64f4941834a06bc0d88d0491db32a40d58c70825f04bc47648f5928223d40da8c9e928f08f41218d1891b7036446d40af815e0f3c1f94937808600fc5d94485808224da025c04b049601d218cc485062e0c6468d494191ea2ed249fc5930b3636ca49bc03f176124d6098812f024e31fa444c887111206cc0d78bae924f1b5433e86d8922f0ce41a8432984a2095c19448f991f22f6a47dcc85038e357a47cc3891a9923d60d681b117dd23b609a8129181921960dc8864819b03347fd8bea91d324441d6893091cb094412b832e91c72f4c63e81c71a69238649685d9124d1e9e3d3896a90bb0bc44d642f784860bdc095885c91bf128452648dd84860bde7d482f691b7032c5ed44a7894e12ac51d48d9836a06b466548d1836a06b460848cf835a2d0a464c97505e2269245fc0e1110522ee0ee8122827f03d409f48b18f6a26ba0a0c1410a2d1d36019874c9153159c56848a78ac615bc54241e183c23e82452cb630306336a450c043007e2f4211dc8a10476091411b8d84847722846ba823b1b39228611c82470486) (q (ReplayFast.packedGroup 6 0x19fc5458a3b149a2a2446f84e8862329ac36a8311134a26c4410855b1d2e1fcc3a18bed0e6627f2188c9a5078e20844a48311060623246d48a5b1b56138c2728da7193643ac8368da509aa30f2188c8211362189474b87f70f5e296c4fe84c306222a1c7cf91350ba23c5454446258676272a2f1c1590f9217d48f7431f8d560c7a211c9530bc61894211849286af19cc1ab4c818fb2355a511ca2322ee32ca5cccd5d1a1605dc5cc48c991922a2a555ca8b0c6229e4535881914311f461d88aab0fa131e61f786bd05b5300e4d88c0298d70e747f14c0394f229ac51d86c58a8a1b125d2cba5151526c631889b097ff29347418a3a97db0e0c1c5901d12e92e8e2ad8e2c966f0d2c35e882b966e20aa3f1d1a71c3e1f8a59bc83316ce062c59b4b05960a079a5b4c0cb16d10b0615e82c11af5151e2a391ee937f237c54541bd99a606f464041bb83762e8c6a949bb978e33540e48c6a82b726ec0ad89de92b7256c2c489be979f031c3ab4ab391be3fa2551c985152a46d455049d994e227645514a83942613e450a4a4394862a0c79f8a74955b27742528bce8a0b2ac428249e380e2404a4eeca6109f229c2282caad0a0a2aca4ecca3f13a23cdc53f487590ea141427c89e290eb276428089dc883721b427c887487a3106c1e84bcf948e13e452441bb974606ea3dacfcb0c9a2f3a1d7c3af0f6a24c24dfc9bf1b6d003e248800f09252f3e03780ed06163f2c81186f083532f3c0d4921a979f34140d98bce97472e8c4a08c79036e31d25e3c1bd0386320a558c50109f22ac25d1c1a9034a32e2591ccb514ee15a452a45e7866e179a468c8d11759233e5b388cf164525365fb8cb9035a354a040c08112992e0e0968b82957f039c55f9126970704e463f40c9819234c45ee8d3d190e2da46924b3b826a04a465249db93b6300a55fce1708b106ee66f81bb1915276e5ff859b17bd26fe6d985971a69256e6db8db10b2234ca4a1cba3173a16445b244718c4e11c2484c95b12d20e444df47cd886a10ec25c44a189422afa06acb83167e0ce45b940c98f9a03540648bec8f9b34c40658bdc8f5b04ac64344619cb21184010912487b3166c6874367950e296c1ec8a3a83271b541b3819314f22a447788a5b0d7e189c5458a3b0c62476a0e6c42b0a8a3f220c9c3670daa1f3476687ad203a053c35f86270eb61d848598a6b152228ec4ba892513fa025408881cd1676064c5a047cd86ce1b548838a6b14322a445458a8714b6130c18889091d310c4633b85a70d561fd43e6831113f917c61558ca88a5f132c38d43678daa38a41b344538ad6250a1b3c6d506ce14bc3d691070be229a4536845314ed17c636a83670a5e1eb488385f10f5a2abc2b5901d1526328c65048299992274475c87f91efd1eb60b28ecc8a5f1b5429788270f5a29dc5338bc709f238323d6c827220e20a45348a6d14ae1afc3138a710f5a28da414ce29104e32f470684f914b228d44148a60904725dc1ec896a8a5f1b541b38ecd02ce1afc31486270eb632f43b081050de232a21b3c6d50a5e441c1b38a15144a284c27c8e2913b50d9e714910706ce29dc2f8ca99150a2914533856109f23b721b3d107203a1b5c344836714d229b4229ca3714ae208c53843678ad6346413083670be214dc2158f5d0c622a54448888d08a629822f8ca7f0a9229621b3c6ab147228d451e8a3f0a6a13e433b85f10c6237841b391ee9a4318c48f74d1992e634644b54d1ba3ee27e268cc97b0a6e20a2297c52f144a40744c0838b194114be714852e9a2f32ec52b850514e5332e7f8838b12b114be80e8ca10a5e28541c589708a5f15ac65086bf0c0214bc3ad8cbd194735940c78ba28a9312a42a488609943328c6504cc993923cfc4e04cbd8a9a153c51a45db8bb61672108ca730422295a65dc50109f2298a580c4a11601288e5478395139501d61ac8074845708ac4b28397144532a665d8ca90b22164c7024cbb9ac235942c78d5c855732ec1554cb58ade15ac5244ca99c16166c7064ca39952328a155ccb50556358a65dc5890b1a162c6ad4cb58b2e16647034cb3951e0e5c4ba4ca98b1216346a34ca39a96165c6f14ca19bc235242c88de6993f341462c817d172532766478aa099330d2c881885896b72d6c6444b8f980236bc6e68d97171e330264bca1f02b229fa649caa114020d244e84b07960e2f7a13bc90b04ee244261ccb75187206246934c5798ae340c0be8b9095ab324c61a8b6702fa337a55fcabf093e2b52631cb9b18c605f46864c93992630840bb8b36992706240ba8b52991f46a453045f18aca14d426285f096872d0c64781af034a340a647cc77035232da646cc8d1a6603445b24c8d81aa033c5be4c7d93ea0d244e14c71808e013424944db898a136a4edca170aca276a637c3ad1401317e0ff8e4d13f92fc607f8c3493b7283c76e8a1a86af19d44ed407586ae01d25dfcf690f2517762ee907095bf188482242fb857a0bea555ce1f0f35036e13280da9213430c54848fd9212430447e47fd8bc2436476c851889431ff425084a515552b4e80c81e485930b24168860a930717848b08fca927b0b3418448b197e22efc66381ad180d210e0e08bd88ffb12a425043f187e2210a2abc7b515be22c20dcc1b90aae1ff40d88982845303d411449158862422a489c9150ac6) (ReplayFast.packedGroup 6 0x45841c1814f142a0c444d041cd81660734144c6d51e662e8c0b283a0839b005c02a856b016610c436a8f33174641348b08383029e088c1c289b91c6a26420b8c30f0bc502ce02a801706762abc0598a69146e29c42b2850f01871fdc3f980c30ff102ce19d8055002e20a405981711fe2073450f8a7f12f6112c51f41cd955e18c43ce88190eb105c6557827f039a287c53f838702e107362b58aaf0c623dfc3ce87f70ff2157c40c87910dc221e443e8a392086480c25482450b3a168427f850303ea1caa059c055002e0fd419d882908c6073453f897b147e0e4479f861f012a10ac3c587630e421e5c1eb828b13563a4c05982eb04920a2410791b915290a2e1c886a70c7e097c805828f15be2a520e6c017155e18c47bf87f70fe61c843c88eb51456184c1c881cd00a2480c2e88a391eba17ec1458f29041a3a5451e41cd85d63a4c0e64463873a157480e444b861e1bda1fac33b002e01541fa8a6914ea28dc53885650fce143a1fac33b002e01542b5882913b23dfc3f98eb50dbe118c521433b80aa005c19d904d07ea29c44e38971142a3fc468d43f5874215ac1fa864d1f82467c04284150de24434084882a867710ec02a80170daa458482683f5142a271c19d89a087eb15ac111854d070a27443b289c0870b15ac07f83990cf61dbc43181ff143e1e6c4d542238a82284a0d0cee72111015600b8a77034201544c08a8509961584552884b148a10c435489d707221b54313822313aa0e845128b17061e199c533422393ae0c0c4a88a6709f203fc6d98fe5188906864eb801714ee01541118a6707321de4384876f0e821dd439080ff0a9a26041c88aa507ea0e845128f33061e09841c28a4506de0e9c8eb81a1029e26bc0f68e2487eb2a944c081650fc62e8c4d791d71489088e4c089d7155215442a186b680ab088c51289d7061e0e1c3558a77002e2a942d78a850a76132c2b0815907ea147c84483a70f821e2c3c4878f0ec63b8c1b78e750bde17d42fd89af017211d47d88a4505d612a4225865707ae174483880548b5f19d41118a2513ae0e1c53b80170876299c8b08399135e1dbc3a085ae863f0c7c844467593ae005c554855114ee3e5c2a1c5430fd1088e00b826f04460e7453b901d0a660dfc1ce9145150a275c0a790890f12150e3a9839914cd088e5748017209a262c1378aa913ae29dc5428675099615842a18a450c56399c552860f044628124c5c5510a762bfa4c3c4cb098a295a4b5c9c514c60d244fb49539b4634d40bc8cea926744046f846c585e2267a0e6c6c50399235646a8933032205ec5a3493399d205dc5be48d5999e34cc0c28b568d8b18fc3624821a2da20840c8817b169120864108cd091a7234c6258d3f03122e12469cb0d031a06445954821830a2d623b6c76d02f2063c5a346c58d8a21bc17888208d8b29c43628a7e9173075424b43458f92272453f89fb15020d1453e46c58d8a28fa0e6c9af135626844d181cd133520864c089710d8a25aa263c5d7098d1f8e1de80b91d2602cc2f0824b208e2c123e8c02907ed1f264e489fb06922a02111ca9f0446275a02aca0513ae015454c47bd81fe136a3ceca1f142e073450744fb86060e845108965132e26e450f84fb072203fc1788d9f1fca30ea33bc9fb0cee2962352c42b0d4a0e2c2914541933e157c4e244c98a8213223b5c38b12e51d664b9838b16f227ea38fc2f113411b8e4d389ac851b184c178825f051919de0ab8a808ce3155475246258bb21e722e2c5c5148113261c584c88023004405445238cb6148a2e3cfcb0ce1004e00985308b8b452451a42d58f5e088631785d70b8e171411083e505a9148e3308663063e148a2a9c30f0aa505c663781708b5f1ccc502455f870e1f422a9c0ff0ed5151e72a90c489fb1b4c2e744c7a3ea1d6437540178b9e19f400b431187621f8a00bc0171521088e2d484c6802f2a2c188801704460d5c1cd8ce7136213f42a386271ef61b5c2998a6b19ce154c1bd83a71d321fdc392867f134a25d44fe87bd1511154e0a791ef14f1151e1888223002e0e6c6738357180513f6188801704460d5c1cd8ce7136245dc246814f0a6629e48f78a6a86af0e6c8a2422394d6088c545424188622752111c223139618c453c85770996296c4fe867b117220fa111ca8b0622005c11191d50622005c0b28357074e3a643fb8791072a1edc12043958ab644221abd05b062109064648bfe8447059402bc39d04de0dfa00bca6b15160c441ab83950c62154c111855f0a8e234c46a8add13162b8457a8afb0c26476c7b491ef1eba2ad438f876f0f7e053c2fd842d144638444d982f100a61bac32c914d0482127420790d3012605f402b846b09fa005a2a3c31106ae0e542a986310b5e288c0a785468b5f0c442d7855382ca288c54786310c1e296c3398624872b45d41de855315150d5e5358a8b062218c41ab82230cee288c90e83948cef0c442d7835782ca288c547863106ae183c312ce73074e416a2a9ca5b151e26942a989fc8a8f0e5c2a389868b5f18c453c8a8f1de21b8a1cacafb072a2792188ca1915220c4452d88b915550c461888a9089d319dc2d7431194d624cc18886d509d2156c5f68ba50ab6398c23a848d149a474c3558a5b13962a24261830f0cf63e6a274c4e912ea0e2c5d244e986221b54314826d2336))))) (q (q (q (ReplayFast.packedGroup 6 0x27c5b7426398c2427c84d810702123574685801f00d2027c5fa41a18d1200444938055138e292453884a5060e345c52b854d034216d46ed8a77070e472c50a41a193c612e4084855b0641018629d854d15b5004600b82ff124e00440308263139214ec0d08ec30f261b4c4e989d10ad20d1a131c0610022249c8e586d31669018600889270da6098c00b82ff0ad232ec14c80610a7606843d88ec314c21e4c1a3c4a5240101862b48a7f14b21294030429994c61ec454042638022005c17f892700aa472c3698569060e32ec13184b91566381a131ccbb0ad210d42ad83051e66383463383a10a9a065c5318a61173e19bc7ac8a5f0c860a62008c01113ae0bfc00b89c50a9a2744029c4a510c10046029801705fe004413184f907321ec43b790ff1509098e5338a59142618f440d4011802e0bfc2b4801107321dbc0ff8ea700c2129455240118022249c029801705fe15a45338a13061e0e1c2a0855f04c63ccc1d08a611d4e398c25285a30fe61fe452f87430dc241248fe85fb02f60dba131c01704c60bfa008c92700a6005c17f856900aa068c27c841b1506299c434830f070e15042af82631e660e844ee8aad1d4e398c3fb87f314be1da43c88743002227da131ca3504c62982029c01705fe014c0d087891d721d4c3fc83991d4e299a029c01705fe249c02a8053068e2a1452c867b01fe218c53f434782ca0e542b48ab3068e15a40308a3512de05562a78154868f487c6358533074e0184533883914c1014e27c8a6714b218f427c89dd155a3dfc3fb87630e421e441a38a350c4e156c799921f0706475402943478a9e10a47688611240611444b782eb012618a41ce8fb8868b31946b0818917390c1684d8e2c85ff005c02a82ff14961584265853b0d520c145298501138619bc523839901fe1dbc26d85f7088a27d217fc055060a0bfc8e583419422294c523815713e90c1617f86d3124d0bfe02a801713862954523867b01fe218c52842d5894a1e12135cddf0b36352a030c54d09f20182134c38f0d61055624f875f1da1004631e82d5075a1fec2f4836b0bf609ac134865902aa120424183e90196004216ac3b10e960da2147c53b0a3d098e7bf87f90dc21fdc3c887690ec618f42b5854f089a410c1f680651e4e3a0c70c8ed10816011412280cb0a061caa0d0c53b0ae901862ed839880ab015400b828f04c60b544e4853b00aa005c1828263138e0a3c16a89c90ac2132c4e985010d06273c0d089910172274431785d700c21dfc4e083e50b4906864db82ff13720ea4132815903420dc217fc9b70676256426389d085ab472c59a426380aa0a3c00b82d504c614cc2a6853b1c46296216ac9f914e60d2433782ff13420f0c3418a6f14e20b548d142ff8cde27e41a4868314de45cc538426380aa0a3c182835d002e19241a085010cde0bfc1c28683068a1f8c1d08ff1068e098c1a489491b7d0d1e7e0919f1e66105476d8f38868b0154182868305fe005c14783410a020d741fa8347068a1aa42658561076d0d1e17f8055051e0c141a0801723960d1a1fac3031402264c4af894907220bc48e843b78cde0c341a48691162240021c2c2ff00aa0a3c1828341002e0f041e183478a023fc41d0835d060e2c545898dbf12d6154c27d42ff80aa0a3c18283410cde0d7400b862906760d1c34183850172458413684751f6210ec21e913905fe098c72a8349218a107c35e8aa30bbe37521a2c34513450d1e02a83050676005c14783c3068e0e165d88c9d0cde175c74487db0faa1ebc3b88399133e47d44fb43478d060152131c9fb13d20e1c1314341802e280c186834712fa0e441c28a2104c20d041b7814f02b21edc5404385802e280c18691cb0d062a0454e86a90b52199c5314347940618a419d8a21070e0d0439989ad078602e48b0826d08ea3ec4341843b087a44e417f8a811caa08bc2b08159218a3c7c1a1c6bd1a250d063a287530732298a19dc3c123850b5616a87da863f15843e443058db20a3e33e805484c714ec13140c38a76030a145c5010513378c35e8e0c84c7132c1878159063d088e539866f1a2e1ef452b41cd946a02544b741719fe2332c4dc410d90de29fa02ac0550dad036e31a80da8167346c50a40558166015453881cd14d2005c2b2853b0c62271c52b89870cf620fc4fc40b3821a005c02a81cd01661b543138431044627541d086bf0a66098c53f89d1143e24240b842638ad618c47bf8263139220644dc42638fea1d4c3f98ff10732284c28f8a58844715ac1118a7f13a214ec2658f690ede0e6453042238ad63dfc3fb87f90e421b8411189591392264429d810f05120a340bc8262851305dc131c59f09f22712111cf7f0fea1d4c3fb87910e42189c1cc896f0722014e4cf896f060a014c375915f14b9043e29d8d20821b005c02a81cd01661b5421891610ad61a240868223070a27244e8853b0ad6132c7b4876f08624584318881913720e64111410d88624584315856b04de0e747348e67203a18b435686c30a661fdc3fa87f90e4a1ebc3a987350dc20434530839913a104362b5810d139226444e789b7138a3d7411283b71e2a225c430410d8ad60e6452c886d133e27dc52f8f5d061a08941db8f1506860d04087810d068e10bc76b826309ce16720e6c0b305120734059843100aa1b547998ba3209a) (q (ReplayFast.packedGroup 6 0x40ec0dc46a58d9e45d22dbc5450d4912662068498847308e419c85b68e5b30243d2468d89ca04622f4c3a703cd106620c85e90b961f42286c4e50b1e14322eac13d1af1009e013906a856f0adc5e0422d8baa08b2332c59b1ba117ee2c985911b9117be0ac875f0f0e199475c868d0bf617cc3964371875a1e1c75c868d0bf617cc3a583708aef056429d908689c70e9c2bb44dd91d20eae1dc83ab14490a8627584e319890a4e2f782930541040608087ce8923126c45f84908907120c3b484dc8fb31a1400b4577829e223a02ac56500a906ae7848577099639f209dc1a3027621620abc157133d069e0d38c351752070460941a783562eb40d38c20835706d40d58ba68387078c0f283c3017d06fe83784930c8a41d20ddc1bb037e070a3ebcbb11539055e4cb899302ae26b22e2c5c5141d0b3e40b82cf0559187e308861f12f51f1e17889968f834064196425180d609447eb464f82a6193a2bdc3f70b9110fe8c6843e827704ec0dc44bd8af612f477b46778cee285a3dec2251b191ec652984c7133918761dd861c8d4b0564352443f887e14c20dbc1b70699195e35b844b8cae2442050c75b01410476833844a8143205c05080a30372007c034811c846f08dc37347ad9ff23b82088c1110246322a3cec8d122f502f68598109020e426c034801f0f6e02f40dc47978c5e47c23c2c785230206d40d88bbc8f0b3e046b141b7836e20aa3c0ca6301fe274a395c2450e551db621d91aa8e3f1a6419647098ca22ca2362c6c512dd072e38f8970837b06f40d581b118e5070e0dd876d1376250463a41b7836e072c3848bd6837f06dc4dd41a98f0206a40e181b703962f120d4c7810352337c0df8be08f031e043c2884319a91e160d581b517951e060d48d528eff45dc54942a18542458a120c537048113de27b895a801b04a4006476d83562f1a238c12b0ed9115e2ad847087a3115c1e847798c2221ca0d7cc5b03cd00360d7800c8eeb04b43c04187964e061a3b6c239122d1d7e29d88068eb314ec3e3474583aa3e823a0c01103f91cd600881f88e67017c02c84c08e4f006c02d81048e132ea40ca8b1c8def081c19746df88e23c7c8a546b782a6054450b46b1925a1b6c48f4335866a242a080cfd90201010e021803f11422f942cd8be68d2305dc5ba468ba32a0cba131cb9d04c6343a337c8f512550cd63378337066a2ce4636817718f519be337833916e2348c0bb8ce2895f1db4257459f8b3e2e0233ac8ff125a0d24485466f99062cf40bb8c748b6b2c1c2da8bd08ccf34e419c8d228caf0564491464f82b22462321c465097118ae0bd8d0f0bef17dc6b0419799021f64616819716bd1116877844502f2062c60a4137826e2cec3d68d3c8beb03e4357444d8bea24620c8cc091291061622688a5031e05e45a7417b82f62d3c0c88cda82f705ec0c28b628beb05644a5444b91320584015436b88960daa19fc5f5067e32ac19c8d868bef05dc5ce45ef81ca17ba2fac33f066e0cd464845ef852645a22f4c5cb12a9178e084810700d243ca2edc98912fe329a17dc24305f516d60c8818d1635157e2af8cf08b5f370467881831709168e19b868b21c9167e2d1859f16b1168e0bc818f1691112e225818b22f1167e0c18cd086d3062c620859b187d09ae802836904d515062a082fe8aeb21745504321971a0c8467e455f98ee2f346748b6919c915664c99207135906068ad8559030a060459545599692065c60b44fb81c23be427a447f9aa205dc5c8447988f211fa23ec02f0062308a23cc47908fa2fe2240c18316cd10466458d351a8234a45b48be08817163c698440988221024704840b1be911162228cce87db0fb427d4411881a104209bc137170511366a3844d19f51046203840f1bf1102620484111bed106e2408d9e876f106c6a34011876e004436b4541905615042c9858f16c606546184553952229e48e78a4c80231a0400845439a8633d40ba8c4c8a830aac2cd90048a3f272c1c38a1889f72c246a244db929e31fa17fc2ff16661f5a250c727184d12066df8caf17e62da46c4444d82ee2e2a225cc1702f2309a1f4ccd30b3633ea17fcc4f07d20bfa222c17f184910b62168b2f02f2063c5a6442d971233e40bb82fe883731440c48b8a87eb128458043ed87da05e40c58c1c87db33640bf8c2e87d306245c443b78d0a00421c2cab3137d0dbe63e8a5286d733b462381751a6d0da62c8858f1a890d6e8338f1e868f09bc31485ff1572182a149c0e50526116a190c17d18a5018e2a68062860b01ac1ad42ab860a0aac17f4305893a17c435e8d4b0b1e351a17fcd5d0d7a3512143c2871a6d0a6602c8e2e84c705f463242418ac212a42ac42238c4e09020d0c6f1222d018e1cc84f9237d01567b4864e8023005c4938011034229cc369801100aa29240318a6914ee429c52b41a1802e1a2402a80111492018c534842d138e158c29d822280c700444938017034229cc3698011138e295c07f80170a9a01544938b2300c6156c1828c6880c7005c0088a7114ee015459189c714ae03fc2a68a49094a18cc0d089270972098c35e8011138e295c07f80170a9a249c53981a300c60e1c1c88a1512e20594635826f074e186c7f581791839018e6278e49210a427c84d8107021232b46de8d4519f2009400f806f00d219fc0318177045e) (ReplayFast.packedGroup 6 0x483c0a783a702ca0abc0b58c551e6505ae0b588eb10b620dc47386b3118105ae01e82e902d623bc42f883b118a2b8c30786731e6905ae0b588b71186214c2a8826882d715344308855106a1acc46540198e66016402f84bf0312127401e805b009a006c00c804700920174408816b1e3a24941b985c9102a0b0c7998239101213d4430880a83130a64154403d835a00f463881a300b60164023804903f606e4393818d222a06220d6c03d009a012416184f50c4606b42c2856d11ad06b64638573119900f60268049058613d40d1805b00b2011c02f81fb097e06e478e82b5007a0c0446381f103590c062c1856d115d0ad602c805f097e016c0d181fb009a012416184f5056a07c446388af0586068c02d8059009a011c0248dff056e139c5fd830103f235620c6c727009a012416184f5008e22c43c2879d031a134c45b8d5909ce322a161c05b00be304201ec1a3007a22cc2c188cc856b01340248d591916358c15a8efa8313006c00c81a302d6011c02488cf0f3a20ac0c4837320c10aa6023804905520b0a174c017124906b60d1804d008e172402481ad108a0fec45642c383722012157c05b009a012402f86810a3213d2154c049008e078a152cbbf0b3908e6409854b101108060958238835b1a0c02681ad101a1a14405856907d637f42528810835b011c2b881ad1802129444941ad808e013402482b700b601640d6820085430c6c6fe429384da0aa415782d10525096e34f825a84fb11e430a41a5a2fa23b40d881a519e508c6042892704620e6c00840858d0a1a0c324808504be249c31386d30d7e120c21885bd0c16385c23784b520ca3274317801084bf249c0428a3f04fa1b4c042825f0d0a02e453f8a71154213b4545425f84fa021434286830fb229fc4d58a7112f6187c54d8f3f0d5210ac12f8dce84fb1b4c04291cb193908c6042867d1939088e42481e4810b1a1404241cd821a0a9451740b58b1e16546db40858d060212058c4f71b6236cc2c68d30810b088c3248085078602e40588edb10ad02c605c83c323ce448c4434085810a252411189270da6088400b80b10c0210e405a85f1204e41e41fb8887046217947c381d503b226642548a3715620f8449a81cc816b088c0d086f1090e1b3c58240b1924e088c042801712921b4c11086490d9e388c05a86030d760a8405881a10de23284582817101c213047fc832d20da2b4a058c4970be202c40ea90792052080c1188143067e0cb40b840b582c6005c181860b0d7e17ac05a902720f2068445c825520ca3e1c4cc84a9126a14145b08c0b1b6902d600b85f10de22c1407080b509823fe413e8f7b002109f613e83a1020a1a2a150c3c106f10216111808508761572042c223124e19240b186b9010907361818e0f1c0236d415081ca82c739c424840858c92182c00b8223010a249c4a486d30586472c3db8163232a17042ef85c51a2e2a8c5d08df9012a208c0e642c384461572152c85d03960bc4565810c8447249c3698649086216f4313860b0d0a1a0c16182a50ab6120c70b846f096a419437184b508620f0c05c8223096e00ec0f381eb20f219e2152c9270c4e1afc1c1868305861f6432484310c1616f41748e1705490ba649386d30dc6055c1a980108587088449382c305660c0c34289490d061b3c17483a908660e543ec847312f229bc53e82f1200511ce2638f5712dd10ce4b284c714390ba611089270da6192416182b30c4e10c430586830bd61a144a487d905660c0c1748d171b510ba615981cb05e214043de897885870b0c49386d30d062a72161c5c3124e189c369862305860e0c219801107160ba45104433924e1b4c4be42e98d7e1a141e0815d023a18bc241889508650b0e49386d30c9216f431384310c16385c54685c304420b0c0088a21054a0e6c18185eb135a15d41128d76858719242de89270c4e10c43058e17124e1b4c54685c304420a944d6857505850a96493862708621b4c34280b9242e390c4a484151ce2095423985a90d7a2a8c68b8de4844319f45018649054a0f0c3418a010c6e1aac1748613044227fa174c649054a1a141e186830cfa280449382e90c6e1aac05c89630442184459289610b4a39c444a42e9817209b423a86291f5e0ba421e8e5500220e7c86246379402249c152867d07861eac35a87c304da11d419d862913d6466c30886368f571eac4f847c392ba1eae91080108d6b28043098637239627a231bc2a51402249c34183c30c9200448e389ed143a1aa411044ed8a02158479f85370f123b0c3be87931f0613b2152c92713ee0a944f98a010c221b4c50185cf15e2416434189fe854b280449380110d0a005c34186d31406264c4fc89ff13ee0a942eb87db16161e444fd86eb0ab612344af462f86760f04833821d06f5102e2c9840a89d3174c2744623808e013463885a50e650d7e1c78edf0d6908861108e8b0f8602e41af917104ba18da2d4c62320c90d7e2d4862f0bae08843d58e8b06be1f0c2138e7a8aef15842bb47d181f247b21a4c9c713f20d2453944839ce2117448a40a78b0e18f405384828f4b15943fb850e871323e456483888ebf3f9c1e442478486091c32a46b782a220f21d5c6b719aa0eac45440359ffa00d2292ca190a4a2a4209dcbb30275069e0dc8fa1034d1d2e66f8cff0316063c6108b531f42))) (q (ReplayFast.packedGroup 6 0x36cc5b48dd0838f108460841b591ca0c2a0d8c1c704be06c40da8b3d20762ee212fc94d20762e4a0e3cd5319062d740e3903b17b109765358585152109460c1817916b908ae15081790316306a110c22107720ed44da4221932a0eec50641a586d63e840d241ef8ad229a20cfc8270331036e0ac85450c3e10ac06d838b12ae067c4a8837d0762198432d86632321067e06d838b12f6255c31a8365045610ac0ac825112ee232425482210eb21e2c47a89cd0079036e06d85b7033e18d4264899e833f036c2db8261012a10ac30f854508860564448888d135618fc17682ef0c820afc4a88a5106da067c12f8747211a24ac3b181ef08a2137c25940db8a8a10ac0ac85230c3e25ec06d895684a3099431a842b02b21aac22a87470f76257a113c79b0b7e47a210fc6491d7500660ae8018817f0e6c67340b7844e1c7405b4085810a2ff42cc8bdc814b07ac0f280dd017d01465308a59014a0144369835d12d6004448f8a5b03fa1f120c4c26f22ca44fc128821e80a302940288629073a1afc15b855c814b01441ce8a590d4a1b5c8ba9177091a3eac52d83a7029e3714299820d014a299c30685650e363dcc906865d0f3e16c4340867f0ba62b62052c18915c9014652c8051014a09748e38a5b0da61b141818a6314ba0d4c29982c3123e159c14c42c384621a1452382d514ad0a6652d81fd123e07c469a425d8022296452d81fd12de271448f88f30ace0e440f882479aca1af46a540a580a22974052801103fa2964052824714b614ec4b789c5123e0e440a981f10e9d091e52d8a590a76296453386310aca3ac452c8a670c62053c2b282990f22097451a80a52136188429085ed048e174400885b90b761fb40fe821b225601ac8818c9908ba1af438482fe85331fdc361425d8c6208843d240a594b21b5c14c8a670736441c2998a5b014a053c17140a58aca18c41cd91070a661a041bd837f074e0974303860904ea38c436287f70ef21c943c88a350d8a18c44b7899f14ae184c16286eb2056196405285d1148e127433f8fef09290a660288a5c831306242998d210d022b5a0c4ca5b0aca0e6c35f8fbf0c4e0e9c51a878705863ae414c405194b601442d5896f14ce0e4c78087910da6298c53281890dd6471c2fc43938fb616ac3698a6314ca19ac74482818d0a295a028ca5b14b2014414085d30cfe297a140c5650c1a091c3df81ff0a1d091e31890430caa482c51a862712de291c178843113aa267a0c4c96f099e2712028c63114c61c4c2ec87f70f22410c51a86270886159430685a70c621a9c389866b0bb23fcc1c987f70fe6401c28085090a0e0f5c78087af0f223ad412385b10ca61a3c028849d095a16541ed87970312109c217846f0e9a1c5c45588b507e222f20c4c7b30a3a0a04266881d0e9905860b0818904390e562b2857f12490e1e008857886e712942b78ea0867f1e1c29a8fce86371a144a443099226159c2b88a2686031a1450a42c38a6e14f452d42b78586281415b82c3060200441e481fd15220c2426e81f10ece15345334301802224c2161c2b700220b0c488890b11fe0eb41c3870b029e2e8c22542c380220adc1e481fd15ee0b0c74c87f30e860c243978301170e28642a68766861300441e481fd0706147c79981f102de0eaa180c72f14250b0e4db89fd13d215cc1c3830f0d6d0ade15b8631073a004436b8f33243e14cc137861b0586296448f815305c734843408a56858700440fe82c314f2248c4e4857303e22fc2161c011098a0b8c33d8e4f05850b8e0088e4f11fd0b0e492890b0aca20fa15bc39d04de186c799801103fa2a444eb893114ce2a140f8856717e10ad60bf8d4a855f2ecc42c80fd034d0aa609e816a854333540bf8c2a85333eb4290842b146905960b2916084d31e443b1861108a2196404982eb1f6501360268d3d1a76163c6a0423983221af405842258c0e1b441bc42218a6e10ac2548880842b0f2c635411d8c523ecc5dd82e28033006408e41fb80321b7a009c019002506b600c85c680eb006403a418d803211020c4c019042905ae00c848e82cb006432f4157803218e2015c019005502162cb859517b5017e22d84590be1017649f8dac80b7016c444866680b7136c6414059927e36ba026c5fb0cca3732024c0491bde166c6f540498b2237a2023cd170f0900f6493801b8d06006a00ecd35081634ba00dc01d0da6006c0088047142228645108231044218a41cf8049132e0f0c01e916080933d5c5094047808e08844fa4047803a1b4c00d8011008e01241cf8ab702ae01342ef87ad1e8d013636983a9044a3e7c4c286cf1b25012611887b112d9011e00883c30c96011c1188340808f18a41cf8faf068200f6136913908ea10f42a3401d8da61f5c00dc01123960f048e3839b0fb245d4833808524261a144a48a4f133a0c0c4b682f10036281c50490031415006e17884c7044a2b1c56785611af50066157803d05d2224c1578877008e013400c8493003615a4433401b855e2524023804d0032124c4338019009a011c02484a505420ada00cc03d100a006402d80590406455200cc05900be12fc31186d500b20174399805f097e10c402681890032483c02d849d02ca20041848373008e126c41786230022006c00e8f7b205e1b5c22e8727207e17fc196869f224905963118431009a) (q (ReplayFast.packedGroup 6 0x101c6848d0709de0f3c835809680f708fc0678cbe806f081463b8339047e33740678129008224ec68580370802101c6848d0709de3d9201ccc7719ca0ce411f8b5119ba033c0948041005a000c01c8d0b1e620acc11a86ed0dba0ff480d4039840a08fc2068037816e11241598e7919d1000e5a88cdd019e31dc0948041005a11dc0018d090912342c6898abd02261a32019c00b020e002c078802f16a233740678fa100663f940054033957a344c63b8cdd0252343c2c884e51dda00da017c00b00722cb40178325024d00be01c80330bee00bc00581e101a62e6427d8039001600bc0f080ab01ea208401985f702722cb40cc84e5157a045437e86ef0116110c29582e912861b3c03d8579070e1fac05c8327018e1b54148848d06062352045c039001600bc0f080ab01ea208401985f70272066455e852b01a6139408a8b990e0a022c3c1813309ea142c51b8943012a1b3c36a884f091a0e1a069c0ab03322af428640338016051c0e3800b0072051c019813309de105c28840338072002c01781e10156208401984eb033100ce5cc872d01a611ac0198361181228da019c407006604ac07a8041165a035c11482010e0203a408b90f68267355c0bb8b968263433c3814097828e107201cc02f001603740a18c94805f002c859802f0072002c0858b43015603d423f81310bee04b40998821012e179c5b286fb0e1a168c5aa894303ee323406b82cd035a2e62099c24d028904c601c802f00161a5c0988325049a4252098c0390216002c055847f1d362354410813f06263f9204bc00b007200bc0858821022e02ac07a8b4308fe179c37d812b008212645cc80e1012e092c49e4097807200bc085800b01560104410812b01ea2d0c23f85e70e021bf4377811700f605dc37d84991732025c063802d066e235464682910eea110c0458d56812f038419383d30492323413f82950546431c04b848b1aaa110c25d4117847e090c06383d311a9044e20687010df61ba424c80d716c9042e085800a805f002c59680dd02861d1439a8313022600e401782cd1755044e59680dd205100be2d7802f0542060c5da8dd6820304046c74039801600e4085c1431cd504062ed8cb70672371a01cc0390016040485980aa8203042c0f2403980160404596832510420c9c063823f06263e845a180ab0072044a080c00b0202392408b81278d320d7208bcb4300220cd441041018202002a089c00b172205dc5818d508203050c06e873481d31a4469340d39aaa05dc5ca40c79a3a05dc5b640ab968205dc644402f805e2d0203cc425049d00e607a83370256226c2f3402f830632c2005c00b07de03742ea802f007231740ec807918ad00e6607817d168100be1f781fd07de175406e800b005e3c94131815f181e03d40d180110226211c18987030e7e00e427a80170b1e080c814902717860604732916f1f9602e4839403987de175406e800b005e3c94131815f181e03d40d181130e061cfc0088313108e40a4813850d03022f0c732848920e645ba017c3ef0baa002c06e817d1e4a098c5a0802f18ba068c0ec8011108e0c4c272810109aa3c6c20990290a1a0a845e1848920e500be005817d172e0fbc06e8f2504c6042c08b86fd0df231740ec8011108e13d4189846d1e36005c2c782032052409c5e182a107a21ed4839400b87de03745a88c1f005e07e40ea8c770016034a017cc1f16a20fbc09e814b18ee098c0fe800b826603f404983ef01ba002c0ca832102fa068c00890bf108e0c4c38184e50e7e040417c814903021b6c732835108e233a411f8ce519c20a6c8bf400b81fa024c1f7817d001603740178c57007231dc03cc3372052060201cc0fd0126002c2ea83ee805f0fbc0ec82ee80170b8c07e809307de05f4590823d001600e463b802f21c601e41319111026101e60be80fd01260fbc005823d007231dc03c817d01fa024c1f7800b047a00e463b8149032a0c843d48ce11642031c17187cf0e023f3412d8d148073075c01c407982fa0afa017c12702fa03f4049800b1642031c01f82e30dea1bfc3e7802f057e098a017c0fd01260fbc0ca832102fa00bc8888bc31e4a03a47fa916f0d460b0c8d78d14801703f404983ef047a2c840be81810016428463b80790dea02ac069cf2504c501e607e8093047a0fbc069801102fa060400590a118ee0ce46728b2100f2031c17180a905661bda069c09301fa3172055c17d06723394063803f05c6024c07e802f0dfe435c3e780d3015504c66148d1281570b1468a400b812603f41f780eb178603a40c08131047a2c8403c80c7007e0b8c0be802f03fa211c00881d7185231dc2af80ab00162fac37a8c330e72172c68a423d81fa024c59080c7007e0b8c1f7817d005e315c11e818102620cdc63b813d05f203a4075916f1786090c15e82fb09a21bd437381fd0956128c2538a4d204a16f217cc0fd0126080c1f7423d812603f462b82e3032a0c841f7817d2052024c1f78149018e03a4075830522de0c4c19182bd19c208f414186cb05f2096c59842ef87de03747c581f91cae04f40c08c7706720cdc672881f18ad0b8e07e809303463172162cc3309c2397a161c3ef048608f40c0901f19c10afe2728d1285432d045be8b51172204fc5c24039807201ac72b429982ae46c2132c01117a9097e6cc8c051986) (ReplayFast.packedGroup 6 0x5bc79986cd00aa0ebc0f8864d070a0e8c6af4043835a1a2436883cb05660b4432382dd05b2010c34086950d32048c09b81cb80aa1ab40f888e311f61c6446c413fa3d60ddc0b641358be214cc1358185027e10b42c78134838f0f247f3837701f205b6887816d0c1506b636886d6835700640f481e319ce17c407083471f9614cc80c8540830324dc08a86ad0a26104203ad0d921be01d20bbc0711ff21f02070c14f07820e9c673914501c204344a888c9111e0142070c3c10dae068c070868105d103861e086d719ce0c0c8a2801901c20576340811481c334d46d1818f03162dfc0708c44825304344a8852f016d00660fe801100323efc0e987e4803307f400c83c10dae07f400881d322ee0dfc13d90ed025218240ec8607092e451402883c1074e339c0f686810606005c3f5815d021a02dc4a884f9067d05766758da303062dfa00cc1fd002204a48a2837920ce45d40ae837b0032181c304844702eb08742ae83dd0531057e29d81590685053684f80bc829703e41964149a11246cc3c4414783e216ca0a2c5d90cd63a7431287d5041a1dc43bb833080cf2c2c03340c38aca030a09fc5910b3605e4686413999aa09443b3413584d6120466f41338822166c5c740d181a20a1446e413187160a3a082c105066100d63268034825726bc75e812b135226942b58687134104ae71889aa809f127402785930b1e30c2023c04700a904a60758d950005049e07c833104a60cb208cc2c117d20ae45f7411784f209bc0b0411588a629a42b28a7681a7095c3c64075865a0cc4129807502990156492891f01a6248402a891b0aaa24ac02a891b123e18442548765126219f4341892d20b224a2069c055123624ac2548611123e1a0449690590d0e24a202ac05523f61b5433e86d923f60156069868101a6247c49184c5124a14d422188030ffe24b4358866d0d0a24c41ca87f100aa0a947b4892f214e1dbc3e984d7063a3a741eb85d10de62382069c91f1246249429a8115124213e42b0892b01a624b418382d5123a1b5c10f8e0d0db21af4762830311ea36ca069c92b124a248c490856109f2131429a8117123a10c408c89310c62034c8f7870700aa0a941f2814f125e127424991971776085418188f502ee2dfa08cc117123a249449189210ac213e4262821f11e2184c369892f0ce61fbc29c853f0fd21d4c83e4117924a2484491853505a6014c49786d3126104564958925123e04544988631022e24842b582a71efe24bc3fb87f50c4e1c843a9877d1c8a0f9408c8923086a156c35f83830a9a0e6443088ff093a123422b88f101262eec14688f700a6447c48e4119924a2484498851b0a6a195c8f74117822a1a0413b4115923e1a1408a8925124213e44a491fb1246195c0b785611a210456492892109f2252449786730a961fbc16987e9123a1d4c7ee80fd022a0e340fe83a51bc20edc7018b6a822b24bc169891d0c1e244423a88f706be242a089c5630ced040633a836f0afa1f2206accc71b360ce46e940c9868e040436a4007826e032420d818f01aa2dec59f8b1f000e2dca085cce7040d04063678f6a81ef3d4c7a48abb00da2b0203cc46700f103d60d1874b034e05d415a40498092353c19e8d5281d303a45668561158903a62b4856315d9038688e910281bf03e42fa8616810b02144ed400d87063ccc00640d7893a125a069c4f90aca39140d5877b0be646da067c2c90605031e50f8c6f154903060e881fc817736446d582bb17ed02de0e58a70815f0eb438540ab8456150a01ad10f0069025e2b285ee812b15941b8408b8676249a03dc62703f501e60738460808341ec2114039882602ba01bc297157d00ce2ed8100805f1134327815114590036006838f07162632006c969072e28c2005c1430659000e814832c8003000438b903b0022123449340018002000c017800b021633740088b2d064a33c409a832719c208fc5a880cf0626068c0fb870f0e760ccc1aa4003805e002c00181e118ee01040008d13021633740088b2d064a33c409a832719c208fc5a880cf005a16442c98d0f1a161cb404486cf0a56341c68488a7079a13ac1ff8754800700bc0858cdd001600040088b2d064a33c409a832719c208fc5a880cf0626068c6818003069e1cec38781f71a2633742c881e51a1e03dc2784003866e42cc63b400180162c0c017800b1f4231dc5a88cdd165a00cc1898327064a338467880370002000c46a8283001a340c16b80c080070b3473c4001806e00bc0058b2d00660c94678832719c208fc1898cdd1f4231dc5a880011a1600e40018d0f00f233a406f82cd0176008439b4079847e033c0948041005a0a0c868800d0802103c6818d091a2a0b5c2778418807300bc000803700162cb4019832519e20c9c6708cdd1f4231dc0948041066e340c16b8039004200947e180ba807300bc6858cdd16a200b439b8f5f11aa34545988283081e0bf2000c037005e002c5968033064a33c41938ce1047e3e8463b80e11a2614b400083371a060b5c05d802104661a1c3418578800331dc68984891a1213ac070847716a233740678129000600046878405028e01e468a4037805e002c5968033064a33c41938ce106262d4466e8fa118ee04a40208ce5067200e4687803700f6342c2448d13157a34242758131023101ee03d83fd0802)))) (q (q (ReplayFast.packedGroup 6 0x388c2ad80ff000607f4045843b01ea02ac41586810006022c0fd8054815707f470191150efe45841e483af015503d6009800303fa03d4041c083105503d671191150f6d020e001808b014201544e5857313ad004e04586d70d02000c0fe808b0142004c5dd80ff1056020c492871f13ce16144f040ef9e460f240dd40839c46000c0fe85330a81004e00980030b9e07f421d804981ea125a009c76d0026000c04583cb1c4607f42ad843b0606260c090804901561ee41a640498c52000c04583cb03fa028421d83af20ce45d47348711110a20947a680f500b62832009c00301160f2c711855b0142004c1d78049010645d441289d68093000c0fe8347165206dc33740139c46000c0fe855b002602ac80a834c8027000c0fe806901de048404981fd009206c44924003800601a421d8013203214c2009c01101fe058c38f40039c46004407f868102c603dc045855b0876000c0d084c10de2220c20a8fc107aa0f1c58286b90916004c01282090209000e00880ff04021a0400b816301ee022c21d8ec70aae0f1c02482030286000c02442018d2e03fa0b1c6bd1c4503fe04586d681ef0d5c008408b88ee1b4c07b808b0037006c64e40f78d0a1b4c18385cf014207f407b888510ea358c1ae8d3d01fe15b433a40f78da619243428e230ab610ec100839b238e1a94791868302ee058c12a86f3043a00a407b857a824f03e4196812706623fe47709124840307f402a86d30d0a173c68b830707c608420c9c6d707361a5c0c941f7876626e20f4c6bf0c4e12e20d6c39b0359054e5268a470a9229220a6c3ad212e387c36340a1814207a436b40a183d20c4c008805503fa08040f880a1017a05344798d64829b1af429981e90626004402a8201014202f40f881fd1a960e440a6815312e629fc15b8631147212a48978fea82a70c4c0f482010142004402a81f103fa02f40f08153028e014484d8bf0829b004402a8a85154a26043ee82b7148902f62b3857315090286189801100aa08040f880a10d0207a4189801100aa07ec0f4831300220f240fe80551aa602f457b81f681430c4c10081e90d02004402a81fb040a02840a681fd055e2cdc64c91591c8e17c2050c0110d7a02846778f750c3502862ad81fd01422cda102c01103fa18a490f839d04de156c30d8b371e46405488a816702da391c07a42018626004402a81e915222a2c3538631040208141c88975243e0adc2998a5b0cf61a040fd8a6b09861b0c3fa875310fe0f5c1b385dd041a2a22102c681040a296c0f48a9115120c4c008805503f63b543fa8a6b0d4e19ec261820d9fa227f2102c1e915162a4431883130022015434081fb14d61b0c3fa8a5b0986081418689fc840b1cc454886a71eb608342c08a87226a3a52100ca910c620c4c00880550a3e2864187908083f709742b6857314ed07de189801103fa01540f48a9103e22fc453341e98da607a402a81f701e60c4c54681f103fa0d743c080bd186a309c2b680fe83ef13f40f481fd00aa03cc18981f70ace1b4c0f88153028e426c3c08c3483ef1b4c54041e986260042079c313002203ca045c08b046103ce34480f30b9d069628080b68123291c52b809114b903ce02a868906260d740fd81e90ada07dc0f88689062647e407980ff8d0a0d22079c1fd06260a1c1c18ec5034a426c61384a1062a03fc5dd820701e600544cf41fb83d215b48fc868903f31a1410841e983e207f418981e903e207f4344835d12d635020fbc54f0a7615342998a591e1628d20f4c31301fe1b6c61a8fe51ac507860b7865719bd075635c86bd221e352c3ef8317186906260ea8a79142e07844b98629073a004408c8019124607dc542835d0f9207a40d285710312087c52541f78022248c1ce8019023229e42b981e986ba1f246a041e194f62a043e481e1041e186434986db14b107867b08a7e83ab0d941ae87c9002204640fe816f0cae33420d6c01100a906ae85987a28303036c50f417f8c6618c452a411f8022426c2f18681033e0ba41c3813a823301540f88a78804f175433c8493023204f4013811e823313cc249410b9bb2074c6a540d18376015205dc1010ab2016608c80ba808300f4528400180022f7a018c17f1869002601f80310dca1b9c38a86f50012084a01cc0591a69001e07a86070be21af4369800701a20de40ef837e800f42cc369868901ea004418981a30c0e17c435e86b903d2078c855804d000e451467380e106563d1c08582170d0206ac74380cd031619142498041007208ec2048180831704dc02681330fd636cc6028d9916d2330a003c5f101ea07a436986050d72062c00382c9078d062e3028c36800f03d40f486d3000e0b641e3400781ea078c85586d3026e068c2f886bd223a1a04099800701023ccc80a4133819a2c8c09940d1831603e434480f500220c4c30285f10d7a09ac35c81df03b601241118f330aae42ac40b8681018e0acc8f182cb009a04dc46f8b23173603446d7418b81ea17c435e804f031642cc0f282dd078d062e2f886bd009e310c07a404f84d60fb4027818b02fe336c2c78cde81eb03d40d683c5009106b62f886bd01ea06b409a903b074e06a402a40f583aa17c435e805503c201240218f23026a40ec1e580f50c9a08b20f0c6070be21af41d3837883ab17c435e8224835b010c02485f10d7a) (q (ReplayFast.packedGroup 6 0x4402685670ac225140798902809b0c1c6b14049811607f460480030142272404189c70ac2078200dc0451812000c2e7801b03da07f4008848d0a66006468b8049009a29a452c8a8114f6130c0a28a7e809b05640268a570aee158479d404d800647248e081150ac200f453840498006286c5098a21142a285c0338a1e8037173c6048d1700b2012436b80f3009a1a942e7848d0a6630240f880550006323c33b821105aa006a024c05901e6013460483070b9e0184032836500910196001816f0cae336a030c05901e6013460483070b9e01140018d63022a1a940308477007a3272030cc09000604540748091008238f40f74049891a30240018d630af21a940b78309030a10c404c82b11776012202cc0650006173c030809b06ca1a948ba917700b20e9c0a78a811ee62a9a04dc6d7091a027c60483070b9e000c550809b02de00f425280a71ac6378c703818f08ca2e7a04dcaa1091a027c60483070b9e061404c82b10136013c07e90b30156015481d81a6815700f423b81c2814f15a42b18aee813f173c6048d1680b3173c604800315de28a4352801315f10116022805900cb02844e94059808a03cc026c011011607f460480030b9e0c1c43a8d630af2013410f835d020234f2026c011011607f4604800302de015466d856d02b5011636b848d073e18a47cf8219229e0964341841e8027000c1ce8f6b00a2138c02b400d891a1574001c04d008a0034009801100b2000c51b86270ab63ccc2468f7b070602cc4b84003814e0114001800d00b22924252804d0d822c8c318854f0c2210a452b850f0fee1d8c4408f6314d9016602686c117c50116006804d0d822f8c538400d809a01640558065013e0114006863d12f6287c5bc8a008157019402c8045014e013475387f70ec625ec7688a3e80cb016402280a7009a004c008848d0ab629842fe8a3e80b301140018a50808b011479980b5009a029c00981a3000606b450880c914250116270804d000603bc05384a5016a01342b5850f0ff21b843fb87910ed21d8c31886a700b210a42a780ab1da21524032844f1d06410c44081f503e601141f3872b1c82115452e40598026004402c8a0e816b0134053856b0a1e1fcc3a187f70ec602d406f8c4901ea3b444f940f5809a029c2b5850f0fe61d0c06f8003189227d206fc0b509c2013400180df01df054c51940df816a000c1c2804d014e15ac28787f90dc21fdc3c88763197a21848fe85a1146a21a4436850309fe07d43088e8320863edc71d872b031e0c4205ac0b501de037c2ad8003091a25b2077c0df1e660e0c02680a70ad6000c0a689f481bf156c06f80a7009a02d424680c912dd037e0538f33070601342b5814d13ee03262a68052816b004400940ab8a9e38da053c5cf00261a0400b40838142272a026c013009a1f64041409f81ee004a041c04d152101d60a190b322762102038c0630a661af487891d080c702d46d8858b1b6501661ab8012809b47ec02686d30006004c8e58c9d0b8a0d0402c8a630d061f5c2eb863b0501016634180132396171400183410852153c64e86330c220e143eb905909d22a5c44087991cee07e2026ca450006004c0088a67154a01343408af2809b18440bf854f14aa127c5918a770ea213e454c804d13023e7c2e88722809b13e40aa4013800601548fd804d00260e8c1c284b903fa07c46af40138006004c02a91fb009a2a4452d80590a66293431e8a3b085202844e583851516018c4ba8629073e1cf405387f704d22692031c003002601548fd804d1522296c02c8533149a28ec71c8c5f0eb901665268587147602844e5848d151625d471887f70ec619c2026c6d300b2173c6068d17060e013202cc5cf00aa000c1d1856d0ae21a14524404d83fa3e2402a4047874e33bc33e8efe8053020c47e401380263bfc009800300e23ccc0148685011607f436985cf09720c1c1ae804d06de324c4b58349094a018c59a402983fa01c436980031e6612e43429055070a173c02a81f11abe07c40e48c848027000c03883a71e4607f400986d31d8a173c7a4802902ee1a1403a8046805333bc791816720ce06340fe83651ed614cc0018f3309721d6c59b82ff11be0b9a009c0710dae027c01480590026015202cc68900e23c8c1d381fd00063ccc25c868106f237147a5917520aa1a5c33f86950d32203c7b68207060604dc0028059039500a6038809f00063ccc79183a70dae07f425c83f500521a041bc8dc51e9645d482a86970d323db4103830312a236b409b83890265027e1d389251e960882023c123008d01c603886bd0a5101c603883a7013e3d1429385cf03fa1f3436b85f10d0a0c1a04fc0711dfe1a1435e87cd03fa173c4a485f081170284442408383ee00a2038c6d31dfe0e6c3698055002600a605089d680270ee4007c0a1136d000e71186bd01161b5c00990b3000607f404580a1001e221484d8109020e421403780250cfe3f9c11783c900b626da007ce230006004c041843b2032260c2ad8069202a027c378800f21d601c48358029043a1a54379409f8c52032406f4083802642cc00181fd011603bc02a4013802603fc041869b0659020e00181fd010603fc00180131c46156c5dd80ab02d20ac404f849309de391a055ce2300062eec21f80ab003e0ac434081be81571abc3db40138026) (ReplayFast.packedGroup 6 0xc63c80310d7a047a018c015002207f400d8c7901162cb429980470ebe04e200fc01f0da6007c00585e10036005400881fd00061a041c3810915a9007e00583031d9e1b5c00d8015002207f4045800b00063b240b883a11a9609942cf8e49037a19d200dc015002207f4005800302de006c36985cf003e0c0c2f08ecf1d8a040c34286bd166e234c18f8348803f006c00886d30b9e000c3f6816f03fa022c00f82750c960efc7628e9105c21a1434183830d7608bc0398ecb1e560aaa00fc00b00b2006c00886d30b9e07f411c8011002a07f484d8b2880371b5c00880030fda00540fe808b0016007c081868100de17841c3821b1a6a2d9c68f82830035007e0018011002a07f459b86810af1005600881fd0116002c0018717003e1fb4757875b22b2446c881887b1272110c066806d00d6121410d847d002a1b5c34c86810d2a04bc4a3838720d62f846af8d6716ee356423d8f9c802b002c00f910300221d6c0fe86d30b9e005436690d900bd0056005801f220601ac00880030fda1b4c1b1804922b22dac10d893910f6446c38b81fd01160dd413a820b06ee0c5405d805b002a263a00fc03100161c5c00881fd060a396400f8f4f00b900c602586d7002200c402780690242002c38b81fd00bb06e402a404f8016028c72c86271ff9012e025804900161b4c764805700b2013a02bc01103fa022c00580568063012c0058717002207f404580310da6192c36881a900af19d43378d2a8063012c0058717002207f4045800300ae017416c864d045a337c0308533048e178c0184061802207f404582af10b23e84208405d80220f2a02cc0a12411015e30383810091012e024800b0e2e00440fe808b00060c0c2f0800d207a458c83480e500962c64313801f086e3ff412b8259023600d40678ecb0c8e3a540e2805b045a28044868d668093004402440538cae334a027c00b0e2e00440fe808b000634d45e988e3038224e4667404d80061f4201cc00b22b2440c86c85f0805305640af8cfe803b14ec14540198736006200dc00b01422562009c09512bd003e00e80390b220172006d1230017003c00d8c090006013c009800b001e013402a80111f56013c90f853304de006c3148003001a27ec5428a7f14f63dfc3fb87af208229f42ae80511cce014c525400d8016003c0268055002245d41d38fab0052013c006921f0a66053c00d90891ee61e2c5028aa515321ebc820867f153d002e007804d00aa00448ba83a7243e14cc0058029029e006c6048003135e268c7b989a0809b0134001801b1812013c007801394d2004c53b404d800630240d1804f03e2003c1ce8019009a00a408889fb009e003c00184cb1e7a13e4028404f801e487c299800b0052053c00d8c0900060ba454889a514f21874535404d803630240018579022a005a007c01b00163024014800f142a053c4d08a770fc227e2007c01b0016000c014814f001e01344d18a850fc227ea026c00f008b000c50b4037800627ea007c045091a14cc014814f1812000c0b780170996002c00d85570e362814014814f008a123429984cb1812000c0b780170e36422475c87f90016006c095878f1dc600a40a7801b0f762892005c00b0d320032005c04d001600a400d8c09000600dc1ad800f009e03ec0b287eb002202fc8cc906d1055013e0078011001e002c01b804d0052000c05f814b0445003e01b804d001600a400d8c09000605bc2bc917515ce022c6a08c8b1aa60cdc00740378c52003402686bf001609b4014801b0d1230240018293009e15e445d803702da071c078832d0cfe022c72a8d291a8222746458d4b023a0ce40ea90fd1066384c14e88ce806f3024014804d0006013c45d8629001a1afc149800b05661a2413f82d10bfe0b7401b887b014201540668bb705ee238a027c629001a013435f8293001600a400d8c090006068c00b81df03ba013c168864d0bfe0b6401b86970315013e0148003077a18a4006804d23da03e438f8010809b0e741cf8045800600a4008816e8017002c1cf874080171d04001802903fa074c1ad80c120f209b400585cc80530034314802903fa409c83c8011073e0114026804f0017002c14f404f8c520034014902720f207f4008839f008a01347d990af065901361ac866902d63eca022c00d0d3200a40fe8011073e0cb401481430406037431481fd00220e7c16390af055a09c455c85ff1b2a015c00d8c09092e0f1c83680a4805f41e4813807503f900a6050801b1812000c02283870022022c017839d009a00a46a9402f805e03f4001801b1812011400883870116337c6a5818316ce40ec0d38925120a240c4838241056e2402026c011003641fa017c003003630240228011070e00ba022c04500363024314848d073e45dc026805918f20f1c1e48293002e013c01bc6290c86193401b4059809a45dc1cf848d0036302431483c7079241b413682931c66078c156821705ba116c167404d873e12340228c09009a41b482a8c79002e079c03f82b1009d01360f280d0808b1a5c006402f8116216461a8cdf0d7a0ad200dc6d3001b006c00680110092006c001846280373024001804500360e7c1ce801103fa022c0b785cf009a00bc66f8589228500be0088003005e03cc280815b120501360088003009a06244de89df120a05442b68cde809b))) (q (ReplayFast.packedGroup 6 0x102006c6bb0d9a0132004c003000205bc00580090dae173c118800f060617840068ac30c961a1428b801b030e066c07c807b0709006e00085330d7201342a0400f800600040b786d70012003c5a58b290d7203e402686d12166088a007c003000205bc00586d70462173c0048f1f0022003c31386bf0a6632743428949002a192c8f6804d0d06150422e8126802b002c001810d0aea02dc16a8318801f000c000816f0dae173c004800f0026002c11884b900062abc135838521be0bfa007c6d70d0a000c000816f00161b5c11884b90b9e2abc0048949039a192c007817301f21502007c3c305c900260018011001602048818ff50659000600580090606005436b864b0002039402740018012000400a85cf001e00340058011216e034c00d40158d2e002400086d3002a002c00886990656034c81e801ba2a204d200ac6810002000c00b82e90e5215e43a5400f8022002c16d83291631000600085cf0d7a1b4c3408003002e0ba42bc813a80030004005800900221af41f780e503690006004800f0da6002c181864b00220c9400a8fa10d7a1aec04e87fd0332003400585f1026e18ac76d915120e616242c88431049611dc5b28cdd000232240678033179d003e00486d70d7a002c340800d0606000c35d869720da17c4719907301da067c01a8e588013002400786d700361af434b80b10012006c35e915d001600a446a401b8012002c2578445003600a638b90b310ca078c492401b8012003c36b800302ba254a007c009003612bc18d86d30b9e002c0588e03001d006e36982390b9d004e0058a1f071625ea004c0130012002c38b8003143e325c53f8a8b0a76006c66e908d0bd22a2c0018a7f001625ec1c5809700522a9200dca8b000629fc29d8a1f001625ec1c58261111a224464b87171c06236c00d89ab030200c4176846914c21af467c8bc919a633dc0f982bd080e1dcc258401b801625ec1c582b3111a224454586bd19f2334c1f4908d03e61c64680869d084a1b5c0f1868502810026004804702b2002c009803f1c0614cc00d80030cae1c5c0248a1900ca28942b28631074e1b240618a0f142612f4030404980164622023c00b0026002400d80030cae1c5c50b80530016000c3b5804712e500fe004801b0006195c00980570016004c38b80030012195c00d80550da6007c0ac8965144a184c01f8abf224e039c3268647205a21c45088a1d07be2b441b9403f8006002432b801f0016004c38b801b00aa1b4c0ac8a250aca259417a82f310a2213429d82b31aca1a240bc81f3007e1bd426c8697010900fe00883130e761b9c1aa84ab1b9627bc1928ddc8037002c001810d02b21f1c4b240098016004c38b801b0346016c024801f0a762f3466e80cb03e6002402e8957132e20b4179803f1a16164c689403f8c26002c38b8bcd007e337424e8abf01ce420c3168e591a0e012c03b874701521e4437a90ad0ca5002666e81f300161c5c5e680cb0022068c18982b300aa016455f912701ce420c32684bf1a0e21c472d83fd00f2345467082450b5a002202ccb311a161a741ec404980b6004c00d800b0e2e14cc701801f0d7a017c033805900921a141c5894907d233e202cc2b30d7a068c02c85e9012d016646d800b1302227c451805880cf14cc00f80650dae289408786811429019600586d304621a145108a1105aa2852030d2171421017e00f88db0346002c02e8957132e20b4418805985e60e2c02c405d803e002c00182f112ca01244c08afd044d016e009801b0016000c086805780ae285a02cccd319f22f240f984a509563e4a02bc00b00061dac4b9871700aa1b4c023405580a61b5a00dc00b0006015c00d810d14f21dac08c8cd30d7a01543258191157e0aaa02ac055000602f4157401b80aa002c00d800b03e214ec2b38cdd0d7a334c1c5896f098a1f2c7dd897d0da6260202bc0550126000c50c8a17170e14ec2b387dd19ba283c2348a1319ae40348e0878f09aa0672029c3c303cd012e0ac800b0e2e3de41d381b303ce0152023c047150900c60058003021a036c3d340158d0a0f0c5d74013802a002c001801f006225944b9804900262602024c00b000625cc4bd86d3046225f44b68e3d12dd00c600a801f0016000c01886d3046201245108a1f142e284429d82d506010126369838b009200a600582310052158c0204049801608c40018a8114961a144a48a690ad214040bd82888063002c0018031142e2a1453f876b008f47dc4fd4031808e0e2c01840478dae007c63c8a1f0c260bc44cb8681144a287c2b2850f0fee1e4429d8a1520da40ac7e481e51422109c804864d008e19444308a12808f18c406b865280630564130801f18f200c450287a10e923ae44e681ab14a900c62b28028803f002c00187d912ea28645458a7915220e2c0ac80af13f900560058003002a2e1c08c805503e2006e4ba838b09fa149200ac0030cae00445a2801500360a0c666832718f1006e00a80030cae1af466e800b0006006c29d89728037002c4ba40158016000c32b8b4519a60a144ba828500aa00540018657028d005600580030ed6259a008c00b0006004404581fd003600540b883a100a5005600a8e490062007c00d801103fa002c36b8ec906ba015c02c888a802b006c00a801103fa31e2018c6d30036005400881fd0016) (q (ReplayFast.packedGroup 6 0x441cd80071d8a0c0c3138f7b000a000c13c827b043a00340078b2901f240643ef802b0462278c0ba400f800209e4008839b0016002410e800d000e1b4c2e78c091a2e002c00080110736001c762830300124564881911d18121b4c18385cf000a34c41b48d9e801b00240a7801100020e6c00386d30b9e3b1460486271ef614cc0018051001602dc08681490ae9002600880010736001c367837a800f004400086271ef60e6c00586d70d2e1a6434a832b0012003413a827b001e001c72c84690051003e000800d04f600441cd86d70d2a1c7c00180f9022e1f7a006c009002200041cd86d70d2a1c7c34b8c090c4e3dec299800300a20014005837906fe0e9c10e80f902c21bcc0ab813f079611744ea804315d6154a004c01100020e6c0058003227e419c0709038800f002c1818c0900060004008839b00a200142578185016e13e4464400580220064000c001181a1a04000c00120f2409c0048005027a073c0b5906d0025001600280070002003436990790016411c2ab80150182003c16f4015801200140009079204e07f400581eb10821c5c0a18012801f0004006907900063c7c33f822e801300140038001001a1b4c00490790016411c0fe91e70aad0016000800d0da6002481381fd03b200141e3864d0cfe117a002c00103fa07640e981d7001a1b4c00b8009034641e40059047204e000c3f5800f0286080c0b580c510d640dc33f8025078e0fe411782b3000a00545568b9e802b000483c800d0da6000c3f59027001e21ac33f9037004a08bc00a81fd03b2074c0eb81a320f2002c82380111a22097c0c183251bc5005600090790016411c0fe81a30012075c0e981d9001a1b4c00187eb204e003c0a1816b04060314435867f07f240dc012822f078e0acc0028aad002d00160028daf198230045cd807d1c0e37f46cb802d0dea04b42018236801f000483c902703fa074c009816b024a038c814800b21da0084007800d0da6000c3f581d903ae00240d190471cde00546d78c0101962e3a00ac00120f2002c82381fd0346075c0ec800d0da6000c3f581d30026099c071902921da00840078e6f04be000400581fd03a6004c8768021001e41e40068003004639bc8138fdb0c4e038c70b83f302d6049481482670da61fac0ec81d7002e00248238595002a018c13e8d13180e331c06a80d90ead0056000801103fa074c00980e320521af419640138002003436980030fd607f400b8009204e318c4358aad1a22319c0be8b9e800f000400686d303fa41e4005902703da000c00387eb0026005462c801b220a24cc5c981950d7a042a00dc1eb0552327a00ac02f0001004e0fe800b0e2e03740e890b1193d001e000800d0da607f400b800920f2002c82390270006009c8f380071b56043429d8129029e07ac42087170286327a007c0e3009d00360068001204e408483c800b208e07f400886d7001e00540098aa10036192c1e182730d062c3c38b81d10406050c90886bd108d006e00081fd002e41e400590470006006c038810d003a02da00dc00103fa005c00490790016411c70381a51b5d005600686d7001e00040fe8017001241e40059047000600f42528daf0036005429d810c8037002400090790016411c0fe864b078609cc3418b0f0e2e0744101814318c5003e00081fd002e000c074803d0ac607ba006c00103fa002c11886d680130004005902703fa306411886d70d020004075902903fa002c8138c190462365424e81ed0022005c0038009006e14ec2d08795065a0e0c14789e88013002400081fd0016409c60c8231000e000c00680450ed605344b9400d801200040fe800b204e30641188007002e12740f6853b0b421e4c37081ff0f0e143c0634009800207f40059027183208c40038017093a07b45128003150a002c29d85a10f2a04c44c04007800207f40068016800300243698001000e003c00486970be1000600780030002002c8ac801b2126007a00dc031000e003c001800b0606006c487401f8022001c018800b00024564001816f0066007c48788e522a100ce0059159000602e40ed8089069624ec01c401f85d6001c018800b000245643b086bb000600ec78f816f003e07740d7808d006a396c2e6401f801600048ac8031000e16d41758c8d003e0024001803b1e3e05bc5ad80331cb640c41178b5b0b6a068c0018c3916d2234c1a586a1007313d43f5403380660acc0038031001600048ac87610d760024001816f034600ec23b864d096a02b48f6906b0dea03c434b81970dfe14541a240338022001c018800b000245643b086bb003e0024001816f034612e476d80b90c9a243c2da91ed01f61a645ad88d3065e2da472a8c3880630004018804d0c4e00cc3789018806700040188033000603e40b98087011e125a019c007000200c402686bb0c4e000c04081e9070a066a018c001000e003c0048697006217c44f190188063001c00486970c5a003c0018001029e002c32683030d0202c44a8810d016e14ec8f740078062000435c804d0012004485586bd000603e4865800f1e3e002c34a832b0aba4064037912508ba001a018c0090d7a1c7c008402980d6449200fc67f0011006e59b89510aca0432007c0030002007c0b7400d80060452004c6d700121af40048001000605bc2e78039001608c4006834b0226) (ReplayFast.packedGroup 1 0x124e001c00280110002000c004855d0dae1a040c940098022000400380032169001e00880010736001c00486cf06f10026004800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23086 : (runProg 6 (evenMask 217) (s23086,get4 s23086 0) p23086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h106 h111 h112 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s23086 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4070 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1825 4),(R Z7024 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z7825,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1077,(R (R Z5629 u32 32) u96 96),Z1077,Z1077⟩,⟨Z1998,Z7192,Z1998,Z1998⟩,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z464,Z4940,Z464,Z464⟩,⟨(R Z1229 u96 96),(R (R Z5849 u112 112) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2248,Z7360,Z2248,Z2248⟩,Z3427⟩,⟨⟨(R u14 Z659 14),(R (R Z5126 u32 32) u96 96),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6829,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2418,Z7582,Z2418,Z2418⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4171,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5518 u32 32) u96 96),Z917,Z917⟩,⟨(R u68 Z1862 68),(R Z7065 u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2784 117)⟩,⟨⟨(R Z279 u78 78),(R (R Z4466 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1118,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1118,Z1118⟩,⟨Z2033,Z7238,Z2033,Z2033⟩,(R u128 Z3097 128)⟩,⟨⟨(R Z544 u91 91),(R (R Z4982 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1313,Z6727,Z1313,Z1313⟩,⟨Z2319,Z7412,Z2319,Z2319⟩,Z3531⟩,⟨⟨(R u14 Z678 14),(R (R Z5238 u32 32) u96 96),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6876,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2478 u64 64),Z7648,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4314 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5595 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),Z7113,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2822 53)⟩,⟨⟨Z332,(R (R Z4576 u106 106) u120 120),Z332,Z332⟩,⟨Z1146,Z5717,Z1146,Z1146⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7280 u111 111),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3211⟩,⟨⟨(R u68 Z581 68),(R Z5022 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1363 u59 59),Z6760,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u14 Z2355 14),(R Z7441 u111 111),(R u14 Z2355 14),(R u14 Z2355 14)⟩,Z3589⟩,⟨⟨Z720,(R (R Z5340 u32 32) u96 96),Z720,Z720⟩,⟨Z1595,(R Z6914 u111 111),Z1595,Z1595⟩,⟨(R (R Z2611 u113 113) u122 122),Z7693,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4422 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,Z7159,Z1963,Z1963⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z367 68),Z4698,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1177,(R (R Z5772 u106 106) u112 112),Z1177,Z1177⟩,⟨Z2189,Z7316,Z2189,Z2189⟩,Z3337⟩,⟨⟨Z639,(R Z5090 u91 91),Z639,Z639⟩,⟨(R (R Z1445 u91 91) u96 96),Z6787,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2402,Z7479,Z2402,Z2402⟩,Z3674⟩,⟨⟨Z748,(R Z5383 u112 112),Z748,Z748⟩,⟨(R Z1760 u106 106),(R Z6943 u111 111),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2714 u120 120),Z7759,(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4084 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5456 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),(R Z7034 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z7835,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4450 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1097,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1097,Z1097⟩,⟨Z2010,Z7198,Z2010,Z2010⟩,Z3052⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4951,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6473,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2261,Z7379,Z2261,Z2261⟩,Z3458⟩,⟨⟨(R u14 Z663 14),Z5171,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1507,Z6842,Z1507,Z1507⟩,⟨Z2455,Z7592,Z2455,Z2455⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4194 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z5556,Z956,Z956⟩,⟨(R u53 Z1874 53),Z7072,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2788 117)⟩,⟨⟨Z302,Z4506,Z302,Z302⟩,⟨Z1124,(R (R Z5652 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2044,(R Z7245 u111 111),Z2044,Z2044⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z4986 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1335 u89 89),Z6736,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R Z7420 u111 111),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3547⟩,⟨⟨Z708,(R (R Z5242 u32 32) u96 96),Z708,Z708⟩,⟨Z1564,Z6886,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7655,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4355 u91 91) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5599 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,Z7119,Z1942,Z1942⟩,(R u117 Z2846 117)⟩,⟨⟨(R u4 Z339 4),Z4610,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1157,Z5724,Z1157,Z1157⟩,⟨(R u57 Z2093 57),Z7288,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z589 68),(R Z5029 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1398,Z6768,Z1398,Z1398⟩,⟨Z2359,Z7449,Z2359,Z2359⟩,Z3595⟩,⟨⟨Z724,(R (R Z5344 u32 32) u96 96),Z724,Z724⟩,⟨(R (R Z1602 u91 91) u96 96),Z6922,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2639 u59 59),Z7718,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),(R (R Z5617 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,(R Z7167 u111 111),Z1968,Z1968⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z377 68),(R Z4719 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1181,(R Z5788 u106 106),Z1181,Z1181⟩,⟨Z2202,Z7339,Z2202,Z2202⟩,Z3355⟩,⟨⟨Z645,(R Z5111 u120 120),Z645,Z645⟩,⟨Z1469,Z6794,Z1469,Z1469⟩,⟨Z2406,Z7502,Z2406,Z2406⟩,Z3684⟩,⟨⟨(R Z756 u111 111),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1777,(R Z6968 u111 111),Z1777,Z1777⟩,⟨(R u53 Z2721 53),Z7782,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,(R (R Z5510 u32 32) u96 96),Z885,Z885⟩,⟨(R u4 Z1838 4),(R Z7050 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2756 53)⟩,⟨⟨Z225,(R (R (R Z4455 u32 32) u96 96) u120 120),Z225,Z225⟩,⟨Z1102,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1102,Z1102⟩,⟨(R Z2024 u111 111),Z7217,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R (R Z3075 u59 59) u64 64)⟩,⟨⟨Z512,(R (R Z4966 u32 32) u96 96),Z512,Z512⟩,⟨(R u57 Z1248 57),(R Z6521 u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7389 u111 111),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3489⟩,⟨⟨(R u14 Z667 14),(R (R Z5195 u32 32) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u14 Z1517 14),Z6852,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2461,(R Z7602 u111 111),Z2461,Z2461⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4203 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u91 91),(R Z5582 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1900 117),Z7077,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2808 53)⟩,⟨⟨Z316,(R Z4539 u120 120),Z316,Z316⟩,⟨Z1128,(R Z5669 u106 106),Z1128,Z1128⟩,⟨Z2053,Z7253,Z2053,Z2053⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z4990 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1339 u89 89) u122 122),Z6741,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z7429,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3566⟩,⟨⟨Z712,(R (R Z5294 u112 112) u120 120),Z712,Z712⟩,⟨Z1568,Z6902,Z1568,Z1568⟩,⟨Z2582,Z7678,Z2582,Z2582⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4371 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1948,Z7132,Z1948,Z1948⟩,Z2878⟩,⟨⟨(R u4 Z346 4),(R Z4662 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1164,Z5731,Z1164,Z1164⟩,⟨Z2145,Z7296,Z2145,Z2145⟩,(R u128 Z3246 128)⟩,⟨⟨(R u14 Z602 14),(R Z5043 u120 120),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1418,Z6775,Z1418,Z1418⟩,⟨(R u14 Z2364 14),Z7457,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3633⟩,⟨⟨Z733,(R (R (R Z5348 u32 32) u96 96) u120 120),Z733,Z733⟩,⟨(R u65 Z1692 65),Z6933,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z7724 u111 111),Z2666,Z2666⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4433 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1974,Z7177,Z1974,Z1974⟩,(R u57 Z2951 57)⟩,⟨⟨Z387,(R (R Z4908 u32 32) u96 96),Z387,Z387⟩,⟨Z1186,Z5795,Z1186,Z1186⟩,⟨(R u123 Z2225 123),Z7349,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3382⟩,⟨⟨(R Z649 u78 78),(R (R Z5118 u32 32) u96 96),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1473,Z6809,Z1473,Z1473⟩,⟨Z2410,Z7540,Z2410,Z2410⟩,Z3708⟩,⟨⟨(R u14 Z762 14),(R Z5428 u91 91),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1808,(R Z6989 u111 111),Z1808,Z1808⟩,⟨(R u53 Z2726 53),(R Z7791 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4138 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,(R (R (R Z5514 u32 32) u96 96) u112 112),Z908,Z908⟩,⟨(R u68 Z1854 68),Z7058,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2760 53)⟩,⟨⟨Z264,(R (R Z4461 u32 32) u96 96),Z264,Z264⟩,⟨Z1110,(R (R Z5642 u32 32) u96 96),Z1110,Z1110⟩,⟨(R Z2028 u111 111),(R Z7224 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u128 (R u123 Z3085 123) 128)⟩,⟨⟨Z518,Z4976,Z518,Z518⟩,⟨Z1302,Z6673,Z1302,Z1302⟩,⟨(R (R Z2294 u106 106) u112 112),Z7400,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3501⟩,⟨⟨(R u14 Z671 14),(R Z5228 u112 112),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1531,Z6870,Z1531,Z1531⟩,⟨Z2469,(R Z7624 u111 111),Z2469,Z2469⟩,Z3761⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4242,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5590 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),Z7103,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2818 53)⟩,⟨⟨Z327,(R (R Z4562 u106 106) u112 112),Z327,Z327⟩,⟨Z1134,Z5693,Z1134,Z1134⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7262 u111 111),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u4 Z566 4),(R Z5005 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,Z6751,Z1349,Z1349⟩,⟨Z2351,Z7435,Z2351,Z2351⟩,Z3582⟩,⟨⟨Z716,(R (R Z5327 u32 32) u96 96),Z716,Z716⟩,⟨Z1572,Z6908,Z1572,Z1572⟩,⟨(R (R Z2607 u113 113) u122 122),Z7683,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4407 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R Z7142 u111 111),Z1954,Z1954⟩,(R Z2883 u64 64)⟩,⟨⟨(R u4 Z353 4),(R Z4679 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1173,(R Z5756 u106 106),Z1173,Z1173⟩,⟨Z2158,Z7301,Z2158,Z2158⟩,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u14 Z609 14),(R (R Z5075 u32 32) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1436,Z6782,Z1436,Z1436⟩,⟨(R u14 Z2368 14),(R Z7471 u111 111),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3647⟩,⟨⟨Z739,(R Z5373 u106 106),Z739,Z739⟩,⟨Z1729,Z6937,Z1729,Z1729⟩,⟨Z2677,(R Z7738 u111 111),Z2677,Z2677⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4437 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,(R Z7185 u111 111),Z1982,Z1982⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z418 65),(R Z4933 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,Z5815,Z1205,Z1205⟩,⟨Z2243,Z7356,Z2243,Z2243⟩,Z3413⟩,⟨⟨(R u14 Z655 14),(R (R Z5122 u32 32) u96 96),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R Z1495 u89 89) u125 125),Z6820,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2414,Z7573,Z2414,Z2414⟩,Z3715⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5434 u32 32) u91 91) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1816,Z7018,Z1816,Z1816⟩,⟨(R u53 Z2732 53),Z7810,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4071 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z5440 u32 32) u91 91) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1827 4),Z7027,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R Z7827 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4446 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,(R (R Z5630 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2001,Z7193,Z2001,Z2001⟩,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z487 u78 78),Z4943,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5852 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2249,Z7366,Z2249,Z2249⟩,Z3428⟩,⟨⟨(R u14 Z660 14),Z5157,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1500,Z6834,Z1500,Z1500⟩,⟨Z2419,Z7584,Z2419,Z2419⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4175 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R Z5519 u32 32) u96 96),Z932,Z932⟩,⟨(R u68 Z1863 68),Z7068,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2785 117)⟩,⟨⟨(R Z280 u78 78),(R (R Z4467 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1120,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1120,Z1120⟩,⟨Z2036,Z7242,Z2036,Z2036⟩,Z3098⟩,⟨⟨(R Z545 u91 91),(R (R Z4983 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1325,(R Z6728 u111 111),Z1325,Z1325⟩,⟨Z2320,Z7414,Z2320,Z2320⟩,Z3534⟩,⟨⟨Z705,(R (R Z5239 u32 32) u96 96),Z705,Z705⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6878 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2479 u64 64),(R Z7649 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5596 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z7114,Z1924,Z1924⟩,(R u117 Z2843 117)⟩,⟨⟨Z333,(R Z4584 u106 106),Z333,Z333⟩,⟨Z1151,(R Z5718 u112 112),Z1151,Z1151⟩,⟨(R u57 Z2086 57),(R Z7284 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u68 Z583 68),(R Z5025 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1367 u59 59),(R Z6761 u111 111),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2356,Z7444,Z2356,Z2356⟩,Z3591⟩,⟨⟨Z721,(R (R Z5341 u32 32) u96 96),Z721,Z721⟩,⟨Z1599,Z6915,Z1599,Z1599⟩,⟨Z2613,Z7699,Z2613,Z2613⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4423 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1964,(R Z7160 u111 111),Z1964,Z1964⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z371 68),Z4702,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1178,(R (R Z5773 u106 106) u112 112),Z1178,Z1178⟩,⟨Z2194,Z7323,Z2194,Z2194⟩,Z3341⟩,⟨⟨Z640,(R Z5097 u91 91),Z640,Z640⟩,⟨(R Z1446 u96 96),Z6788,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2403,(R Z7480 u111 111),Z2403,Z2403⟩,Z3675⟩,⟨⟨(R Z753 u111 111),Z5387,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1761,Z6944,Z1761,Z1761⟩,⟨(R Z2715 u120 120),(R Z7760 u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4088,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z5461 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),Z7038,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7837 u111 111),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4451 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1098,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1098,Z1098⟩,⟨Z2013,(R Z7199 u111 111),Z2013,Z2013⟩,Z3072⟩,⟨⟨Z493,(R (R (R Z4953 u32 32) u91 91) u96 96),Z493,Z493⟩,⟨(R (R Z1234 u96 96) u120 120),Z6497,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2264,Z7384,Z2264,Z2264⟩,Z3465⟩,⟨⟨(R u14 Z664 14),(R Z5176 u112 112),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u14 Z1508 14),Z6843,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2456,Z7599,Z2456,Z2456⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4198,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),(R Z5559 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1879 53),Z7073,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2789 117)⟩,⟨⟨Z303,(R Z4515 u106 106),Z303,Z303⟩,⟨Z1125,Z5662,Z1125,Z1125⟩,⟨Z2047,Z7248,Z2047,Z2047⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4987 u32 32) u96 96) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6737,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z7423,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3550⟩,⟨⟨Z709,(R (R (R Z5243 u32 32) u96 96) u120 120),Z709,Z709⟩,⟨Z1565,Z6897,Z1565,Z1565⟩,⟨Z2560,(R Z7657 u111 111),Z2560,Z2560⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4358 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5600 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1945,Z7124,Z1945,Z1945⟩,(R u117 Z2847 117)⟩,⟨⟨(R u4 Z340 4),Z4616,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1158,(R Z5725 u112 112),Z1158,Z1158⟩,⟨(R u57 Z2095 57),(R Z7290 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3237 u59 59)⟩,⟨⟨(R u68 Z590 68),Z5033,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1403,Z6769,Z1403,Z1403⟩,⟨Z2360,(R Z7450 u111 111),Z2360,Z2360⟩,Z3596⟩,⟨⟨Z725,(R (R (R Z5345 u32 32) u96 96) u112 112),Z725,Z725⟩,⟨(R (R Z1604 u91 91) u96 96),Z6923,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2649,Z7719,Z2649,Z2649⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1970,Z7173,Z1970,Z1970⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z378 68),(R Z4720 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1182,(R Z5789 u112 112),Z1182,Z1182⟩,⟨Z2207,(R Z7340 u111 111),Z2207,Z2207⟩,Z3357⟩,⟨⟨(R Z646 u78 78),(R (R Z5115 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1470,Z6800,Z1470,Z1470⟩,⟨Z2407,Z7503,Z2407,Z2407⟩,Z3691⟩,⟨⟨(R Z757 u111 111),(R Z5419 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1782,Z6976,Z1782,Z1782⟩,⟨(R u53 Z2722 53),(R Z7784 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z888,(R (R (R Z5511 u32 32) u96 96) u106 106),Z888,Z888⟩,⟨(R u68 Z1848 68),Z7053,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2757 53)⟩,⟨⟨Z228,(R (R (R Z4456 u32 32) u96 96) u120 120),Z228,Z228⟩,⟨Z1105,(R (R Z5638 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z2025 u111 111),Z7221,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z3076 u59 59)⟩,⟨⟨Z514,Z4968,Z514,Z514⟩,⟨Z1288,Z6549,Z1288,Z1288⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z7392 u111 111),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3491⟩,⟨⟨(R u14 Z668 14),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1518,(R Z6853 u111 111),Z1518,Z1518⟩,⟨Z2463,Z7603,Z2463,Z2463⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4214 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z5587 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1903 117),Z7078,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2809 53)⟩,⟨⟨Z317,Z4552,Z317,Z317⟩,⟨Z1129,Z5677,Z1129,Z1129⟩,⟨Z2055,Z7259,Z2055,Z2055⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z561 4),(R Z4998 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1342,Z6742,Z1342,Z1342⟩,⟨Z2348,Z7430,Z2348,Z2348⟩,Z3568⟩,⟨⟨Z713,(R Z5296 u112 112),Z713,Z713⟩,⟨Z1569,Z6904,Z1569,Z1569⟩,⟨Z2585,(R Z7679 u111 111),Z2585,Z2585⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4384 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R (R Z5605 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,Z7133,Z1949,Z1949⟩,(R Z2880 u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z4665 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1165,(R Z5737 u112 112),Z1165,Z1165⟩,⟨Z2149,Z7297,Z2149,Z2149⟩,(R u128 Z3291 128)⟩,⟨⟨(R u14 Z603 14),(R Z5047 u120 120),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1419 u32 32),(R Z6776 u111 111),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2365,(R Z7458 u111 111),Z2365,Z2365⟩,Z3641⟩,⟨⟨Z734,(R (R Z5349 u32 32) u96 96),Z734,Z734⟩,⟨(R u65 Z1698 65),Z6934,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,(R Z7727 u111 111),Z2667,Z2667⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4434 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,Z7178,Z1975,Z1975⟩,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z389 1),(R Z4917 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,(R (R Z5798 u112 112) u120 120),Z1195,Z1195⟩,⟨(R u123 Z2235 123),(R Z7350 u111 111),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3384⟩,⟨⟨(R Z650 u78 78),(R (R Z5119 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1476,Z6813,Z1476,Z1476⟩,⟨Z2411,(R Z7561 u111 111),Z2411,Z2411⟩,Z3710⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1813,Z6996,Z1813,Z1813⟩,⟨(R u53 Z2728 53),Z7792,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,(R (R Z5515 u32 32) u96 96),Z911,Z911⟩,⟨(R u68 Z1857 68),Z7059,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2761 53)⟩,⟨⟨Z270,(R (R Z4462 u32 32) u96 96),Z270,Z270⟩,⟨Z1113,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1113,Z1113⟩,⟨(R Z2029 u111 111),Z7229,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u123 Z3088 123)⟩,⟨⟨(R Z540 u91 91),(R (R Z4979 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1305,Z6713,Z1305,Z1305⟩,⟨Z2295,Z7401,Z2295,Z2295⟩,Z3503⟩,⟨⟨(R u14 Z672 14),(R (R Z5235 u32 32) u96 96),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1533,(R Z6871 u111 111),Z1533,Z1533⟩,⟨Z2472,(R Z7627 u111 111),Z2472,Z2472⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4252,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1911 117),Z7108,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2819 53)⟩,⟨⟨Z328,(R Z4566 u106 106),Z328,Z328⟩,⟨Z1135,Z5695,Z1135,Z1135⟩,⟨(R Z2079 u120 120),(R Z7269 u111 111),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u68 Z574 68),(R Z5008 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1352,Z6754,Z1352,Z1352⟩,⟨(R u14 Z2352 14),Z7438,(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3583⟩,⟨⟨Z717,Z5331,Z717,Z717⟩,⟨Z1573,Z6911,Z1573,Z1573⟩,⟨(R (R Z2608 u113 113) u122 122),Z7688,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4408 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,Z7146,Z1959,Z1959⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z361 68),Z4682,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1174,(R Z5765 u106 106),Z1174,Z1174⟩,⟨Z2159,Z7302,Z2159,Z2159⟩,Z3317⟩,⟨⟨Z615,(R Z5084 u120 120),Z615,Z615⟩,⟨(R (R Z1441 u91 91) u96 96),Z6783,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2382,Z7474,Z2382,Z2382⟩,Z3651⟩,⟨⟨Z742,(R (R Z5375 u106 106) u112 112),Z742,Z742⟩,⟨Z1734,Z6940,Z1734,Z1734⟩,⟨Z2691,Z7754,Z2691,Z2691⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4438 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R (R Z5626 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z7189,Z1984,Z1984⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z424 65),(R Z4937 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u32 32),(R Z5821 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2245,Z7357,Z2245,Z2245⟩,Z3422⟩,⟨⟨(R u14 Z656 14),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R Z1496 u89 89) u125 125),Z6824,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2415,(R Z7575 u111 111),Z2415,Z2415⟩,Z3718⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1817,(R Z7019 u111 111),Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z7819,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4072 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z7028 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z7833,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4447 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1090,(R (R Z5631 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2003,Z7196,Z2003,Z2003⟩,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4944,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1231 u120 120),Z6077,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2254,(R Z7367 u111 111),Z2254,Z2254⟩,Z3430⟩,⟨⟨(R u14 Z661 14),Z5164,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1505,Z6835,Z1505,Z1505⟩,⟨Z2420,Z7586,Z2420,Z2420⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4179,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z5520 u32 32) u96 96),Z935,Z935⟩,⟨(R u68 Z1864 68),Z7070,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2786 117)⟩,⟨⟨Z281,(R Z4474 u106 106),Z281,Z281⟩,⟨Z1121,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1121,Z1121⟩,⟨Z2038,Z7243,Z2038,Z2038⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z546,(R (R (R Z4984 u32 32) u96 96) u112 112),Z546,Z546⟩,⟨Z1326,Z6732,Z1326,Z1326⟩,⟨Z2321,Z7418,Z2321,Z2321⟩,Z3540⟩,⟨⟨Z706,(R (R (R Z5240 u32 32) u96 96) u112 112),Z706,Z706⟩,⟨(R (R Z1550 u78 78) u96 96),Z6879,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2480 u64 64),Z7652,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4328 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5597 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1931,(R Z7115 u111 111),Z1931,Z1931⟩,(R u117 Z2844 117)⟩,⟨⟨Z334,(R Z4588 u106 106),Z334,Z334⟩,⟨Z1153,(R Z5721 u120 120),Z1153,Z1153⟩,⟨(R u57 Z2089 57),Z7285,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u68 Z586 68),Z5026,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,Z6764,Z1394,Z1394⟩,⟨(R u14 Z2357 14),Z7447,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3593⟩,⟨⟨Z722,(R (R (R Z5342 u32 32) u96 96) u106 106),Z722,Z722⟩,⟨(R (R Z1600 u91 91) u96 96),Z6917,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2634 u59 59),Z7700,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4426 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,Z7163,Z1965,Z1965⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z372 68),(R Z4714 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1179,(R Z5778 u106 106),Z1179,Z1179⟩,⟨Z2196,Z7328,Z2196,Z2196⟩,Z3351⟩,⟨⟨Z641,(R (R Z5102 u32 32) u96 96),Z641,Z641⟩,⟨Z1447,Z6789,Z1447,Z1447⟩,⟨Z2404,(R Z7483 u111 111),Z2404,Z2404⟩,Z3677⟩,⟨⟨(R Z754 u111 111),(R Z5390 u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1765,Z6965,Z1765,Z1765⟩,⟨(R Z2717 u120 120),Z7761,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5493 u91 91) u112 112),Z864,Z864⟩,⟨(R u4 Z1836 4),Z7042,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),(R Z7843 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1100,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1100,Z1100⟩,⟨Z2016,Z7200,Z2016,Z2016⟩,(R (R Z3073 u59 59) u64 64)⟩,⟨⟨Z503,(R Z4960 u91 91),Z503,Z503⟩,⟨(R u57 Z1239 57),Z6513,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2267,(R Z7385 u111 111),Z2267,Z2267⟩,Z3469⟩,⟨⟨(R u14 Z665 14),(R Z5188 u120 120),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1509,Z6844,Z1509,Z1509⟩,⟨Z2458,Z7600,Z2458,Z2458⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4201 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z5563,Z966,Z966⟩,⟨(R u53 Z1885 53),Z7075,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2806⟩,⟨⟨Z306,Z4520,Z306,Z306⟩,⟨Z1126,(R Z5663 u106 106),Z1126,Z1126⟩,⟨Z2050,Z7251,Z2050,Z2050⟩,Z3158⟩,⟨⟨(R u4 Z555 4),(R (R Z4988 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1337 u89 89) u122 122),Z6738,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7424,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3563⟩,⟨⟨Z710,(R (R Z5244 u32 32) u96 96),Z710,Z710⟩,⟨Z1566,(R Z6898 u111 111),Z1566,Z1566⟩,⟨Z2576,Z7673,Z2576,Z2576⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4369 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1946,Z7128,Z1946,Z1946⟩,(R u117 Z2848 117)⟩,⟨⟨(R u4 Z341 4),Z4620,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1161,(R Z5728 u120 120),Z1161,Z1161⟩,⟨(R u57 Z2100 57),Z7293,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u128 (R u123 Z3242 123) 128)⟩,⟨⟨(R u68 Z592 68),Z5035,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1404,Z6773,Z1404,Z1404⟩,⟨(R u14 Z2361 14),Z7455,(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3613⟩,⟨⟨Z728,(R (R Z5346 u32 32) u96 96),Z728,Z728⟩,⟨(R u1 Z1663 1),Z6928,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z7720 u111 111),Z2658,Z2658⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1972,Z7175,Z1972,Z1972⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z379 68),Z4726,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1183,(R Z5792 u120 120),Z1183,Z1183⟩,⟨(R Z2210 u59 59),Z7343,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3359⟩,⟨⟨(R Z647 u78 78),(R (R Z5116 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1471,Z6802,Z1471,Z1471⟩,⟨Z2408,Z7504,Z2408,Z2408⟩,Z3696⟩,⟨⟨Z758,(R Z5423 u91 91),Z758,Z758⟩,⟨Z1787,Z6977,Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z7787,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4118,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R (R Z5512 u32 32) u96 96),Z899,Z899⟩,⟨(R u68 Z1851 68),Z7056,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2758 53)⟩,⟨⟨(R u14 Z248 14),(R (R Z4457 u32 32) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1107,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1107,Z1107⟩,⟨Z2026,Z7222,Z2026,Z2026⟩,(R u128 (R u123 Z3083 123) 128)⟩,⟨⟨Z515,Z4971,Z515,Z515⟩,⟨Z1299,Z6551,Z1299,Z1299⟩,⟨(R Z2292 u106 106),Z7393,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3495⟩,⟨⟨(R u14 Z669 14),(R (R Z5215 u91 91) u112 112),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1519 14),Z6859,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2465,Z7618,Z2465,Z2465⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4220,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R Z7079 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2810 53)⟩,⟨⟨Z322,(R Z4555 u106 106),Z322,Z322⟩,⟨Z1130,(R Z5691 u112 112),Z1130,Z1130⟩,⟨Z2057,Z7260,Z2057,Z2057⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z563 4),Z5003,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1346,Z6744,Z1346,Z1346⟩,⟨Z2349,(R Z7431 u111 111),Z2349,Z2349⟩,Z3575⟩,⟨⟨Z714,(R Z5297 u112 112),Z714,Z714⟩,⟨Z1570,Z6905,Z1570,Z1570⟩,⟨Z2598,Z7680,Z2598,Z2598⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4388,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1950,(R Z7134 u111 111),Z1950,Z1950⟩,(R Z2881 u64 64)⟩,⟨⟨(R u4 Z351 4),(R Z4667 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1167,(R Z5749 u120 120),Z1167,Z1167⟩,⟨Z2151,Z7298,Z2151,Z2151⟩,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u14 Z605 14),(R Z5052 u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1420 u32 32),Z6777,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u14 Z2366 14),Z7464,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3642⟩,⟨⟨Z736,(R (R Z5350 u32 32) u96 96),Z736,Z736⟩,⟨(R (R Z1706 u105 105) u113 113),Z6935,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2668,Z7728,Z2668,Z2668⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4435 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z7179,Z1976,Z1976⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z398 1),Z4921,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,(R Z5800 u112 112),Z1198,Z1198⟩,⟨(R (R Z2237 u105 105) u111 111),Z7353,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3385⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1481,Z6814,Z1481,Z1481⟩,⟨Z2412,Z7567,Z2412,Z2412⟩,Z3712⟩,⟨⟨(R u14 Z773 14),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1814,Z7003,Z1814,Z1814⟩,⟨(R u53 Z2729 53),Z7803,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4151 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,(R (R Z5516 u32 32) u96 96),Z913,Z913⟩,⟨(R u68 Z1859 68),Z7062,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2762 53)⟩,⟨⟨(R Z275 u78 78),(R (R Z4463 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1114,(R (R Z5644 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2030,Z7233,Z2030,Z2030⟩,(R u128 Z3095 128)⟩,⟨⟨Z541,(R (R Z4980 u32 32) u96 96),Z541,Z541⟩,⟨Z1310,Z6716,Z1310,Z1310⟩,⟨Z2316,Z7407,Z2316,Z2316⟩,Z3505⟩,⟨⟨(R u14 Z674 14),(R (R Z5236 u32 32) u96 96),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1535,Z6874,Z1535,Z1535⟩,⟨(R Z2475 u64 64),Z7641,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R Z4262 u32 32) u96 96),Z88,Z88⟩,⟨(R u4 Z982 4),(R (R Z5592 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),Z7109,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2820 53)⟩,⟨⟨Z329,(R Z4571 u106 106),Z329,Z329⟩,⟨Z1137,Z5699,Z1137,Z1137⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7275 u111 111),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u68 Z577 68),Z5011,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1353,Z6755,Z1353,Z1353⟩,⟨Z2353,Z7439,Z2353,Z2353⟩,Z3585⟩,⟨⟨Z718,Z5332,Z718,Z718⟩,⟨Z1593,Z6912,Z1593,Z1593⟩,⟨(R Z2609 u113 113),Z7691,(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4410,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1023,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1023,Z1023⟩,⟨Z1961,Z7148,Z1961,Z1961⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z365 68),Z4686,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1175,(R Z5766 u106 106),Z1175,Z1175⟩,⟨Z2161,Z7303,Z2161,Z2161⟩,Z3319⟩,⟨⟨Z637,(R Z5088 u91 91),Z637,Z637⟩,⟨(R (R Z1442 u91 91) u96 96),Z6784,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z7475,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3671⟩,⟨⟨Z743,(R Z5379 u106 106),Z743,Z743⟩,⟨Z1744,Z6941,Z1744,Z1744⟩,⟨Z2694,Z7755,Z2694,Z2694⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4439 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1070,(R (R Z5627 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1986,Z7190,Z1986,Z1986⟩,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z440,Z4938,Z440,Z440⟩,⟨(R Z1208 u32 32),(R Z5822 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2246,Z7358,Z2246,Z2246⟩,Z3424⟩,⟨⟨(R u14 Z657 14),(R (R Z5124 u32 32) u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1497 u125 125),Z6825,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2416,Z7576,Z2416,Z2416⟩,Z3719⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1818,Z7022,Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z7820 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z3959 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4080,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5455 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z7031 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R Z7834 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4449 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1093,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1093,Z1093⟩,⟨Z2007,Z7197,Z2007,Z2007⟩,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4948 u120 120),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6425,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2259,Z7373,Z2259,Z2259⟩,Z3456⟩,⟨⟨(R u14 Z662 14),(R Z5165 u112 112),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u14 Z1506 14),Z6839,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2421,Z7588,Z2421,Z2421⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4187,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z5534,Z938,Z938⟩,⟨Z1871,Z7071,Z1871,Z1871⟩,(R u117 Z2787 117)⟩,⟨⟨Z301,(R Z4499 u120 120),Z301,Z301⟩,⟨Z1123,(R (R Z5651 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2042,Z7244,Z2042,Z2042⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z548 4),(R (R Z4985 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1331,Z6733,Z1331,Z1331⟩,⟨Z2330,Z7419,Z2330,Z2330⟩,Z3545⟩,⟨⟨Z707,(R (R Z5241 u32 32) u96 96),Z707,Z707⟩,⟨Z1553,Z6885,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7653,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4354 u91 91) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,Z7118,Z1937,Z1937⟩,(R u117 Z2845 117)⟩,⟨⟨(R u4 Z335 4),(R Z4596 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1154,Z5722,Z1154,Z1154⟩,⟨(R u57 Z2091 57),(R Z7287 u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u68 Z587 68),Z5028,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1396,Z6767,Z1396,Z1396⟩,⟨(R u14 Z2358 14),Z7448,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3594⟩,⟨⟨Z723,(R (R Z5343 u32 32) u96 96),Z723,Z723⟩,⟨(R (R Z1601 u91 91) u96 96),Z6920,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2635 u59 59),Z7701,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4428 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1039 53),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1966,(R Z7164 u111 111),Z1966,Z1966⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u68 Z373 68),(R Z4716 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1180,(R (R Z5783 u106 106) u120 120),Z1180,Z1180⟩,⟨Z2198,Z7333,Z2198,Z2198⟩,Z3353⟩,⟨⟨Z644,Z5107,Z644,Z644⟩,⟨Z1453,(R Z6790 u111 111),Z1453,Z1453⟩,⟨Z2405,(R Z7486 u111 111),Z2405,Z2405⟩,Z3683⟩,⟨⟨(R Z755 u111 111),(R Z5402 u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1770,Z6966,Z1770,Z1770⟩,⟨(R Z2718 u120 120),(R Z7763 u111 111),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4107 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R (R Z5509 u32 32) u96 96),Z882,Z882⟩,⟨(R u4 Z1837 4),Z7049,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2755 53),(R Z7846 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1101,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1101,Z1101⟩,⟨Z2022,(R Z7212 u111 111),Z2022,Z2022⟩,(R (R Z3074 u59 59) u64 64)⟩,⟨⟨Z509,(R Z4961 u91 91),Z509,Z509⟩,⟨(R u57 Z1242 57),Z6515,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u106 106) u112 112),Z7388,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3471⟩,⟨⟨(R u14 Z666 14),(R Z5193 u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u14 Z1510 14),(R Z6845 u111 111),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2459,Z7601,Z2459,Z2459⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4202 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z967 u91 91),(R Z5571 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1888 53),Z7076,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2807 53)⟩,⟨⟨Z315,(R Z4528 u112 112),Z315,Z315⟩,⟨Z1127,(R Z5664 u106 106),Z1127,Z1127⟩,⟨Z2052,Z7252,Z2052,Z2052⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R Z4989 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6739,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7428,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3564⟩,⟨⟨Z711,(R (R Z5246 u32 32) u96 96),Z711,Z711⟩,⟨Z1567,Z6901,Z1567,Z1567⟩,⟨Z2581,(R Z7675 u111 111),Z2581,Z2581⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4370 u32 32) u96 96),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1006 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1947,Z7131,Z1947,Z1947⟩,Z2869⟩,⟨⟨(R u4 Z345 4),Z4638,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1163,Z5729,Z1163,Z1163⟩,⟨Z2137,Z7295,Z2137,Z2137⟩,(R u128 (R u123 Z3244 123) 128)⟩,⟨⟨Z599,(R Z5041 u112 112),Z599,Z599⟩,⟨(R Z1415 u32 32),Z6774,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u14 Z2363 14),Z7456,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3620⟩,⟨⟨Z732,(R (R Z5347 u32 32) u96 96),Z732,Z732⟩,⟨(R u65 Z1689 65),(R Z6929 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u123 Z2659 123),Z7723,(R u123 Z2659 123),(R u123 Z2659 123)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1973,Z7176,Z1973,Z1973⟩,(R u57 Z2950 57)⟩,⟨⟨Z384,Z4732,Z384,Z384⟩,⟨Z1185,Z5793,Z1185,Z1185⟩,⟨(R u123 Z2223 123),Z7344,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3373⟩,⟨⟨(R Z648 u78 78),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1472,Z6808,Z1472,Z1472⟩,⟨Z2409,Z7510,Z2409,Z2409⟩,Z3707⟩,⟨⟨(R u14 Z759 14),(R (R Z5424 u91 91) u112 112),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1799,(R Z6979 u111 111),Z1799,Z1799⟩,⟨(R u53 Z2725 53),(R Z7788 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,(R (R Z5513 u32 32) u96 96),Z901,Z901⟩,⟨(R u68 Z1853 68),Z7057,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2759 53)⟩,⟨⟨Z251,(R (R Z4458 u32 32) u96 96),Z251,Z251⟩,⟨Z1108,(R (R Z5640 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z2027 u111 111),Z7223,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u128 (R u123 Z3084 123) 128)⟩,⟨⟨Z517,(R Z4972 u112 112),Z517,Z517⟩,⟨Z1300,(R Z6557 u111 111),Z1300,Z1300⟩,⟨(R Z2293 u112 112),Z7399,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3498⟩,⟨⟨(R u14 Z670 14),(R (R Z5222 u32 32) u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u14 Z1520 14),Z6865,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2467,(R Z7620 u111 111),Z2467,Z2467⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4240 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5589 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z7085,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2817 53)⟩,⟨⟨Z323,(R Z4556 u106 106),Z323,Z323⟩,⟨Z1132,(R Z5692 u112 112),Z1132,Z1132⟩,⟨Z2060,Z7261,Z2060,Z2060⟩,Z3183⟩,⟨⟨(R u4 Z564 4),Z5004,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1347,(R Z6745 u111 111),Z1347,Z1347⟩,⟨Z2350,Z7434,Z2350,Z2350⟩,Z3581⟩,⟨⟨Z715,(R (R (R Z5314 u32 32) u91 91) u96 96),Z715,Z715⟩,⟨Z1571,Z6906,Z1571,Z1571⟩,⟨Z2599,(R Z7682 u111 111),Z2599,Z2599⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4406 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,Z7141,Z1951,Z1951⟩,Z2882⟩,⟨⟨(R u4 Z352 4),(R Z4672 u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1172,(R Z5755 u106 106),Z1172,Z1172⟩,⟨Z2157,Z7299,Z2157,Z2157⟩,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u14 Z607 14),(R (R Z5060 u32 32) u96 96),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1435,Z6781,Z1435,Z1435⟩,⟨(R u14 Z2367 14),Z7470,(R u14 Z2367 14),(R u14 Z2367 14)⟩,Z3644⟩,⟨⟨Z737,(R (R Z5351 u32 32) u96 96),Z737,Z737⟩,⟨Z1712,Z6936,Z1712,Z1712⟩,⟨Z2671,Z7737,Z2671,Z2671⟩,Z3860⟩⟩,⟨⟨⟨Z175,(R (R Z4436 u32 32) u96 96),Z175,Z175⟩,⟨(R u117 Z1065 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z7184,Z1977,Z1977⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4924 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),(R Z5801 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z7354,Z2242,Z2242⟩,Z3386⟩,⟨⟨(R u14 Z654 14),(R (R Z5121 u32 32) u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1487,Z6819,Z1487,Z1487⟩,⟨Z2413,Z7568,Z2413,Z2413⟩,Z3713⟩,⟨⟨(R Z783 u32 32),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1815,(R Z7006 u111 111),Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z7806,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,(R (R (R Z5517 u32 32) u96 96) u120 120),Z914,Z914⟩,⟨(R u68 Z1860 68),Z7064,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2763 53)⟩,⟨⟨(R Z276 u78 78),(R (R Z4465 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1116,(R (R Z5646 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2032,(R Z7235 u111 111),Z2032,Z2032⟩,(R u128 Z3096 128)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1311,Z6726,Z1311,Z1311⟩,⟨Z2318,(R Z7408 u111 111),Z2318,Z2318⟩,Z3527⟩,⟨⟨(R u14 Z676 14),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1544,(R Z6875 u111 111),Z1544,Z1544⟩,⟨(R Z2477 u64 64),Z7647,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z7112,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2821 53)⟩,⟨⟨Z330,(R (R Z4574 u106 106) u120 120),Z330,Z330⟩,⟨Z1138,(R Z5704 u120 120),Z1138,Z1138⟩,⟨(R (R Z2081 u112 112) u120 120),Z7278,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u68 Z580 68),Z5021,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,Z6759,Z1358,Z1358⟩,⟨Z2354,Z7440,Z2354,Z2354⟩,Z3586⟩,⟨⟨Z719,(R Z5336 u120 120),Z719,Z719⟩,⟨Z1594,Z6913,Z1594,Z1594⟩,⟨(R (R Z2610 u113 113) u122 122),Z7692,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4420,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1962,Z7154,Z1962,Z1962⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z366 68),(R Z4695 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1176,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1176,Z1176⟩,⟨Z2162,(R Z7304 u111 111),Z2162,Z2162⟩,Z3331⟩,⟨⟨Z638,(R (R (R Z5089 u32 32) u91 91) u96 96),Z638,Z638⟩,⟨(R (R Z1443 u91 91) u96 96),Z6786,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z7476 u111 111),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3672⟩,⟨⟨Z745,Z5382,Z745,Z745⟩,⟨Z1750,Z6942,Z1750,Z1750⟩,⟨(R Z2713 u120 120),(R Z7756 u111 111),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1076,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1076,Z1076⟩,⟨Z1995,Z7191,Z1995,Z1995⟩,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u14 Z459 14),(R (R Z4939 u32 32) u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1209,Z5837,Z1209,Z1209⟩,⟨Z2247,(R Z7359 u111 111),Z2247,Z2247⟩,Z3425⟩,⟨⟨(R u14 Z658 14),(R (R Z5125 u32 32) u96 96),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z6826 u111 111),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2417,Z7578,Z2417,Z2417⟩,Z3721⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z5438 u32 32) u91 91) u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1822 4),Z7023,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R Z7824 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z4069 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23086 ok23086)
