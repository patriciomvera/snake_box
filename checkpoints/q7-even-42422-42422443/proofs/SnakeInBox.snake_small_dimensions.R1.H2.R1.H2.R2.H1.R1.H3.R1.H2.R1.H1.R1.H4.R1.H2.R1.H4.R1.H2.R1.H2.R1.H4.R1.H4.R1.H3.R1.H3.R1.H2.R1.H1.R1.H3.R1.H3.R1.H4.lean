import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s23320 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15436144742) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 1022424877082640398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 6936669408524805292054) (lf 6107553867) (lf 6107553867)) (lf 111830139851395718072385586)) (node (node (lf 1384593) (lf 113261375242286) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 140752723378208) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748119) (lf 7010510433512864399392) (lf 119311441748119) (lf 119311441748119)) (lf 9445854496202495295672)) (node (node (lf 10134659219) (lf 12482936890) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1022435875957178438) (lf 101716973625493) (lf 101716973625493)) (node (lf 107598678076773038304280644) (lf 7969930285327948841008) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457325)) (node (node (lf 1319061) (lf 113256140849230) (lf 1319061) (lf 1319061)) (node (lf 4228341807) (lf 5903651735997144842254) (lf 4228341807) (lf 4228341807)) (lf 2056431) (lf 3457393))) (node (node (node (lf 1204359) (lf 6443139079) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 1022425976996937748) (lf 11879653543) (lf 11879653543)) (node (lf 1062963874826322060) (lf 7674584207470803320854) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 9224480056518695862450)) (node (node (lf 11476885643) (lf 102266661453876) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 1130506871703568422) (lf 105015105872015) (lf 105015105872015)) (node (lf 66526963769429) (lf 7674674284960909033504) (lf 66526963769429) (lf 66526963769429)) (lf 141304358887615)) (node (node (lf 12147957909) (lf 136353267253326) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730988573316399126) (lf 7674485122781442850828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135805324288167) (lf 1153035866433257532) (lf 135805324288167) (lf 135805324288167)) (lf 3309881)) (node (node (lf 270351) (lf 1117010363385905238) (lf 270351) (lf 270351)) (node (lf 13624729795) (lf 8560027918612425900046) (lf 13624729795) (lf 13624729795)) (lf 16175177957) (lf 3539325))) (node (node (node (lf 1351813) (lf 126450683084807) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 972859989528608790) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192783) (lf 8560226081394077073430) (lf 62128917192783) (lf 62128917192783)) (lf 8523800679)) (node (node (lf 113811198713999) (lf 1035926877187604532) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030849705) (lf 1044959919931719728) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510305359) (lf 1153030366995988512) (lf 6510305359) (lf 6510305359)) (lf 3260681)) (node (node (lf 2214797333) (lf 139652339056726) (lf 2214797333) (lf 2214797333)) (node (lf 136351858360472) (lf 7305631306099873546252) (lf 136351858360472) (lf 136351858360472)) (lf 66527500738633) (lf 3211601)) (node (node (lf 1335331) (lf 1117018060235931748) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1153030365788028942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194319) (lf 1144009971924451374))) (node (node (node (lf 335889) (lf 117659287601196) (lf 335889) (lf 335889)) (node (lf 103915460059301) (lf 1022435873004388378) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134419) (lf 7969786158045244817434) (lf 14430134419) (lf 14430134419)) (lf 136905775325369)) (node (node (lf 5436219409) (lf 15301640246) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1022435875286089788) (lf 12148170899) (lf 12148170899)) (node (lf 712783) (lf 6789194543922755797030) (lf 712783) (lf 712783)) (lf 3293461)) (node (node (lf 1269787) (lf 136354743648356) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 1153040261258608652) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9150634525732254580904) (lf 3424613)) (node (node (lf 99517413531813) (lf 1022413881831981068) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286981) (lf 6493992585651732906004) (lf 5973286981) (lf 5973286981)) (lf 132507057856689) (lf 113258757996598)))) (node (node (node (node (lf 286727) (lf 16644104312) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 1044959917650018318) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 8559982887014198624278) (lf 13893198019) (lf 13893198019)) (lf 2007251)) (node (node (lf 1646761) (lf 125356003328046) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 1022418281489170468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 1153012774809681952) (lf 118211661586583) (lf 118211661586583)) (lf 1007707)) (node (node (lf 10403111059) (lf 125356808634426) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 1022435876628267088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705812644037) (lf 8560136028093227171896) (lf 134705812644037) (lf 134705812644037)) (lf 3440943)) (node (node (lf 1220749) (lf 1026938369496236116) (lf 1220749) (lf 1220749)) (node (lf 69823216672815) (lf 8559982882616152113166) (lf 69823216672815) (lf 69823216672815)) (lf 1859755) (lf 3424627))) (node (node (node (lf 1335435) (lf 117656804606038) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 140752723279892) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 1153012774138593302) (lf 5436465167) (lf 5436465167)) (lf 8121131093)) (node (node (lf 9887652990688889487364) (lf 12080382004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 1022425978204897318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103972048137830297584074776) (lf 7010609512704666730528) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1153061709118554302)) (node (node (lf 5838675991) (lf 737364) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136309) (lf 5682272791614206427148) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076870068535266394310) (lf 1153035866567475262) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473723)) (node (node (lf 221207) (lf 131948912312410) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 1153012773601722382) (lf 1613893) (lf 1613893)) (lf 15906676909) (lf 810742494416699399))) (node (node (node (lf 188423) (lf 1035953267681312868) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 140754333909014) (lf 11745452171) (lf 11745452171)) (node (lf 101553901350691461298454544) (lf 6936696432321592819738) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712130791)) (node (node (lf 927837190414786694) (lf 8855464075059188760628) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 797232803100295312) (lf 1022424879901212728) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8523620439) (lf 1153049058693939232) (lf 8523620439) (lf 8523620439)) (lf 3195149)) (node (node (lf 5972959257) (lf 16107044954) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 1153009474932572172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132506789404901) (lf 3375445)) (node (node (lf 12013854883) (lf 1117019159747559526) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 5903633724897170210836) (lf 127008023044291) (lf 127008023044291)) (lf 17114718415) (lf 12080701492))) (node (node (node (lf 598057) (lf 126455380754476) (lf 598057) (lf 598057)) (node (lf 130304812916909) (lf 1022407286104293408) (lf 130304812916909) (lf 130304812916909)) (node (lf 64327403610181) (lf 7010609509406131847194) (lf 64327403610181) (lf 64327403610181)) (lf 136905641238745)) (node (node (lf 14026940559) (lf 1015862) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 140754334220348) (lf 1482805) (lf 1482805)) (node (lf 6510223393) (lf 8560118003799113007142) (lf 6510223393) (lf 6510223393)) (lf 3211553)) (node (node (lf 102264984453258) (lf 15436054630) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 5682272792713718054926) (lf 68723570860085) (lf 68723570860085)) (lf 893027) (lf 3424615)) (node (node (lf 8412490009117514285188) (lf 1022425976460066828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 6789194534027151147028) (lf 7047159881) (lf 7047159881)) (lf 141303419314353) (lf 12483338298)))) (node (node (node (node (lf 548875) (lf 17046741118) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 1022401787740766228) (lf 7046766631) (lf 7046766631)) (node (lf 1663117) (lf 6789122477532624715798) (lf 1663117) (lf 1663117)) (lf 2023635)) (node (node (lf 1812045835) (lf 927837186790375470) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 1022431475628900388) (lf 105015240155303) (lf 105015240155303)) (node (lf 1108004270019068054) (lf 7231916398394055458848) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1711436586065756268)) (node (node (lf 14161240211) (lf 9150512904345811009594) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 1044959922616074328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003074085041039229124) (lf 7969930289725995352120) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260721)) (node (node (lf 2214813719) (lf 1035953265466703956) (lf 2214813719) (lf 2214813719)) (node (lf 12819316910) (lf 6789122473134578204686) (lf 12819316910) (lf 12819316910)) (lf 9224444023323630321834) (lf 3449251))) (node (node (node (lf 1597603) (lf 9060483162) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 1022407285433204758) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 1153018271696814102) (lf 131405666967695) (lf 131405666967695)) (lf 8389566517)) (node (node (lf 9731940491) (lf 12080611380) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688749) (lf 140752723427366) (lf 62125695688749) (lf 62125695688749)) (node (lf 136354006221000) (lf 8560145022098342395936) (lf 136354006221000) (lf 136354006221000)) (lf 17249059056)) (node (node (lf 963853893275631750) (lf 1015892) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94300641405253634983526424) (lf 6051225687487578062860) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1908841) (lf 8560262135479863541828) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 4228046863) (lf 1080989262411497568) (lf 4228046863) (lf 4228046863)) (node (lf 97926681115941660810297348) (lf 7674638246268285353998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584211023) (lf 927836090164428844))) (node (node (node (lf 1237127) (lf 1144050653250650119) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 1022408385213284378) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595529) (lf 8560009910810986151962) (lf 132505178595529) (lf 132505178595529)) (lf 16577781975)) (node (node (lf 2214731791) (lf 9150620987438333214772) (lf 2214731791) (lf 2214731791)) (node (lf 1080961228892078224) (lf 1044959920468590648) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1040481) (lf 6936768495413189017636) (lf 1040481) (lf 1040481)) (lf 3326221)) (node (node (lf 12416393367) (lf 15301640288) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559979) (lf 1153018271025725452) (lf 105016045559979) (lf 105016045559979)) (lf 136905372803301) (lf 3227993)) (node (node (lf 88253503491431971867082756) (lf 17181925475) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 6051252713483388846100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129454063665) (lf 1026919680147488820))) (node (node (node (lf 1253511) (lf 139649520484396) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 1022420480244023328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308434414017740820) (lf 1153049058291286042) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141303956185273)) (node (node (lf 11879587985) (lf 126450682986550) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 140754334236734) (lf 33538661720085) (lf 33538661720085)) (node (lf 843875) (lf 7674701309857208188966) (lf 843875) (lf 843875)) (lf 3195173)) (node (node (lf 1319067) (lf 139654083887216) (lf 1319067) (lf 1319067)) (node (lf 12685107381) (lf 6789077437138304417806) (lf 12685107381) (lf 12685107381)) (lf 811051) (lf 3309929)) (node (node (lf 1368103) (lf 140752723214348) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 7969822183543728963604) (lf 15638012103) (lf 15638012103)) (lf 9445818464107210014896) (lf 14362402902)))) (node (node (node (node (lf 1138821) (lf 963883579015348302) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 1022413882368851988) (lf 3825606697) (lf 3825606697)) (node (lf 1712269) (lf 7674566193072293806102) (lf 1712269) (lf 1712269)) (lf 2056371)) (node (node (lf 13624254603) (lf 1144009971320127534) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 140754334023716) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777753) (lf 1153018272367902752) (lf 1777753) (lf 1777753)) (lf 14020088513050675347516)) (node (node (lf 10182981044251920580612) (lf 13825163342) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 140753059471464) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892455) (lf 1153049060304551992) (lf 1892455) (lf 1892455)) (lf 3473719)) (node (node (lf 2214780943) (lf 117654187360342) (lf 2214780943) (lf 2214780943)) (node (lf 17047216302) (lf 7674566188674247294990) (lf 17047216302) (lf 17047216302)) (lf 7584194605) (lf 3391869))) (node (node (node (lf 303109) (lf 125351037239301) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 1022420479572934678) (lf 3959791659) (lf 3959791659)) (node (lf 1071971074416656526) (lf 1153024868766679062) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16443547829)) (node (node (lf 1417357) (lf 98962489638964) (lf 1417357) (lf 1417357)) (node (lf 11216124826914660876304) (lf 1022424879364341808) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136354006106264) (lf 8560172043696106668064) (lf 136354006106264) (lf 136354006106264)) (lf 3383707)) (node (node (lf 1677910037) (lf 125358687682646) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 6125039685380314759180) (lf 101716906541208) (lf 101716906541208)) (node (lf 66528037642343) (lf 1153049061244076102) (lf 66528037642343) (lf 66528037642343)) (lf 3162439)) (node (node (lf 1318945) (lf 139646433460320) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 7010609502809062080526) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523735087) (lf 95666571755566))) (node (node (node (lf 139271) (lf 11543167020) (lf 139271) (lf 139271)) (node (lf 90671650296583557193433100) (lf 1130507970409906202) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1080978823360086160) (lf 1153012774407028762) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 13872496543863466164280)) (node (node (lf 3288473613) (lf 13825065014) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1022424880169648188) (lf 3959873587) (lf 3959873587)) (node (lf 8523571279) (lf 7674674287159932289060) (lf 8523571279) (lf 8523571279)) (lf 3178773)) (node (node (lf 14563877013) (lf 1015904) (lf 14563877013) (lf 14563877013)) (node (lf 105015911211163) (lf 7674728317161321299980) (lf 105015911211163) (lf 105015911211163)) (lf 136905372803241) (lf 3440987)) (node (node (lf 88255274414894044227608580) (lf 1022401787203895308) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416071) (lf 7674566191972782178324) (lf 5436416071) (lf 5436416071)) (lf 132507192074417) (lf 1144013270325116980))) (node (node (node (lf 1253509) (lf 9150620983040286703660) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 1022425977802244128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973401623) (lf 7674584212968361459744) (lf 5973401623) (lf 5973401623)) (lf 9445854497302812360888)) (node (node (lf 1543675923) (lf 136347495694390) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 1044959921273897028) (lf 103915996995749) (lf 103915996995749)) (node (lf 1859779) (lf 1153022671488221232) (lf 1859779) (lf 1859779)) (lf 3326245)) (node (node (lf 1269901) (lf 963883575995449422) (lf 1269901) (lf 1269901)) (node (lf 1564735) (lf 7674521152677973508110) (lf 1564735) (lf 1564735)) (lf 1941731) (lf 3285391)) (node (node (lf 88859811120682653817520134) (lf 1022401787338113038) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 8560136008302017871892) (lf 14564335817) (lf 14564335817)) (lf 9445818463007429755056) (lf 1106016))))) (node (node (node (node (node (lf 286725) (lf 16107217008) (lf 286725) (lf 286725)) (node (lf 1035920284480454790) (lf 1022425976594284558) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695947) (lf 7010456384819777716246) (lf 1695947) (lf 1695947)) (lf 2023669)) (node (node (lf 1646737) (lf 117659421818926) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 140754333990944) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415303) (lf 7305658338692754096160) (lf 135804250415303) (lf 135804250415303)) (lf 2056315)) (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 1044959921408114758) (lf 134702591025317) (lf 134702591025317)) (node (lf 107598678076773038304280612) (lf 1153035865627951152) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522861)) (node (node (lf 12684894349) (lf 1144027563506221134) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705583) (lf 6493947546356924235790) (lf 69823216705583) (lf 69823216705583)) (lf 1958091) (lf 3482023))) (node (node (node (lf 1335431) (lf 125351037140999) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 1022431474555158548) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 7010510428015306260502) (lf 1695823) (lf 1695823)) (lf 2007157)) (node (node (lf 13624369291) (lf 113261777895476) (lf 13624369291) (lf 13624369291)) (node (lf 131404458745999) (lf 1022421580158320678) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526426865737) (lf 7969822190140798730272) (lf 66526426865737) (lf 66526426865737)) (lf 1153061709118619886)) (node (node (lf 810731505810817156) (lf 13825441870) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1152999579327774732) (lf 1515577) (lf 1515577)) (node (lf 128108608413863) (lf 1153040264479834172) (lf 128108608413863) (lf 128108608413863)) (lf 3359035)) (node (node (lf 516129) (lf 1144031961552781398) (lf 516129) (lf 516129)) (node (lf 14161600707) (lf 1153011674090078222) (lf 14161600707) (lf 14161600707)) (lf 1974509) (lf 3383707))) (node (node (node (lf 1613957) (lf 131948912312327) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 1022435872735952918) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 1153035863883120662) (lf 62128917192777) (lf 62128917192777)) (lf 8523800631)) (node (node (lf 113811198697611) (lf 1080962874132398132) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030849681) (lf 140752723509296) (lf 132503030849681) (lf 132503030849681)) (node (lf 8523620443) (lf 8560226086891635212320) (lf 8523620443) (lf 8523620443)) (lf 3293449)) (node (node (lf 3825410069) (lf 786522) (lf 3825410069) (lf 3825410069)) (node (lf 1116994424494424216) (lf 7674566187574735667212) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 108807456308923179341512744) (lf 3244369)) (node (node (lf 2617548835) (lf 9372063007504822370404) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1153035863346249742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194287) (lf 98965106638900))) (node (node (node (lf 598033) (lf 11543461932) (lf 598033) (lf 598033)) (node (lf 103915728511141) (lf 1044959918455324698) (lf 103915728511141) (lf 103915728511141)) (node (lf 117661905731730) (lf 1153018271965249562) (lf 117661905731730) (lf 117661905731730)) (lf 141303956283625)) (node (node (lf 9731956877) (lf 15435874358) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1044959920737026108) (lf 12550824099) (lf 12550824099)) (node (lf 1040463) (lf 8560081975002093977638) (lf 1040463) (lf 1040463)) (lf 3326229)) (node (node (lf 6107389979) (lf 15301836900) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1153049057351761932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9150666052579047833768) (lf 3457381)) (node (node (lf 125905692598437) (lf 1022418279878557708) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028805) (lf 7231862348601457147924) (lf 7047028805) (lf 7047028805)) (lf 141303419347153) (lf 9060433974)))) (node (node (node (node (lf 548871) (lf 1089660) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 140752723230734) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 1153006177068728342) (lf 13893197963) (lf 13893197963)) (lf 2007219)) (node (node (lf 7379454317793767374980) (lf 136351119769646) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 1022420480512458788) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116066455) (lf 6789194540624220913696) (lf 135804116066455) (lf 135804116066455)) (lf 1007675)) (node (node (lf 12013723795) (lf 126456320278586) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1044959922079203408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705812644005) (lf 1153024871048380472) (lf 134705812644005) (lf 134705812644005)) (lf 3457327)) (node (node (lf 1548437) (lf 1035945568885194836) (lf 1548437) (lf 1548437)) (node (lf 8523341879) (lf 1153006176531857422) (lf 8523341879) (lf 8523341879)) (lf 2056395) (lf 3252619))) (node (node (node (lf 1597579) (lf 1026938369496236039) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 140754333892628) (lf 15637749925) (lf 15637749925)) (node (lf 5302181903) (lf 6936768487716607623190) (lf 5302181903) (lf 5302181903)) (lf 8121131061)) (node (node (lf 1206973497100812292) (lf 125356405981236) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8781505959783715618958) (lf 1022431475763118118) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103972048137830297449857048) (lf 7674692299359418548256) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1148555360443678910)) (node (node (lf 5838921751) (lf 786516) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 5903633720499123699724) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076870068535266394278) (lf 1153049060707205182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875)) (node (node (lf 4228079631) (lf 139646433230938) (lf 4228079631) (lf 4228079631)) (node (lf 55531042054213) (lf 6936768483318561112078) (lf 55531042054213) (lf 55531042054213)) (lf 1941677) (lf 11543814188))) (node (node (node (lf 319495) (lf 1117018059967332359) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 1022405086678351898) (lf 12550758563) (lf 12550758563)) (node (lf 12396716473473078722576) (lf 7010483408616565243930) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16712130775)) (node (node (lf 927837190347636870) (lf 9150611980239078457396) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080961229026328744) (lf 1022425979412856888) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 794711) (lf 7010510435711887654948) (lf 794711) (lf 794711)) (lf 3244301)) (node (node (lf 5973155865) (lf 16643981402) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 1153011673955860492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136904835916005) (lf 3424597)) (node (node (lf 8338730055520019054755) (lf 9372063008604333998182) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 6493929535256949604372) (lf 127008023109831) (lf 127008023109831)) (lf 17114718383) (lf 98961684070407))) (node (node (node (lf 79791760605869320014184452) (lf 131952938975276) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 1022408385615937568) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 1153024869035114522) (lf 48933972254741) (lf 48933972254741)) (lf 136905641238713)) (node (node (lf 10805715085) (lf 17046683702) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 1022424880303865918) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287299617) (lf 1153022670817132582) (lf 53332287299617) (lf 53332287299617)) (lf 3244321)) (node (node (lf 10805797013) (lf 139653412798566) (lf 10805797013) (lf 10805797013)) (node (lf 68723570860077) (lf 5903633721598635327502) (lf 68723570860077) (lf 68723570860077)) (lf 892971) (lf 3457383)) (node (node (lf 8412526037914533249156) (lf 1022431474018287628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 6936768486617095995412) (lf 13490512069) (lf 13490512069)) (lf 132506789224625) (lf 12483354682)))) (node (node (node (node (lf 286739) (lf 17046683655) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 1022405086275698708) (lf 3288670245) (lf 3288670245)) (node (lf 1712325) (lf 6936696430122569564182) (lf 1712325) (lf 1712325)) (lf 2023603)) (node (node (lf 9597722763) (lf 8412643134799017001006) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 1022435873675477028) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076770979996205891734) (lf 7674638256163890004000) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675347516)) (node (node (lf 7748434236364146507923) (lf 9372062984415078187066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 140751984681048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003074085041039229092) (lf 8560226100085774745656) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309873)) (node (node (lf 2214813711) (lf 1144039658134208596) (lf 2214813711) (lf 2214813711)) (node (lf 139650796044462) (lf 6936696425724523053070) (lf 139650796044462) (lf 139650796044462)) (lf 1941613) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 125353251864666) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 1022408384944848918) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071971074416656582) (lf 7674674279463350894614) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 7852564565)) (node (node (lf 11610988683) (lf 139650057355316) (lf 11610988683) (lf 11610988683)) (node (lf 11215841098488869093392) (lf 140754334040102) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311374549144) (lf 1153025968949411872) (lf 119311374549144) (lf 119311374549144)) (lf 17249009904)) (node (node (lf 117657945956486) (lf 17046683732) (lf 117657945956486) (lf 117657945956486)) (node (lf 11511308765289750265880) (lf 6125012663782550487052) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 62129454243941) (lf 1153040265016705092) (lf 62129454243941) (lf 62129454243941)) (lf 3227973)) (node (node (lf 188431) (lf 1144039658134208608) (lf 188431) (lf 188431)) (node (lf 11953940565910847266820) (lf 1153018271159943182) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7584210991) (lf 94566926204972))) (node (node (node (lf 1368199) (lf 98967589650476) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1022413882771505178) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595473) (lf 1153009475872096282) (lf 132505178595473) (lf 132505178595473)) (lf 2039929)) (node (node (lf 3288473615) (lf 9371981916323250487348) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 140752723574840) (lf 1466419) (lf 1466419)) (node (lf 6107619407) (lf 8560081973902582349860) (lf 6107619407) (lf 6107619407)) (lf 3162383)) (node (node (lf 14563877015) (lf 15435874400) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 1153022669072302092) (lf 105016045559963) (lf 105016045559963)) (lf 132506789388489) (lf 3277145)) (node (node (lf 88255274378863047984037892) (lf 1022395190134030348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093574) (lf 6493974571253223391252) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13577312605488510992464) (lf 1035926879402246196))) (node (node (node (lf 1384583) (lf 1116987273641721900) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 1022421579755667488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 6789140497428692369440) (lf 1761367) (lf 1761367)) (lf 141303956054201)) (node (node (lf 14027071633) (lf 139646433132598) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 1022425980218163268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 811043) (lf 1153040263003439142) (lf 811043) (lf 811043)) (lf 3227941)) (node (node (lf 10403094669) (lf 16644014200) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 6936651389728249266190) (lf 12685107373) (lf 12685107373)) (lf 614443) (lf 3342697)) (node (node (lf 56628540203047) (lf 140754333827084) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 8560117993903508357140) (lf 14027399365) (lf 14027399365)) (lf 8892402629997261095088) (lf 1089626)))) (node (node (node (node (lf 1204357) (lf 113258758094926) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 1022418280415428628) (lf 7046832169) (lf 7046832169)) (node (lf 1941701) (lf 7969714098252183502870) (lf 1941701) (lf 1941701)) (lf 1859795)) (node (node (lf 10403045515) (lf 1035923578652672046) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904807) (lf 1022413883576811558) (lf 105015105904807) (lf 105015105904807)) (node (lf 53332287348821) (lf 6936804522011184791584) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 83418980840614172431630340) (lf 13825212494) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638307581975) (lf 140754334580840) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731273252903) (lf 1153025970828460092) (lf 57731273252903) (lf 57731273252903)) (lf 3178809)) (node (node (lf 4228128791) (lf 1026938369496268886) (lf 4228128791) (lf 4228128791)) (node (lf 4765294659) (lf 7969714093854136991758) (lf 4765294659) (lf 4765294659)) (lf 8389501029) (lf 3416479))) (node (node (node (lf 565253) (lf 125353251864672) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 1022424877619511318) (lf 3959808043) (lf 3959808043)) (node (lf 1071971074416623758) (lf 7674701301061115166742) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8121147495)) (node (node (lf 1171471) (lf 1026919677798547508) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 1022425978875985968) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107586635) (lf 1153029267484344352) (lf 6107586635) (lf 6107586635)) (lf 3178761)) (node (node (lf 2214797335) (lf 126458199326806) (lf 2214797335) (lf 2214797335)) (node (lf 136351858458792) (lf 6493974566855176880140) (lf 136351858458792) (lf 136351858458792)) (node (lf 62129454243913) (lf 1153040265822011472) (lf 62129454243913) (lf 62129454243913)) (lf 3227975)) (node (node (lf 6509830169) (lf 1035953266943115364) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 1153024868229808142) (lf 1630279) (lf 1630279)) (lf 7449731119) (lf 11678031918))) (node (node (node (lf 204807) (lf 102266124582956) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651620) (lf 1022424877887946778) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 6936768489915630878746) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466033208)) (node (node (lf 5435957261) (lf 14362001462) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 1022425979681292348) (lf 3691405347) (lf 3691405347)) (node (lf 745551) (lf 8560118002699601379364) (lf 745551) (lf 745551)) (lf 3195157)) (node (node (lf 12416458905) (lf 17046683744) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 8560172032700990390284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9150666052579048063176) (lf 3539291)) (node (node (lf 99517413499043) (lf 1022405085738827788) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286983) (lf 7969714097152671875092) (lf 5973286983) (lf 5973286983)) (lf 141303419363537) (lf 1144013270459334708))) (node (node (node (lf 1384581) (lf 98967723868206) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 1022431475360464928) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 1153011675298037792) (lf 48934106488855) (lf 48934106488855)) (lf 9445854497302812229816)) (node (node (lf 1812111379) (lf 1035953265466703926) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 140752723673156) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859747) (lf 1153024870511509552) (lf 1859747) (lf 1859747)) (lf 3162407)) (node (node (lf 1548443) (lf 963883576398102606) (lf 1548443) (lf 1548443)) (node (lf 34638576148527) (lf 7969669057857863204878) (lf 34638576148527) (lf 34638576148527)) (lf 1941707) (lf 3375473)) (node (node (lf 88859811120685952419553286) (lf 1022405085873045518) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 1153024868632461332) (lf 15638077641) (lf 15638077641)) (lf 958547) (lf 15301910628))))) (node (node (node (node (node (lf 90119) (lf 16107233392) (lf 90119) (lf 90119)) (node (lf 1035923583082487942) (lf 1022431474152505358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663171) (lf 7231817313704694988822) (lf 1663171) (lf 1663171)) (lf 2056437)) (node (node (lf 1384601) (lf 11677679662) (lf 1384601) (lf 1384601)) (node (lf 91276186993368266130636814) (lf 1022408385884373028) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311441649815) (lf 7674593220167616217120) (lf 119311441649815) (lf 119311441649815)) (lf 1024123)) (node (node (lf 12013707411) (lf 12482986042) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 140752723689542) (lf 134702591025301) (lf 134702591025301)) (node (lf 107598678076771388835266596) (lf 1153040263674527792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359023)) (node (node (lf 1319053) (lf 1144027563506270286) (lf 1319053) (lf 1319053)) (node (lf 8523341883) (lf 7010456380421731205134) (lf 8523341883) (lf 8523341883)) (lf 1958059) (lf 3359091))) (node (node (node (lf 1597575) (lf 136347495596039) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 1022435872601735188) (lf 15637749927) (lf 15637749927)) (node (lf 5436465223) (lf 7305658333195195957270) (lf 5436465223) (lf 5436465223)) (lf 8389599349)) (node (node (lf 7453250302387237781643) (lf 117659824472116) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 1130507971215212582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103971162662587912732344344) (lf 8560118000500578123808) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9445881521099734106302)) (node (node (lf 1237015) (lf 139651802185806) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 5903624713299868942348) (lf 31339772813353) (lf 31339772813353)) (node (lf 131407143297191) (lf 1153049060572987452) (lf 131407143297191) (lf 131407143297191)) (lf 3391803)) (node (node (lf 1812127759) (lf 8486529212276024311894) (lf 1812127759) (lf 1812127759)) (node (lf 14161633475) (lf 7010510423617259749390) (lf 14161633475) (lf 14161633475)) (lf 16175177901) (lf 3408255))) (node (node (node (lf 1105927) (lf 139646433230853) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 1044959918186889238) (lf 11745452195) (lf 11745452195)) (node (lf 12396644407632502259728) (lf 1153040261929697302) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7986798647)) (node (node (lf 783705509597364358) (lf 98964368785460) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030833321) (lf 140754334122032) (lf 132503030833321) (lf 132503030833321)) (node (lf 794715) (lf 1153035864554209312) (lf 794715) (lf 794715)) (lf 3326217)) (node (node (lf 5972893717) (lf 15301640282) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 7969714092754625363980) (lf 1531963) (lf 1531963)) (lf 108807751456828358694338600) (lf 3260753)) (node (node (lf 11208532131) (lf 1144039658134405220) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1153040261392826382) (lf 127008023060679) (lf 127008023060679)) (lf 17114718439) (lf 12080685108))) (node (node (node (lf 335897) (lf 11543511084) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 140752723329050) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369477) (lf 7674674281662374150170) (lf 48933972369477) (lf 48933972369477)) (lf 141303956283609)) (node (node (lf 10805715087) (lf 16107044918) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 1130531062436134972) (lf 12550824083) (lf 12550824083)) (node (lf 6510288977) (lf 7010591501604692099110) (lf 6510288977) (lf 6510288977)) (lf 3162391)) (node (node (lf 12550627475) (lf 139653278580836) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 5903624714399380570126) (lf 1548349) (lf 1548349)) (lf 9150666052578913616040) (lf 3359079)) (node (node (lf 125906229502117) (lf 1022420478901846028) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352521) (lf 7674584206371291693076) (lf 5973352521) (lf 5973352521)) (lf 132507057660081) (lf 139646903238710)))) (node (node (node (node (lf 155659) (lf 1106044) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 140754333843470) (lf 3288670247) (lf 3288670247)) (node (lf 1712331) (lf 6125039690877872898070) (lf 1712331) (lf 1712331)) (lf 2056439)) (node (node (lf 1138699) (lf 11677958190) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 1022424878559035428) (lf 105015240155307) (lf 105015240155307)) (node (lf 1108004270019068102) (lf 6936768493214165762080) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2089211)) (node (node (lf 14161207443) (lf 12483264570) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 140752723771472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 128108474179749) (lf 7674701319752812838968) (lf 128108474179749) (lf 128108474179749)) (lf 3211569)) (node (node (lf 1548429) (lf 1117010363385823316) (lf 1548429) (lf 1548429)) (node (lf 8523341871) (lf 6125039686479826386958) (lf 8523341871) (lf 8523341871)) (lf 2056363) (lf 3408249))) (node (node (node (lf 1335443) (lf 1035945570965700694) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 1022401787874983958) (lf 12416589993) (lf 12416589993)) (node (lf 114912858300559) (lf 7010555464011580047382) (lf 114912858300559) (lf 114912858300559)) (lf 8389566565)) (node (node (lf 1206988890263601156) (lf 126455917625396) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8781505959233624260750) (lf 1022435873809694758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136903762043081) (lf 8560136014899087638560) (lf 136903762043081) (lf 136903762043081)) (lf 141304358969585)) (node (node (lf 84023517546404981246148614) (lf 15301640276) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136281) (lf 6493929530858903093260) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076843046387410583718) (lf 8560181070686570725444) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3350935)) (node (node (lf 221199) (lf 1144050653250650202) (lf 221199) (lf 221199)) (node (lf 11953868501719538221060) (lf 7010555459613533536270) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7584211047) (lf 11543085063))) (node (node (node (lf 581639) (lf 126452897906790) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 1130491477735243802) (lf 12550758539) (lf 12550758539)) (node (lf 16174948559) (lf 7231844337501482516506) (lf 16174948559) (lf 16174948559)) (lf 17114783975)) (node (node (lf 1187857) (lf 9371972909123995729972) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 1022431476971077688) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8523620431) (lf 1153012775078117412) (lf 8523620431) (lf 8523620431)) (lf 3260685)) (node (node (lf 10268893333) (lf 1015898) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 7231916387398939181068) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 136905372803303) (lf 3178841)) (node (node (lf 1351717) (lf 124807187226684) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 6789077440436839301140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040714415) (lf 98962489376775))) (node (node (node (lf 1106053) (lf 136350985551916) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 1022413883174158368) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308436063486623812) (lf 1153025968546758682) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 136905641107641)) (node (node (lf 11879456909) (lf 113255738097718) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 1022431477373730878) (lf 33538930286613) (lf 33538930286613)) (node (lf 1859683) (lf 1153024869840420902) (lf 1859683) (lf 1859683)) (lf 3277089)) (node (node (lf 10805797005) (lf 136355548954736) (lf 10805797005) (lf 10805797005)) (node (lf 68723570810925) (lf 6124994650483552600078) (lf 68723570810925) (lf 68723570810925)) (lf 909355) (lf 3211625)) (node (node (lf 8412526040113556504708) (lf 1022435872064864268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 1153018271562596372) (lf 14027399367) (lf 14027399367)) (lf 141303419117745) (lf 13825531982)))) (node (node (node (node (lf 548883) (lf 17046757502) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 1022407285298987028) (lf 3825541157) (lf 3825541157)) (node (lf 14027366541) (lf 7010483406417541988374) (lf 14027366541) (lf 14027366541)) (lf 2056419)) (node (node (lf 10403029131) (lf 8486430111093989425198) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 1044959919126413348) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108004270018969750) (lf 7969786161343779700768) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1711436586065756220)) (node (node (lf 1220629) (lf 13825114190) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 140752723837016) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003056068993060733092) (lf 1153035866164822072) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424565)) (node (node (lf 4228128795) (lf 1144040757645852756) (lf 4228128795) (lf 4228128795)) (node (lf 17047216314) (lf 7010483402019495477262) (lf 17047216314) (lf 17047216314)) (lf 7584194661) (lf 3219847))) (node (node (node (lf 106501) (lf 125353386082394) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1022413882503069718) (lf 1400875) (lf 1400875)) (node (lf 936862535504150670) (lf 7969822184643240591382) (lf 936862535504150670) (lf 936862535504150670)) (lf 16712114405)) (node (node (lf 1155211) (lf 927840485727911988) (lf 1155211) (lf 1155211)) (node (lf 91882494582086001678942224) (lf 1022418282294476848) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136354006220952) (lf 7305793446681575456800) (lf 136354006220952) (lf 136354006220952)) (lf 3227907)) (node (node (lf 117657878806662) (lf 14362034262) (lf 117657878806662) (lf 117657878806662)) (node (lf 11511308765289616048152) (lf 6789095450437302304780) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66527500755045) (lf 1153035867104346182) (lf 66527500755045) (lf 66527500755045)) (lf 3260741)) (node (node (lf 516119) (lf 1080990361923141728) (lf 516119) (lf 516119)) (node (lf 15369543875) (lf 7010591488410552565774) (lf 15369543875) (lf 15369543875)) (lf 8523735143) (lf 1080958476085460999))) (node (node (node (lf 1630343) (lf 8412526040109193527340) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 1022418280818081818) (lf 33538393350157) (lf 33538393350157)) (node (lf 16174948553) (lf 7674584209669826576410) (lf 16174948553) (lf 16174948553)) (lf 66527500640313)) (node (node (lf 5435957263) (lf 9150666023434607001652) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 140754334187576) (lf 3691421747) (lf 3691421747)) (node (lf 8523571287) (lf 1153018272636338212) (lf 8523571287) (lf 8523571287)) (lf 3211535)) (node (node (lf 10805780629) (lf 16107044960) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276715) (lf 1153024868095590412) (lf 105015911276715) (lf 105015911276715)) (lf 136904835899561) (lf 3342681)) (node (node (lf 88255274414891845003001860) (lf 1022398488668962828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 6789122476433113088020) (lf 1646665) (lf 1646665)) (lf 13577312605488510992432) (lf 1116991671687872519))) (node (node (node (lf 1646727) (lf 1144008871808598060) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 1130507970812559392) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106587159) (lf 6936714450018637217824) (lf 48934106587159) (lf 48934106587159)) (lf 136904835801273)) (node (node (lf 14027202705) (lf 1035945568885194806) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 1022431477776384068) (lf 101716973740197) (lf 101716973740197)) (node (lf 1876195) (lf 6936804530807277813808) (lf 1876195) (lf 1876195)) (lf 3260709)) (node (node (lf 1269909) (lf 139654620758136) (lf 1269909) (lf 1269909)) (node (lf 12685058221) (lf 7010438366023221690382) (lf 12685058221) (lf 12685058221)) (lf 109412288176133264657432618) (lf 3359083)) (node (node (lf 88858040197222780681601030) (lf 1022398488803180558) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 1153022669609173012) (lf 14564270277) (lf 14564270277)) (lf 9445818464107209818288) (lf 1106010)))) (node (node (node (node (lf 1335429) (lf 1117005965339246599) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 1022420479438716948) (lf 7046897705) (lf 7046897705)) (node (lf 1613965) (lf 8560009908611962896406) (lf 1613965) (lf 1613965)) (lf 1859763)) (node (node (lf 11476787339) (lf 98961684086836) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 1022418281623388198) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882133) (lf 7010591498306157215776) (lf 66526426882133) (lf 66526426882133)) (lf 14093884496544902529086)) (node (node (lf 10182981059645284720644) (lf 125358150811726) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855654) (lf 5903597691702104670220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 108203214782563847118798918) (lf 1153029269363392572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227961)) (node (node (lf 270359) (lf 117656066408534) (lf 270359) (lf 270359)) (node (lf 13356277955) (lf 8560009904213916385294) (lf 13356277955) (lf 13356277955)) (lf 7315693613) (lf 3441021))) (node (node (node (lf 1155205) (lf 125351037239303) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 1022425977131155478) (lf 11745468587) (lf 11745468587)) (node (lf 1071970524325265550) (lf 8560145016600784257046) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121147479)) (node (node (lf 5301985295) (lf 98962489688116) (lf 5301985295) (lf 5301985295)) (node (lf 97318524526737) (lf 1022431476434206768) (lf 97318524526737) (lf 97318524526737)) (node (lf 12765696388194831515674) (lf 7674737335355692335136) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211529)) (node (node (lf 3825410071) (lf 131955757547606) (lf 3825410071) (lf 3825410071)) (node (lf 136351858458776) (lf 6789122472035066576908) (lf 136351858458776) (lf 136351858458776)) (node (lf 66528037642341) (lf 1153049061915164752) (lf 66528037642341) (lf 66528037642341)) (lf 3293511)) (node (node (lf 1297089471455625232) (lf 9371981942711529554020) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687948871) (lf 1153025967741452302) (lf 56630687948871) (lf 56630687948871)) (lf 16175194343) (lf 11678048302))) (node (node (node (lf 598023) (lf 113261241024556) (lf 598023) (lf 598023)) (node (lf 90673421238059478307602444) (lf 1022425977399590938) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107603027) (lf 7010555466210603302938) (lf 6107603027) (lf 6107603027)) (lf 141303956299993)) (node (node (lf 3288604689) (lf 737334) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 1130512370738184252) (lf 12550840499) (lf 12550840499)) (node (lf 1040475) (lf 7674692301558441803812) (lf 1040475) (lf 1040475)) (lf 3227925)) (node (node (lf 14563942553) (lf 126459138850916) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 1153029266142167052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9150666052579048063144) (lf 3318163)) (node (node (lf 125905692565667) (lf 1022407284762116108) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 8560009907512451268628) (lf 7047028807) (lf 7047028807)) (lf 141303419363505) (lf 1089590))) (node (node (node (lf 1646725) (lf 11677384750) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 1022435873407041568) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839052823) (lf 6494001599448057430048) (lf 5839052823) (lf 5839052823)) (lf 9187586568371679461560)) (node (node (lf 3422724115) (lf 1144039658134208566) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 140754334285892) (lf 103916265447589) (lf 103916265447589)) (node (lf 1876069) (lf 1153025970023153712) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 10805747853) (lf 8412679181188222074958) (lf 10805747853) (lf 10805747853)) (node (lf 4228341815) (lf 8559964868217642598414) (lf 4228341815) (lf 4228341815)) (lf 1941675) (lf 3408241)) (node (node (lf 127004935774371) (lf 1022413881966198798) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638143177) (lf 5903651740395191353366) (lf 15638143177) (lf 15638143177)) (lf 811059) (lf 15301927012))))) (node (node (node (node (node (lf 155655) (lf 16643981319) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 1022435872199081998) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663115) (lf 7674539171474529533974) (lf 1663115) (lf 1663115)) (lf 2007267)) (node (node (lf 1646745) (lf 11677728814) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 1022413883442593828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415255) (lf 8560036935707285307424) (lf 135804250415255) (lf 135804250415255)) (lf 1040507)) (node (node (lf 14161191059) (lf 12483035194) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 140754334302278) (lf 134702322458773) (lf 134702322458773)) (node (lf 130307766132901) (lf 7674692312553558081592) (lf 130307766132901) (lf 130307766132901)) (lf 3408175)) (node (node (lf 1548449) (lf 8855473096552094679118) (lf 1548449) (lf 1548449)) (node (lf 4228309039) (lf 7231817309306648477710) (lf 4228309039) (lf 4228309039)) (lf 1859787) (lf 3391859))) (node (node (node (lf 1204363) (lf 139646903238740) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 1044959918052671508) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 7674593214670058078230) (lf 44535523106831) (lf 44535523106831)) (lf 8121131109)) (node (node (lf 1155085) (lf 12080332852) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 1022424878693253158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103972048106303450790821912) (lf 1153022670414479392) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1153061709118619838)) (node (node (lf 3691192343) (lf 14362001492) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 7231790286609372577804) (lf 31339772813337) (lf 31339772813337)) (node (lf 135805189808295) (lf 1153030369009254462) (lf 135805189808295) (lf 135805189808295)) (lf 3440955)) (node (node (lf 4228079639) (lf 9150611998930776129622) (lf 4228079639) (lf 4228079639)) (node (lf 8338874188302428700867) (lf 7305658328797149446158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941733) (lf 8926167047))) (node (node (node (lf 122887) (lf 1035953267547095140) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 140752723296278) (lf 12550791339) (lf 12550791339)) (node (lf 12396716465226540187664) (lf 6493974574551758274586) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17114800375)) (node (node (lf 927820697673220230) (lf 8486529193584326639668) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833297) (lf 1022420481854636088) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510272591) (lf 1153040262600785952) (lf 6510272591) (lf 6510272591)) (lf 3178765)) (node (node (lf 3825475609) (lf 15435874394) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 8560009903114404757516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 108807751488355205353373736) (lf 3342673)) (node (node (lf 12013838499) (lf 9372026979807314968678) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1153049057485979662) (lf 118211393151171) (lf 118211393151171)) (lf 16040911055) (lf 12080021511))) (node (node (node (lf 598041) (lf 125355869110316) (lf 598041) (lf 598041)) (node (lf 103915728511117) (lf 140754333941786) (lf 103915728511117) (lf 103915728511117)) (node (lf 46734814781461) (lf 1153022670011826202) (lf 46734814781461) (lf 46734814781461)) (lf 141303956283577)) (node (node (lf 11879456911) (lf 16643981366) (lf 11879456911) (lf 11879456911)) (node (lf 837768498751226002) (lf 140752723607612) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510288929) (lf 7674674288259443916838) (lf 6510288929) (lf 6510288929)) (lf 3326231)) (node (node (lf 12550627467) (lf 136354877866086) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 1153002877996924942) (lf 33539064504365) (lf 33539064504365)) (lf 909421) (lf 3408231)) (node (node (lf 6641602578041397330052) (lf 1022424876948422668) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 7010510426915794632724) (lf 7047094345) (lf 7047094345)) (lf 141303419314385) (lf 139647037456438)))) (node (node (node (node (lf 286731) (lf 17046683653) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 1022399588717477908) (lf 3825541159) (lf 3825541159)) (node (lf 1663173) (lf 6493974572352735019030) (lf 1663173) (lf 1663173)) (lf 2023651)) (node (node (lf 1006739467) (lf 139649654702126) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 1022425978070679588) (lf 97318524510351) (lf 97318524510351)) (node (lf 972895731106496662) (lf 7010555469509138186272) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056379)) (node (node (lf 12013756563) (lf 139650460008506) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 140754334384208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705543946405) (lf 1153030368606601272) (lf 134705543946405) (lf 134705543946405)) (lf 3244337)) (node (node (lf 846764701211852940) (lf 139646433230932) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200551866543) (lf 6493974567954688507918) (lf 140200551866543) (lf 140200551866543)) (lf 1663147) (lf 3424633))) (node (node (node (lf 1597587) (lf 1117010364392734806) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 1022405086409916438) (lf 15637815465) (lf 15637815465)) (node (lf 114912858267791) (lf 7674638250666331865110) (lf 114912858267791) (lf 114912858267791)) (lf 8389566549)) (node (node (lf 1206988890464952324) (lf 131953475846196) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1450033) (lf 1044959919260631078) (lf 1450033) (lf 1450033)) (node (lf 136903762043033) (lf 1153024869437767712) (lf 136903762043033) (lf 136903762043033)) (lf 17249059064)) (node (node (lf 83573018345606) (lf 16643981396) (lf 83573018345606) (lf 83573018345606)) (node (lf 11511025036863824265240) (lf 5903651734897633214476) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076870067985174806694) (lf 1153030369411907652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 516123) (lf 1035953265466703968) (lf 516123) (lf 516123)) (node (lf 11953940559313576148996) (lf 7305703364793423233038) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8523751535) (lf 11543830572))) (node (node (node (lf 1171591) (lf 1144040758250029158) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 1022407285701640218) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 7674566195271317061658) (lf 14027448465) (lf 14027448465)) (lf 17114783959)) (node (node (lf 1140973581) (lf 8855473082258443518004) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026295952) (lf 1022435875017654328) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 794703) (lf 6789194542823244169252) (lf 794703) (lf 794703)) (lf 3293453)) (node (node (lf 10805780631) (lf 17046683738) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 7674638245168773726220) (lf 105016045559987) (lf 105016045559987)) (lf 132506789404841) (lf 3211609)) (node (node (lf 55528894341157) (lf 124807724097604) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 6493947549655459119124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974385) (lf 1026919677798285319))) (node (node (node (lf 1187975) (lf 11543740460) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1022418281220735008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486623764) (lf 1153035864151556122) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 141303956185305)) (node (node (lf 14026940557) (lf 125351037141046) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 1044959920871243838) (lf 31339638464533) (lf 31339638464533)) (node (lf 827491) (lf 7231979452087373643814) (lf 827491) (lf 827491)) (lf 3178789)) (node (node (lf 12684894363) (lf 16107143280) (lf 12684894363) (lf 12684894363)) (node (lf 103916399665325) (lf 6493929531958414721038) (lf 103916399665325) (lf 103916399665325)) (lf 811083) (lf 3260777)) (node (node (lf 8412526040113757855876) (lf 1044959917515800588) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270279) (lf 7674674278363839266836) (lf 14564270279) (lf 14564270279)) (lf 9445818464107210014928) (lf 14362386518)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113258758045774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1022408384810631188) (lf 7046766629) (lf 7046766629)) (node (lf 1941713) (lf 7231844335302459260950) (lf 1941713) (lf 1941713)) (lf 2056403)) (node (node (lf 11476770955) (lf 8855364992568851546158) (lf 11476770955) (lf 11476770955)) (node (lf 131404458762415) (lf 140752723410980) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108003719927611542) (lf 8560081971703559094304) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711436586065690684)) (node (node (lf 10182836929063844724740) (lf 117661569302606) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 140754334449752) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003074083391570215076) (lf 1153040264211398712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567)) (node (node (lf 270363) (lf 1144050653250650196) (lf 270363) (lf 270363)) (node (lf 139650796044462) (lf 7231844330904412749838) (lf 139650796044462) (lf 139650796044462)) (lf 8389533805) (lf 3375485))) (node (node (node (lf 172037) (lf 126452897726554) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 1022418280549646358) (lf 3154485291) (lf 3154485291)) (node (lf 8781587041621250719886) (lf 1153022669743390742) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16712114357)) (node (node (lf 11611021453) (lf 8486430114392524308532) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 1022420481317765168) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1117012018962432152) (lf 7674728328156437577760) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3416479)) (node (node (lf 1253401) (lf 14362083414) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 6051252709085342334988) (lf 136901614280857) (lf 136901614280857)) (node (lf 57731273498697) (lf 1153040265150922822) (lf 57731273498697) (lf 57731273498697)) (lf 3342661)) (node (node (lf 516111) (lf 126452159529056) (lf 516111) (lf 516111)) (node (lf 15369576645) (lf 1153022669206519822) (lf 15369576645) (lf 15369576645)) (lf 7449927727) (lf 1144008872278605868))) (node (node (node (lf 57349) (lf 8486313016404165951532) (lf 57349) (lf 57349)) (node (lf 33538124849165) (lf 1022420479841370138) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948497) (lf 8560036932408750424090) (lf 16174948497) (lf 16174948497)) (lf 13872496543863466164312)) (node (node (lf 2214731789) (lf 12482723894) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1022421581634715708) (lf 3959857203) (lf 3959857203)) (node (lf 745559) (lf 6936804524210208047140) (lf 745559) (lf 745559)) (lf 3244303)) (node (node (lf 12416393365) (lf 16643981408) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 1153025967607234572) (lf 105015911276699) (lf 105015911276699)) (lf 136905372803273) (lf 3359067)) (node (node (lf 88255274414894044026257412) (lf 1022399588180606988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 6936696429023057936404) (lf 4899528773) (lf 4899528773)) (lf 13577312605488510795824) (lf 1144013269854748677))) (node (node (node (lf 1187973) (lf 8855473077860397006892) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 1022424878290599968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973401671) (lf 7231862355198526914592) (lf 5973401671) (lf 5973401671)) (lf 9445854497302812360920)) (node (node (lf 1204243) (lf 1117010363385823286) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1022435875822960708) (lf 101716973740181) (lf 101716973740181)) (node (lf 1892579) (lf 8560118009296671146032) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 12684845197) (lf 17046683772) (lf 12684845197) (lf 12684845197)) (node (lf 103916332548268) (lf 7231799294908138962958) (lf 103916332548268) (lf 103916332548268)) (lf 1958125) (lf 3457387)) (node (node (lf 88859811084653856798556166) (lf 1022399588314824718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 7674692292762348781588) (lf 15638012101) (lf 15638012101)) (lf 9445818464106941382832) (lf 1089632)))) (node (node (node (node (lf 1138823) (lf 9060434004) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 1022424877485293588) (lf 11342766245) (lf 11342766245)) (node (lf 1941645) (lf 1153009475603660822) (lf 1941645) (lf 1941645)) (lf 1728691)) (node (node (lf 13624270987) (lf 1116991671687888948) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 1022420480646676518) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526963769431) (lf 7231952427191074488352) (lf 66526963769431) (lf 66526963769431)) (lf 141304358953151)) (node (node (lf 12147925139) (lf 126457662455886) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 6493893502061884063756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 108203214782563847118798886) (lf 1153030368875036732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277113)) (node (node (lf 4228128783) (lf 1144031961552732246) (lf 4228128783) (lf 4228128783)) (node (lf 14161584323) (lf 1153009475066789902) (lf 14161584323) (lf 14161584323)) (lf 8389500973) (lf 3473789))) (node (node (node (lf 1220741) (lf 125353386082400) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 1022431474689376278) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 1153025968278323222) (lf 1712209) (lf 1712209)) (lf 8121147447)) (node (node (lf 81605370723237347941498886) (lf 1026919677798645812) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030849709) (lf 1022435874480783408) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510305367) (lf 8560181050895361425440) (lf 6510305367) (lf 6510305367)) (lf 3227913)) (node (node (lf 5972893719) (lf 136353804124246) (lf 5972893719) (lf 5972893719)) (node (lf 1116994424494424216) (lf 7231844329804901122060) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 62129454227529) (lf 3342663)) (node (node (lf 10805772432) (lf 9372026978707803340900) (lf 10805772432) (lf 10805772432)) (node (lf 98530627489893313900199942) (lf 1153029266276384782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17114734831) (lf 963865986829303854))) (node (node (node (lf 204817) (lf 11543412780) (lf 204817) (lf 204817)) (node (lf 103915728511147) (lf 1022431474957811738) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430134467) (lf 7231916395095520575514) (lf 14430134467) (lf 14430134467)) (lf 136905775456473)) (node (node (lf 5436088337) (lf 786486) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 1022431477239513148) (lf 12148170915) (lf 12148170915)) (node (lf 8523538511) (lf 1153024869706203172) (lf 8523538511) (lf 8523538511)) (lf 3277077)) (node (node (lf 14564139161) (lf 131956697071716) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 1153035863212032012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8855486620552901755048) (lf 3375461)) (node (node (lf 125906229436579) (lf 1022408384273760268) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 1153009475469443092) (lf 5436416069) (lf 5436416069)) (lf 132507191877809) (lf 1105974))) (node (node (node (lf 1253521) (lf 102266258800686) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1044959918857977888) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 6789149504627947126816) (lf 119311441748167) (lf 119311441748167)) (lf 9445854497302006923448)) (node (node (lf 5570207763) (lf 1117019159478976566) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447573) (lf 1022431477910601798) (lf 103916265447573) (lf 103916265447573)) (node (lf 57731139018789) (lf 7674737344151785357360) (lf 57731139018789) (lf 57731139018789)) (lf 3309863)) (node (node (lf 12684894357) (lf 9371909873022863589454) (lf 12684894357) (lf 12684894357)) (node (lf 69823216705591) (lf 1153003977508569102) (lf 69823216705591) (lf 69823216705591)) (lf 1958115) (lf 3441009)) (node (node (lf 783718705347707014) (lf 1022420479036063758) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 6493947550754970746902) (lf 1663051) (lf 1663051)) (lf 679987) (lf 15436128358))))))
set_option maxRecDepth 524288 in
private def p23320 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x267c2638982899313242668978901b054c09744bb901a1a3434784bb12ed1c5e3c88716901b371457847898f221e2430046d38f261b4a3f5c68d0b1a16043478777872a0a92394c39315e112ee25d890c8c831e5436445b582ba15d6078808a89770dfc4744267816e25f430a860d0b0218142f885ef0cf220d411680f504ce15d40458d6d00aa14ac25d884c84cf099c2bac04100862c6c54c84ff15f9099e316859b01ea18143068679106a13bc13344bb96362acc28d8b0684cf160430a860d1ada14ac116808b0d1a1a0c34788150fd61fd440085b50c82099c15f87af04720dac3ef82d91b0a1ca439387830f221ddc3c4857509761802133c68d102a1a3c3f587bd07060e4c3ef81f3154902de4be86150c1a1604347860504ce20cc05b85510be217bc28886790a2608b407a8043011635b402a852b101a1fac400883b06d60da43d781e50f9120ee5728aa10a362b7205bc97d0b0202dc41d822d0ab217c24bec60d0b0218142ab85ef107f0fe433b483b9066099c4be89630d1e2ba441d82c7107d25f641982670b1a160434785f512c62ba441d80ef04ea20fe484836b10cd20ee3fd87fd011520e6079808a816f20cc133860d0c0a19e42ac855715d220e405b836912c520e63478908816f186430288ab061a258c01f858d06d61ff4433808b058e02dc13a483384ce1864306868f0c0a20d42a88ae9106619ec56a8159061a28ac17688aa906715444b18551106520d630686050cee057c33c48339aaa0da448442679b9e181430682670cf2155c2ac8dbb0b02173c41a897d106617d458786f101be20ec41c883f0116039c6e8899b8852283241dc4e9161d20ce2ab85591076115c26188329077115c41d497d906a181430682670cf215342ab867b1b76173c03c8071095e054c0ac8a49145600dc6eb844d07a62c1c4be847d1335375e58780df1ba237562118dd387a610945834dd1961e162c0bd818d14ce27cc2108091077202ac1ce86c9160e1e541ec8741088d20d66dd868d12c920ce41a8833011525f626a84d912f920ee41d883f011536f603581d313a3355c35e426784ce19d46dd89d11b79373e0c38a829b7b16042fa8b17125a062c515846b08262bf2360c6c102321de436f49d19b76099c2f586f113a2258c1b28dbc9b8f371c35f4dcd87ca052427584ab1b97112c6e4c7511b8f1e2c3a14dbd8cea15342ab82310a621a0c3fe895d1b8e1e8c3cb86950d2e18c46de8d55058e022a6e3c68d12ca19042da89450c2e18343b2851d0776135424689388de3162c021803d0841099e6dd860d0b0218142e786530be217bc33b822d01ea0fe40af8b1b1b8e093c133826313e62a6401a82171b92151c3b687950de2074c0e18ab30ff635b26e4c3dd07c62c1c57e80550086022a6e3c22d059237143fd858d0b0235b4045804f05593716346868f07291bce3c586f29b7718542c0868f0c0a15446dd85f10a26098c1bb4dc381d2022a6e0c18d04e536fe0af808a9b7b258c2cf88669b77185430686370aa219e417e8512869708e41b5834a867b0dcc19e4db985ca0b8c6c54d8f8d1a172c6c74db78d1a19342e286a49b6b03c40df4db381ea022a395c72f0e5536c63c1876a9b0b1a2c1bf8d849b5f1a2c16c837d068d36b66a387969b5702241684da98c3a16426d3c0e7018d369611683429b47113421b4d7d9afa01aa38ec78b0e391c863ae87209b43148c2b04d9f8b4617ba6cec7770ae9366e2df86a28f33193c35146b78d6e1e626ccc68f048e0e3c2e586ab0c260d8a6cbc68f048e0e3c2e5835b0c261aaa354c5ab0d5135fe12083730d5302e413a44b58b7e1aa2258c06b1afe0cd224ac10902690b36258808709690b2e16680810595123e24a8611091d365620584090065364e1e586510a5e10f421982a101d203126c8c4030d39363e1c786a49b1b13dc27d82008eeb15d43cb87a30ee9362e20384050065362627c84fb00651dee2ea87058f321e6c3be45998b3236242ea87050f461dea34ec5ab1ae11a1e343869c8ed313d42d48d708e13147c38487910ed1362611b82b1050d361e05c82769b0b0b641a347578eae1e8c3cb470b8f061c2a6c1c10102450cce1998d8180d635fe38f8d7d8ef21b026bdc39d079d0c4e020821f038a07aa184c3090c160c4a083c05304420a440ff4105820e04143104d7985ba0d6a64bcd791916087464b4d798432086c6524d77807e055c0454d678a460fc46b34d75838a07a26b9cd7102d132e6110821f04e132de65b8cb907be330a65accb5197e0f5c65c4cb587ba0f8c65a4cb787ce0f8c65b4d718d1e09042c84d6f8b8e100c2c84d6780a6359a6b6c0530446022a6b5c3910b960e526b4c7950e19359e101803107a1359602a83f10115358e66485d11989358613382d09abf13dc346864d0c4135761a083390c6e0c420bec17d03060c426adc6710bd20d0404385629ab30fec33885e70ac5355e3ca86f09aa3087c6a84d55866e15444554d5382b606fa6a8c053038a080a6a7c29100a60884102400180220014000806b077e1aec39cc7930e711ae635c87970d3135361fd808a9a9701fc2594d498b9a10f26a3c7a30e45351616e83109a8713d42884d418f361c9216bc2d7068d0cf6120835e86770cf4042833a9a7f0e741f586350771157603f808505a1156e2ad80890ab9) (q (ReplayFast.packedGroup 6 0x1c8a2dcc0410b711fee0298d8c8fd7010c69f47e984aa09445a547e381c20f640e047dd818a027404f85908f8b01ac08b86db0d791eee62c8c8903262ea23dbcbc7032631c23d9c96f111a0ac443747ab87a213e41d186208f37188408987248ed71624126824b0c421d4622f846100651c962c487248e53051401d87b28e4b161c0528d888e4703a421687088e33181c30786768e13027c06346b98c6a13d4289867904521ae2340c4fb0b1207ac139467f8cfe180c340470182a6054433d46b98cee19e40af83388d331704349c403087116e6039802303d516d65cb8c17034a313228fc5c1089a17d225dc6850d710e4e27885b70c8a07cc28f40b78c5a166c03dc6850d2500764058685008612ec05b801d0e1201ec3fd87c50f56166c31687dd10761fa411c836b0726153440886b91b09153632385b487270b6438487ab06d608e402184bb0ff618b42cd868506f21c8a03dc01d0e12202c02184bb00820ba43fd87ab06da073c394801d0f6e20443238d8e80db1e0c380401d90161a1402184bb007e010400e860709ee187403683930ff61eec3f487ff0f8a166c3168311061e1f741b2832306f60b640f986450d320c7438b879c80db01b403d801d1b1a13dc03b803d00821eec3ff83930f8a1fac1b787dd05921eac0f98a9b13be094c5424393803a13dc3ff87bb00da01ec6c68079007e010417487dd067207cc54e8a1705de2a12133c03f0082287454582ef158d007602184bb007e01b400e804100f602dc13387e30d361d443fd87bb0fd21f1427785b904760e0c0ff87dd0726153432182d90ffe07cc6778ccb09fe147c3b3876b0f361e0c39287191b0a0c741b28323061120ee1b887eb807e010431b8d448fc71fac3a8c03f00821f1431b875084cf010c25d806d003a01ec0ff854d0fc6099c34d807905d201ec19c806d003a07fc01f804107261eec3f487dd0ffe0e0c0f9883a84cf099c3fd483b99ca2f9c1778cca84cf1f743dd87ff03e601b403d801d03fe010413387ab039e33323f1c07900ee06fc05b87e30fd7204432383910b691a56342869485af08ec16b47e380f601dc05b82670592204432385bf0b6a17d43f583510fc51fae01f803d031e0d643f1c40d0b2115362a686490a21097e12f85908f7316f42f847b789ba1fca391c3470d731ae439147b388d625fa3d8c47f0c411d8e173862084cf00f402082668ea30b741b883108e530ddc66f4709807a010415f823d04e51bc62db864503e61c2414446c9839e2a2a35fc20b155d1a0e41d806a8c330a3c14a83628c2f01ac41d80ae84cf090413345b58b7e1a92288c5bd0a5512ee27a86350aa21442133c37304ed02de05b803d0082099c346858d097617ac139844d0c2e16d43db46178b6a1ec426c87b28b6b00f402085b48c1b1e0c3b145b5958a2a6412989f289771bc405b44ab8d1a1a3c14a839688930e2c46b42018f161afc03541c18892371c03540b78fc61814306897d04ce15642c087b90bea02dc25d86170b6a153429884fd0d0618642e78653161e2a0c25586750d92022c257815302b228ac3a88b0707b21fac01b8a4900922b540a38b0f01be16042fa8729049e0afc100803103820ee44268a99042a0bbc42dc06b13a20742426c58b04ca10823f5c62d0b3613bc187830d039a0d9428186930ec21e443ce47298d1e1ca23a8ca2b006e037c30c868f0c0a0f44018839d15fa0f7c10082bf03d20c3c394c3770f7e2ba2100ca4900922b540a3820115660c6410783328d93039c1618a0d0d1a1a3c0cf872889572c3c302860d0b6a2a0c06f86530cf62c5c1f2814909d611243a187410f161e543a886c9095612a423987eb07a20e7457e803b08d628ac6bb818901ce27cc506808f01551fae23b8b068fc71814306897d04ce15642c087b90bea185c2da854d0b9e194c2118b0f1506037c3f18b17029213ac6e98b0f162e0f942398dcb09511f8e58787e3095e022c073899a8fc7375458747e1852208022dac5b50aea19ea372c7930dc915d60ad85748c2f16042c5804f00aa10dc3f086750fc61fac30b47878f361e1c30047eb961e2c1c2138a0c8c2f185c02880550c1a124c40c8b1708f62c1a3f1c05114911f862c5804f0b02015421b80510d1a1f8452487e306322b523f1c05315651f863f187e109b21f9a3dcc0b704ce25f442687b88f7f1efc42d836910a51efe1b5836d11411ee630686050f7219ec2f5854d0ab213f45628b170f7e022c6bb8137066e056c0a88a2b1506292401b80f901ba01244cc87eb04060c4c0188a990772084c57e83e108d61b06360806a93331a34347820507262acc578831b04fa21f23dfcb17158a185c306858d0b020144027805300aa29245068ab3054e2c1c249827f08f61efa4bfc97902321d3c36dc7950db521364be80b704ce12ec3dc85eb0a62033407780f301d221324bdc6c91ad20ae24bcc3e109552136316859b09de1a0c5628b17150627cc5068149006a023c02386910f3e1e0c3b185030a02084c12983e100d602a441dc6410d7920ce37581bc8f73115c33a85eb0ab211344198581009e163402982a700a22b545628a49141a2acc18c827f0f7120ce04584af0d1a20cc41ac835097e1304261897e906b20d44c284d3134520d626a84d912f520ce34688331356137e4c084df133120ce34684c9099b) (ReplayFast.packedGroup 6 0x10d621a843a8ddf171435546bd8d7a1bfc15a453b809600e40e1853b03ee1b0c37786b50a7e074a72ec3ad1cb71cb43684d5b87f60fe404480871ab60d02700c0851c0139661f883d29be717243494dbd8b5637ca371c72d0dc514ee01c853b0a6636f272bc0890102116272ac533075d394e33a85628ef7165c3bd4e5187ba0802727c089059d39360a68d3e9c97085401c8049027a35f2724c50d0771043e08786209c8f071c0f546f7843e07fa033c06700c601a40e886f70dc21b3c722c117001a02a2701c06700c6003c0098e029c8711cc2594e418dee1b3a71fc6cb0151380e0548e03023138f607d81189c771b6c08c4e39801a02aa71bc6f70dc138d604780be9c6719040554e318126038c0634e2f844e07aa3bdc77b0d2138b611481e890df03c46a941c187ca13ac06f81c08f7f1a3c1b3c7bf116221bc1b3890c9c57034c0688c929c53037c06a8b8e97c700dc01d803917c5389e1f28b0a9c4b055c1884e2396022ab428d8b108957039c14a84ab0f151c4e35e87130a8d38860a883409c3f33bc34a4e1d80fe0d0270dc0930189386604383408f2b0fac3ca4e1783860742132c26503d1385651382f11529384e6a183b70f29384614a80e7059136a634782470b9a36a41b04e0f829e04ca706c0e50191382e0d28b949c13091c6f64e07842e35f2702c62f15e1380e36686de9c0301fc1674dff848e0d8a6fec1090261379e1238de7162d37ee120837306b537e62e38651079614a26fbc3fd0ac90b5e1b482d69beb08f413a4df3847a16426f8c5cb071e1aaa6f7c1e5062136161b882dd1b0a374a6f6c3711099374e1b88dd29bd70b743b5884c9bd3089c1674de782f60d8a6f2c76b06c135e62e38d789bc718e46a14de186c605ec1ad4ddf8c8e1a9a6eec0930065376e2cf86908c9319242974dd983ca144a6ebc6510a55375627886450f11374e16e835c9ba309341af4dcf8a6214aa6e6c41b0b21372e09a849502160d726e3c6010f2d37160448085097136ee0a981329b4f088c1024d9d82b60d026cdc2dd061931361b98c4c84db09b42c84d93829e04ba6c6c6db0d75361e16e86209b0b0d8412383988f4b1e9435b86909b07166c31686909aff02740654d7b848221326bcc3cb086535d632685c50d4535a60e381e69acf171432683ef07fa14a26b0c22503fd356e33b8637067135661d6872d00d50ede2d383b71a85355604d80c49a7f04040974cef8d6e1e32672c109199b05440974ccb8462157a313c6270a6a1962626c24106c12f9e1b88360972f08b419c4b4b8d7a1bec0fa42ab85520aac1228202962f091c1ad4b0f8136032a57ec6bd0dfe0ada578c59f00f5266e04d899a95cb026c0634add8b962b5632386a29567172c3cc4aa581d20322550c5c90f312a6611381ee93e708bc2af49d1821204ba4d1c6290942195a4cfc6bd0dfe0ae23f1c48f091a118409747e18c8e1f762e486a28f47039c06444358b0610d23cac39d07a11e4e24e86568f23171c6c9478f809a1f8a30bc0350c2d1e2e02787dc8d0313d4340459985621662378c4f10de11e1606f8dcc8f0708b46ad46198d1e186216bc68b05ad1e0602987e08aeb08b42ba434b8d160d2a3bcc15106711dce2d58d868edf03b46b0450189de140208bc037022d1476278851c83af00e40eb41d38072074a0eac03903a9074601c81d0875f00ec1d743ad80760eb21d8c03b076102b601a80ac815300d405440ab806a02aa057c035015d04b6024812c823700dc08d40bf808e02fa0fbc04b03ed07e602581f883eb012c0fa411d806e04721d9c03b0765076601c81d883f7012c0fd4119806e04621e0c04d07810f0e02683c2877f01341df46018f4618023b2c7a30ec91cd63bc87348deb1de437a46cd8ef21b323a2c7790edd1c463bc87108e771de43a240178f16005a399c78b0e651b763c586dc8e5f1e2c39d47038e5e1c0a3b8c7831b391d863c187808ebb1e443c747158f221c523a5c7910e951cde3c887608e5b1cb439b47558e5a1dca3a3c72d0ea91cfe39687468e631cb439f47138eba1dc237fc75d0e251bee3ae86fe8def1d7437b46c58f2a1cc2361c7930df518063c2860080d71b1403546bd8d8601aa35dc6bd00d51ad635d806a802f1ad400b43478d160d1a1a6c68b06990d2634583488d231a1434846978d0a1a5a25ec6890979140e27785028a0b13bc2824709809e1c22406c05110191536346854c9337013c6d3451189ee144234cc44d0d31147e2d1851e933316ac6bf433d8d1e0cf225ac68d096925fe3468d9a8f331a343cc497d807e360a4b7c0551af512560288494909b1a3c6bc483b843e35d2405c2251acd1ffe1188d5883ff014c0ff420380a6080a103c053040d0f4602a83d0879f01541e743cd80aa0f321e9c05507a51a9e34686a68d4b1a3435246a38d1a1a8a355c68d0d550816029820483d301040f443638d1e0d8a0e5c4fb03950e9e27c83a68197013c065452f89ee14ba098c051026104d602881348267014409940c9809e0322062c04f0189031e02780c6824700fc091412f80a204ba289c4f50a25145627a85148a5b13dc296452b89ee14aa294c4f70a51079e02081e683df01040f741eb808207aa0f6c04103d90ee602183b886b71a3c1ad435d8d1e0d721afc68f06bd0d8634783608a2f13d428b4723809e))) (q (ReplayFast.packedGroup 6 0x2a2456382f114351e3e2bf858708662a6c0dc8ab515a22b3456585d109d21e3a76ec0d114093b6e20c8eb49db309dc76082749daf174453d4ed59426051453e4eb981b602ba4aec2ed0286045a465c53912b9232627a84f7118f231c465853911913ad675a8af907be2c2a35fceb90d7e2a52769c2f11c2d3b462f4855a9c3338642b04ecf829205045124ecd9972080a765c0e31c353b26020803d04ed3b1e38f83349d8b035c761c09101513b0627a84fb1c5d3afe0ac84b891ab03840698a0491a323544684ebd9d7a28741758a149d7b0bb41778a8a9d772b7c2758ae09c4b0cec71283409d73085c1088a849d6f00ec01c8a8c9d6b0f9c1f18af490b7070c42d4eaf9d5e1aea759c0d701be27aa758c2010d761b2c722c6db1c893abe36d811c931b21444c64ead806e00ec50f4eab81ce0a541674ea18afe161c2198ea09d530c042874989961613ac588467f80aa162427b84f907da0f4420c827704ea010411480f50cfe2624045481d8ba2207254dca9b158208345574a9b8436084454d469b80961a6c5574ea79d4a29f42728a7a9d4b13a42738b089d4728942758a22930f057c1f784b88f1f109401b84f7130e29ac54d81410f1d3a8627b8a271446286450b85d11442261e212851b130d3a6e510847b141d3a6607d87288687020403f83429d2f021c044834292cf14cc4b348d58a6623524dac3d90d7526c627a84f70462158404383428a1f13d427d850e935f26c44d7853d136926c629a85391361295652a8a4f05de2842731c42f079d376627f8a769b4301340248a3c931703744cf498982a2212a428c4f509ee262c29a89889097183c30d849090872c6458a865515a5210627b84fb040515ce2b984bc907f13d427d822b03d520f657d846b162920ae53b846b14f9209627a84f90771208e03b808101de03d4340481d84fe1af2405c6410151201e58a8b0d09d62a023eac319145d12de01f84b68f9f2a5451382ef15a11e9e54484ff15911a6e27a84f7107a210429988428cff057c045822d045209ca335c60f0c0e0fec41f450f845207aa26fc69b106a137a284ca6f14d20bbc50944b7820602546c443c589ea13dc04380850abd0cfe1fd85eb060f03d422c43038c72376202ec04900ba2dfa111c3131d32087e2d48d4280bb088c0268bc1060612145e283c5060e2d9c02e8bbf0fd60e7429286390a12143c5e3405d860e2d9c1e2804d17820c0c2428bc508e6088c0258ba908d61e9c02e87cb043e12dc27e8313174613fc1778bc7176e19ac19f421f80a2139c2728b9f1786053c079808b1ada087c5db82ef17450176235800b000e016c02e82e91cc6046a293c73507590c1e1e2804d17820c0c2428bc50446012c5d4897d060e0c1431b863917462edc2928bbf0a4e2f1c1128da08a4f195427f884a8a4b0e741dc43c5809a2f041818485178a11cc111804b17520f141f883ed07d635445e38bc3177e2e8c27284ff096e11ac5b3897d0c7220f225bc00b00b6017425283b10e6a1d4a181c22300962ea40268bc110162f1c25b8bc50606021c04483eb02622efc016810104062d9c292846b104a19541a08bb6860712dc5e2804d1782012c5d4880b178e04d4111804d178200bc016810107a22d9c292850f0c720ee45df846b104a208c32a84ff176e0c0c5d1450f8446012c5d4833f176e195441287d508d60bbc5df8ba30a1e0ee2292c04d1782012c5d485250c0618dc3f586351d2e2efc5d1846b09fe208a25bc04d1782012c5d4880b178e088c0a983ef026212dc08086370fd619b431a8b67177e2edc1898ba305de13fc3e7422380962ea40268bc1141a282c1118153090a0fbc098802f1ce2149c1e845239ce204ba28ac48909161882111cbc500962ea40268bc1141a282c28a8489091618840e48523040608941118bc70cee2edc32a88068a4701345e08a0b141a122c7388bc500962ea41e585231d3635d45e3867f0caa33345db467f90a2138c40e451580962ea40268bc10a2a149c5058a0d1ce204d228acbc500962ea40268bc10f2a2efc33f8d5110162e8c28a8bc709fe208c415849d109519fe4058ea102a219fa750c131101600b433f8e9f8446080a74ec101029a04c274dc5230a4e19da4bec14d12f93a660e281e68a5b0884117852c9d2f07ac189822b0a553a56171824b06b535862978d610a513a4e28b822b1a853a462d383b50a2d3a3e2d582768d0f03b407a84208bcb17942ef85908c87190c34345f9880611346bc45f78bf215dc2fb4d178652345a743c3cb1bf23a1c24b852f101a089401681fe8a77085c29d4e8d877610fc2194e8b82a204ca3b2c7650f2d3a2603f812e9d0f0f2c328848c906708044194d6f89ee35ba742c0d9056602a4320870c9d0716fc3cc4e8182ba39fe07981be9cfb0b8408f830c9cf7184433e4e798c620da403d4dd98b5237626f5c68f1bd539de31786909ceb156400e808a8cbf042c08686690cbe1882739c2ef03a139c6086810b0c4139be20185cd1b79398673086b49cdb11ac07c811a8c9315dc2c184208acb157c32485648823107c20885909cd70b8c12583609cd3045c1978e678e421b82732c3d707360464731c6e307590cfe0a88223067d398636181f504f6031272fc0d7006a012407c86c08dcf1cc437348bb88d60e6c1d6443b822a0bbc235830f1175) (q (ReplayFast.packedGroup 6 0x2ee27d7c36b1f5e38122ddc4010b753eee2c282749f7316846a14fb7876a0e9a4c3c491130e125a7dac36b1c090b5e1c082d69f67181c27a883b06153ec6327862080f708e403d4faf9b5a0d2a17cc2f90c41194635386510d553586020803f062119462df86b287970f2c32885c71ac13eb62e0844d0be526067d684e309ba26027d6c9ab09b626127d5cbbb034232ba7d4cd231a3a11ac5fd4fa782f2108273cc5c31cf13e963048496891f1244247845f079d3e8e28f82950d31393e0418e4e9f432eec0d98c389f3f0dd47cc4f9d85ba0dc47c84f9b889a100c2104f99857e08f43544f9786ea0b741208d710ee6076c6dc4f9582ba06fa7c9c23d0ee53e461c78b169f1f171429445178086010428b4f8d8c9e12327c5c0e50f153e260378032893b12742b78f7f9efe11b27c3c1511b491d5e3ab8d829f0b192c31b82dd0ed62f9a1d7c4ff075d3d3631a8f4c9cf7182473d4be785ba2f9a7c1c3e704013e062e684389eff14c41d48d429efb169c72d45bb8b761dc27aec05300aa14ba6e7c58f04e51e4e2d38d428ec703ec08b475b805e00c43b1472780620ed47a6456f8c5215ba31ec6291eb915be31e8792897b1c9c25e856f0f110a1e3858761050e17540f88dce8eb31714326852a8ae31a2c3ac875b0f121cac2b8834c9ef72e740d98c1c9ef315ec2c782769eef06845d64f75805e05a27b9c10f02d137be31c8dee8a2319442884f71810a01fc164417382e609da7b7cc470352303a7b6c22d05913dae0ed82769737306c0d98b9a97232e4c0d98c1296e706745b94b7196e230440d98b9096e306740d08b709ed311ac6484b65979206cc5b24f67963a06cc5954d7b86de35ea70ec0811c390d7e123835e939314f44e44dff871e37fa7b2cccd025e04841864f63845a0d027b0c3f507713d7e035873f08893d7631e849d0cb53d6e0ac8122879301541e480329eb3054c0984f57845e0b427aac53913793d4e22e84bc9ea303d416843a5874a118a749c80d092d158e74985631a853d3e15680e705a13d3628b8e9303cd3d2e58780cb013a0d823d2ce8b0266053418645038b3618b428143a380620e8c3d24daf85ba313203dc07b1b5a36ba747c535072539e611e85a50b210fc61f883cc9c5f16ac7478e2f04e91c0e38187a085af39e46d682d69e8b14cc1c94e75865218fc32c467f8af219fa6f2c5571ce91e463478de48b1713dc3c840a38b16028a321c5970c85129e0a284a69ab30f5c6ac456b841615aa17bc15705ed39a60a18e68838305240e0476b8d1e1daa3d5c0550f553a461ba8e909e7b0f947a24e5f8276397a709c5a71c251a062bc86808b3316cc2cc47a58b8a1e9241cc1431e790fae028883884bb050c12e439d87d60e72769c20b1da522ee1ed88ba9cdb04fc7364e73842a39ca729c2311ca5189e31d86269e2b08ac78a4e178416385a411c579104511262bc84489c6b033c71a4265844e0992715c0d51c5538a60708e288f0308843c0476f845a1dba071c0e31e950176023805c8a4b0fac2924f3987ea2092377c64d0ddd25be1f5896e9077010441d47a58c9a3582051c10f014605a2321c7a50c850b861708f389b73362c6dc816506c137d615f8df49e67191c79945538aa60eda748c63903ca1dcc7488243047e00cc170811f062136fe1168dbe9e4b3c941dc4f1587ee3c527a5c0931c6217340624f49809204fc1004de383ce378c0f441d3842213fc0e181d29cb718d4289406980d201840578e5b075d3d1e00880be9e8b139421484449e8716942f943ad80761ccc100800b07593d060738d549e7f16142c7843c96e706845b94e039c06019a79ec2ef023935361178d4c9e77028c05085909e730b7c01946f7838a1bda79bc5c108063cd62d185909073053c41c4f338d5a25fa6c3c68f1b0d35c66268d711e63059c0b28d888e0b1c142eb4f2f89f213dc30d860f091a3cb61f683ce9e571e7c30685049c7b19047844111879a38f41e8410f8222043a793c08f1e4d3ca60428081037d3c9e06780aa9e4b169c2894f2380760f7c6be4f2187de022a78fc2a11aa93c76332865d1ce13c6e0488f0a9e33024406d86831e153c5e177833484f3057425c426f84de15f413c4e3b87fa12e2373c12d0dce0f0a253c4a71c761d3a78ac50d0ac13c4e0de8e450dd13c461fb83b89e1f0fc41e8421f83ce087c0f54f0d87ea12ca785c0db01553c2604880aa9e0f193c7204f058462022a781ceff17553c060ae8eff81ca06fa2a6c6ad0a993bf61f783cc9df708ac6b24e51809a394200dc01b0042022a00cc019003e022a722c6411c893be6733811c9def01fc04184b88e831d0c3a086dd0c8238e408b4d59809a0e6c6ac43058462158217bc12305ee0c14310439d873a1e541e68e3d8b8e14aa04cc1411c79025e04b80990b2139261fb8e488d8300dc3604ef584d20b2a779c08f015137f60a98dfc885b10b421885909c83172435546fb851e0a642c8456b815a390470b425d81f60bbc08b425984b215ac12e450b8a160c4a0fcc6fb03f13bc60418081077200c40f54eef821220326a5c0831a953bb610581c303a9353607a8d4c9dd711ec5224ee992a214cc4a94ee789ce388a772c4e716213b8e04d8d889db329842758a5e8893162476c4385870a243c1be88ea870b0e142244ee1959a13ac5674edf9d7a) (ReplayFast.packedGroup 6 0xc341148d9c8b8f363c1654567812a00ca25dc5ff0bf615b42b384ba8b17016c020803f061d135e02d8e7d023e38b46a244cd906a1332190c4030b15016e26b863b0642132c26a40178dba005c02d8116898f12fc26388ec8643171c26b863b09aa0c84401432b88060caa190c32104f6188c31c86370c061f723aeccb90409171e31d84d7098a135211bc23712050c8631d84d70642171c11bc23711b5171e19086230c06240c6f88882864321ac190863b09ae1354262863b09ae237411b89048643188c7ce875d0c76135c26a83210c12180c26784c51122171c44d486b911a188c31d84d71f3a243411b88e88fdf00240e8454180961892280c3ab0a8214023eec7dd129a1aca1a5c36b069636b405b463b9252131449545a58b4a37d2190c63b06411d5e0c684208c47135c311831f863e23aa1c4c4cf13050e0e1c183888c47135c31184d109a90e261c488d68c47134449543c7878e10ca26bc4d709a2250226bc63712ea239c26b86370982255a26bc63710d61fbc3ae863909ae268c3ab892f02c6188c30386051ea613141ff88f91cf201ec43944d789ae1fbc31c86370c0e18144d089bf12223cdc4a6829f0d3126fe3f786390c6e0e3c4d1c94d12412686783892089af18dc26284d7134125ce041895f810e06fa4a6c44d0806170434c84331d9614942b449258dea1c7a246c6090c063a4c24648e78c6e252a3f7c63711ce1fbc1c587ef10d6188c31b8fc912d91fbe492863712421fbc31b86030d661f724a0c63712ad249631b84db129521ae31b897290b738046da47ef8c6e25d218ec53306391d7631b863912c21d7431c892c8ecb165c73b45c78b8e3a1a2f0c5e10b211d7626a84c50c72251229cc5390a662702393c5c908651c5e1f783d08e173cec7b9469181e20b4232cc3fb1e0918f632386aa8c4b082c42d458d826604bc3258e708adf0fd4021804f01ce36fa08dc14501f6046a24ec1f312d50c7e4bb831f129e13044ad445b873237ea18fc9250ca61abc18f890f0c4a100c2c6879d0eba1d2c2b7853108b611342e08d9e88b714c44b885f90a72169c499896b1bf2250424e863d0c72116a2c6c6911bb6360c2cb887112ca25c42e087688adf189418f890f0c7e1e7c3ce860d1b621d742c6865911660c8c1b8856f0afa169c5f389650a0607340ba83088adf0c7c487858d11660dc4201868f102a20442b782470b9a36a479885908adf0c7c487868f111e0e4c4b58d6f04960f2c4a0856f12651a2e3418ec48cb70da4459462b89ea3efa313c61d1f650ebe1f183ae8bfb169c39345a181aa3cf22b4c5a31f35145e1fe8e5289e3012c730443b864610ea25ec5a30be10c7e11b831f126511be29a89be88b70ca4459437b8c9a3e3a196c53d11950cae226843280f7167c03d42438d4635ac3534237846e116c22e8243126908de314894d079218ac31f868b05b2371c1218653059a08dc278856916261a44359879d0b9e1d2c3ae846f08da196c32b83e3065a0cac2a1876d0db6045c07b80f9026a290211bc2370c5225341e4862b0c7e1a2c16c8dc704861e243ce8ddb0e1612f425f894506f6229a25ec9390fde1fc44528e9110c10dee2d0837a8793128426a437b8c72128431487870bf90d361be834c8643360c29a895e863b16b42e942438c522534313886b046e128431585bf097a193c31f865305b21a2c3fa87f3114e33bc442837b1f8e218c1ba8517128a371c6c187650f3a251c38b875d063a268c19185310a5607c437b83210ee60c24092823f0486048408f83c899df12f4314894d10d608dc250862b114e0b641be8fc71f3e218a4a6c4bd1299257e67789a28ecb360c3b28e8e90d7189c25e8653046e1acc5508803899e24623a4c1530a451c2e34886951bb6165c1b488051006257c4578e9110d51a26457887b0562214a315c63f06520da470f865a8c4f0c7c4a784bd88ba18a431f837d097917f6300878d0e923dfc4d145f992ca14f44b84475857e0a9a18fc4d11f890c763ae87170c7e0c7c18e865b0cb2189c23a81f10a62251c6eb89348a2f18e42d485170fea3a422ebc959098a25322ddc4410bad16363158e7489e708f42e182bf0549046e6c6811a85b713cc16d86008ae7163415444d5846e237a24ec62909390a2e12082c8846f0a2c4ad8943046e135c26d8fc1126d0a2e4ac82371f8618a44a1837909b23f2426a891b12aa24dc2e0851f089a1a642fc8fa30b460abc2f780bb12a6221c29886f0846f3f0c32986af0d661a842b98fc3071e221c4a1895908ba1a242b9863f0c5208dc6e3895109ea0a2c6ed88651b2216de26d891a85171a243ce8dd509ae136c4a989370bf2246a11bc5a30d1215cc3fc87f71f860de431485fd05aa22a47cb88650b3e08dc6ed879f0e1616ec48d84d70806113434c89371af202ec4a981f30b6e0a2a2b9c94308ba241c31f8fc306f218a425e452980423f3225ec2d90d12058c29484bd0ae53f460858134897712ec1a3407b86d601ea7e7c5970d213f3603881229b8f13bc6e38d829f970f1c1d34fc98b5e190a2b9c57306993f1e11c836b1f6a36b41a34fc39f86256c7e2c4dd12853f0e7e1893709ae250a7e1c6530ae3193c328452986fa0b640b1857087931d441e484931c7614a27e0caa112353efe27b855b1631127622d849c9f7b1bec6a44bb98342)))) (q (q (ReplayFast.packedGroup 6 0xea43a18471131d1d0e04184eb1aa629e2238c62f136626ac2258d8308ba1d0c3ce82010e96051423841e183c22c6234ac1cd00320ea4677897700ef166c3168f2b1b05006600c807705fa143a03bc4f500ee25922a3c3e307d22bda23ac15711d911960af8673068101de03b8469150a13dc23280a70a3625aa234c4f709f63a7a232cee30032161c2bc84f709f21d5c1f6844d079d0b6e1e78af2814f2bcc27f8a8e803301dc77183f70c1e15fc2bc86070032029c2f886771ec6055c23a40a78f823aa44998ee30d5e194c00c80770b9e13d427b884f07c6029c4e68a8b15c2085c27f846508d226f447e89c50a8e1a54322876d0f3a1e5c6ab8dd505b60b540ea40a7909e1f0477180770b1215e405385ed04e221c40c4899304aa095c54340a7814e06244c9c4f518f62772053c5870af2029c210484f8f8216242bc8a8d15b2062413b8e5313cd1f0600c80770c3a13d430387c1062224cc70c8965109e2a3450f82f11165213e27f8827952611ac50a47c19dc6161c27a857909f61f042f6826508411f9e4f389ed08d627523e0c4fb09ea08a40f485890d5111d641e84f509ee26544c9401982be00643398341011212e200cc15f00ee3b8c1fb860f0afe15e427b84fb09f217bc2f88d5b045a03d47b182030036006400e80330ada213c0f0cab10a362c1203bc3f7163201dc058c6730d5d01de1fb8af9162202c403b808703c223b43f341e1816201dc043833907ee2c4457c8ee303c211d418087e688eb0fdc27b84fb04062abc2c4857904e20afc24e41e187ee2b8c0588077010e187427a84fb03d22a546ae887104ae06244f740b187ee16242bc8229045a2a5456080b115c609c4128887081630fdc57c8b1103161f9a03bc3f715f22c441f0803b1dc613dc27d8203155e012c03b824f03c202c423a833911da0ba417e8a27152a05142358625104e0334045447587ee11d2058c4f709f6080c1fb8aaf03c202c423ac1570fcd02c6058833883c315fc2c484f7009e11d43e040b18af21624764857f01160b1c7a181e104e101de1fb899702ae23b419c803f09f613d40f48077102a022a03bcae3152a047c03b80b11dad265e1fb8b1115f21f9e4cb8a268f831f9c42781f30f813b8e1fb8ee30d622c62771c9cb12e13b5e72989ee9d2708b47a8482b9056284a747c4ff15253a1e58c8afb09fe2a5a4bacdad14fd0c7e18f8974893b12744474e1995c22b642358a1c9b3f367c55f4db19d32294a3f2c5890c3a36c224ec49d11d50fde1fb895a8aaf15fc2c4857905860a9c07485f487ef0fdc2c4857f09ee13ec11882030aae1f942f582a701d2354c70c86710cea23ce58a84e7150122660a8801b19991f962ab8e190ce219d4403886f1c3d155e70c86710cea13dc30784f5199635e46ad8d53100d0fde4ad8e1911320cdc338867509ee13ec118820309ea223c1fb880715620fec6658e870fce1f9422b808a87ef386419b86710afe13d42bc84f707ee332c47985f501e6155a479c4f509ee332c70c83370ce215e40788557902a37921fbce190aae386433883f6913313e427a8f111c3219c433a84f709f608c4101833902ae2ac44798e87107a2262479ce190cea19c427c84f51e2220f44794e8789ee127270cc4f7046213d470c4e7d87fa39da73cc231130539de11783f09ceb13d427d8b129cc329b41288a709ca7095c43840b3902a00fc2c4861d09f613e425b8361121e0dac438811f016600ca70fc57f0af217cc33885f4907b20f45144dfb93b629b41298a6880ef13ec27c80771f1137e60f482fd04e928b651689f90332292a6faca4f14a6094c4ec4d71816609da32dc8b3102215fc2c3861d0af2196c1b6890f1ae221c26f5ca8b156e094c4f24de7842a08645434ddb8c1e181c33e85e70cf5376654e851b1595078602085890af209d40f080ef0115375e54384ff1571374627b84f9090a0f42542ca8509fe2a9a6e3cf3106c51b261b686c8932f11ac4994995932a14d44cb4dc39bce0dda6d8cf3106c136b66ec8a689b5316242bc8273057e0b143fd48d389ea13dc46947dd84561f741fe85649b470bbc54948d3919a14cc4694d9f943211ac55c41cf839e21c21fbc95b09ea161c2bc84f70ab6332c33a83fb07ee201c0c284209b3b2a5c561825313e1363e54b8ad305de28a26bcc4f509ee020c040855e9ad713dc4b549258662249470b49c389ee270a6b0c17106c1272e27a84f713962592677c4f512c9272e299896a9387270c29e85331395270e27a84f71eaa270a65cc5d1158531ee27f896484c713d427d82631627089c0f44a4194fe3b5c53645f989ea2c642fc89748d1729dc4f38a5b01ae050434549c18cf60ff44f949bf82123b8a4d1c3fd0abd26861fc845893070fec1f8494180b635846f5492f87f2370a488cc7b1692094c64c490389aa255a47cc8850562218a476c2ff067115662ab85590115239e5e1842b1a69226e2e484030879224603880751e6612e2446c5c100aa013c2018da290e717143268f5c8f6f1edc664486b87de0fe421947dd80823bea36bc05100aa125a2b6c0551e410a2603582010e621b5c7a383c0850b0a242b682848eeb03146aa8dd08c77100c7c0463987da0f4231bc1810621188e277859b0eea02da1f8c4f709ea15821d0c52f0a560e841f845ff845607a22fdc05b0622) (q (ReplayFast.packedGroup 6 0x7d431bc00f015118b60258a8d1d6e070c5a546259c9a119a0bfc17f08cd186623384f509ee3b4411785050bd219bc2af83c51af22bdc1fd814b000605fe18c8e4d1475000e57a83230c3a13d427d860702fe0ba400180df01b629dc4f3826503060c2a1a3c4f509ee0f5457d83470c1a28ec1ea8af91d6a0f7407a85ed15e611642d2c42f03662802233c3230c1e13d427b86070aae119c18c8a3b0b4a0f542fc860d15f239dc4f9867b0bd6374457a83d915e5169657d85a514ee0c8c2ab8467062a2bac50f8a8d05de1874303830f02863ab4107804b09ea13dc43d88ab115a0a5450080d11afa189438f824f066a01b429a8af88c1b13d427b83d50bf20d1c57c45f987aa151c1ee85d59ba22bca2d2c3230aae119c18c8a3b0b3703c42c5c14f037d155e30e860704c60c347604467943e050c1078a8d03860bbc0fa86c30e360cba0bfc20f1d822a340e181f50d861c6c2338a7702fe155c50f8143065d155e7608467030229da233caf501be051c54681c31d6e083c02584f509ee07d436186b507aa119c75a453781f21f120bfc2e91d822a34177817e8a0b194c27a84f71da22bea001caf5041e012c198871b0e3e1b0c0fa8003038635f45468eb507b201041138d6515e505fe1758a1f02fe2b62281c18315b112ee0c289e6893b13d427b855b1cee173c15b8ab888cf2bec1a3c22f0bd2157a1a2c141022d0c9e3d58af285e7095c70b42d5841e0c640fa42c389ee13ec13d8283040e2a9a160c8670a6614dc4cf42bf81a203744fe42678b1215e46b84259844a260a0e7c5350a6625b205bc3450322064c4fb401980320de405b888f039e23ac2c4861d10220df46e3890e839f15fc2c4804f00a60ab205bc8eb070e0062059c60f0c0e19e433d81590ab1006600c88ea80db17a4133401d8b5a1dea00cc31f093a223c17980b3102a0d1c00e881109ee25ac32284f512ca25dc316859b0d0a204c40a847104c60abc1b280190c1e18742768607016e1e7c3ce860d00da1d8425d89710bda17a415f82c1058619f435f88710a0614dc2ab830f1166073c79882d514aa2a242828a91142a09643c4832701f6119c06d86c08aaf056479c8e4d0ada2a143d383190e85140e00c861d09ea181c5688a95155e073c18c830f1c9a291225dc4f712d6272c3b6434789ee25ac32284f512ca25dc316859b0d0a0bcc15780b306ca13b448782d9016e1e7c3ce87970ec21e246a384bb068e08e443882bf12e2272c2ea401d8a0615e400e84710aae183c30380190cf219ec30d861d0c2a379438081591e6218640c6879a8a07006427a84f7096e156c2fc44b78c1e13d427b8607138219e2238c4f709f6088410143258d2a29ba179c32508e212dc179839488e311c4179c2f301660dc445944718a62006417983250166127430784f50c0e22cc238858b12ca0c7c31b867d0a06169231bc5310032183c27a860712ca0c7c6eb8f390cf9169679c817f1b59162e00c861d0c0e11c418743ad875a1b2a281c0dd043614c400c860f09ea13dc303896b12ca0c7c4078813139611c429b867d15fa3ce40a387a6868b28bc0d289fa85e725dc1a282e90c621a1416a80b306ca13d427b896b12ca243c2cd80b706e61e7c3ce81cf0c1a1c546ea850505e6119c499403f807e13ec27c809b020600ca25bc57f0b120a940a68aee88e315fc2c484f7096d0d161a282e901660ddc192857f0b1213dc23884b79aa21dda238c5890af23702192c49d111d099e6bc8f56829b13dc27d8225040502ce24e8d6b0166053456b41cf9166073c4b2414d80322b1c238814d064a099c3f2432580320c9456384710fb21f92192c61d158e13dc303830b061a354431b414d80321874303832514720534726830c829b05344594325829a0064563861d09ea13dc27d860700920c6409e8a9f0406081c1508d4f1aa2082411289ff156e0c2c57180d30fae2334469853715f9053600c8ac708e213dc27d8325029a2a7c10182070542353c6a8808513fe2adc5458edf1a7e28e40d28a57096e2794129808f1d09053600c8ac706520ba427a84fb063228e4281812f010a05340f58ebc8a070ba400c8ac70c1e13d427d86070202042475e8a57107e07ac57180890a362b6c6e8867d135a058c489447180a2014c23840b3803213d40598503004201c42dc87db02463b7a281c0b30cb625da059cd6b093a00642c4861d09ea15e427d860706160c340e68815111e25942c585310bfe25dc2cd80b30a0609d42d28737055e25c43bf876d8b5a17522c5c31f00321874303858b0c1e19e43f2890f12ee0dac4388f9f0d611d0e5198a450a3628f234ac7d514d518de7268470893b09ec27b849d09ee13ec13d820707322a8a238ca3906322a7a237c08701120d021fbc76d15fd0fce3a18a78803325dc00c8f3900320fdc307857f0af20fcc58c871908de17bc6ad882488df270c27a84f712da11bc4e343f3803213d429283f287d311c41f483e7161111c67138b1087e735ac23483f71c460fcc2bf857907ee1ac400c84130be608b423485cf0d5e194c3b68825010e0ce41ed804d0d2a1afc1d4861d09ea181c2388743030e18da238c4eb0f0a037c42284708edb2c2c28d8aaa8e8729ac28d8a7e87e71ac42e78019104a0fcc57f84f5083a27a406d8695151e00e42348aa900960fdc58183e90d7e) (ReplayFast.packedGroup 6 0xad606b850483f70a546aa41f785d2143c54682f115b205ec07640ef849e03ba076c1f714ee006c3208a5b01da279c0fd886f157107ee06c817d1d8507de52d80ed13ce01f400d86411d8a093c0be8ab901df08b407a82d10bda2bea076ca5b01de03b20e0c04b038103be0fb8ab901de140c07d801b0db6045c17482f10a1e2a32077c15b00fa03bc01e801b1aae051409c8af714760fe46b683eb154e08a4546818315b2094476941f780fa00f407d801b0db608b40fb8117028a04e457b8a3b07f20faa0fbc4fb09ea099454682f10a0507062348aa681db29dc058c19714b501f601b8469154e012c06080ed1572083403e8a77028207ec13d827f14023b2c0e0807d08d22a9c0768ab9041a012c058803713ce05f434541c181da2ae42348aa7006e012c060820d00fa29dc0a08af503f609fc500827b03ee3554587808300fe108c0e08af715f619cc25c41fb95ea07dc0588afc83ef1c0457d407d81da2ae400d80c10c8212ec0be8ec300f905f627a84fb049e094c7168a8c81db006c6ab8469154e030432080ed140207dc4f3808f03f629dc054824f1cea05f454641fb81da28040cf8aeb0c32064c51d8ce514b507de0768a0103ee05dc52d8183032629da0fbc4fb09ea0994546801b0db62b641788179030a296c53b80fb068903b600d80c10db6013c0fd8a8d03ee29dc0a080ed007a024c6c480f7031a2b64178811681db00dc2348aa70036355c06081fb151a082c058804b03ee29dc0a089e701da2b6415a824f02f61a2a15aca8d0416039c11682c91c220b4413d8aeb0c5a0c6c51d81511ec615341c5801883f7013c116801b0c8213d427d80410a1e07a413282e9049e279c7228ec30272296c4df8a3a83ef006c6ab8469154e2a340c289e702fb061c56c80ed84ae3b4a060caf501b6037c4f3818514ed02c61ea80b0803711a400d407d82e2296a00dcaa7003628ec09c8347006e012c06086bb022a01f44f3817d01da2bd20bec61d09ea13ec07080df157229dc11682650306056c6ae40ed80fa10644f340c1947613dc27c83d5016203040768af907ba2bcc2d283ce81db08c433a898281830f54307861d0c2a13dc30380ed15ed01f6553801b147604e41a3804b006e183c30e861509ee181c060807d010e057c0ad8af714ee035c35d80ed87b6212c19340c18106033435d80b101d203cc31240b189ea13dc15b8af480fb006c51d819d0cb5006e36a815100362bac05880c1157203b403e89e703f6280414a80c5004e04ba03ec6d50162030455c82b507aa01f4076822d02a20ce47b18051154e012c37e8115006e187427a84fb04ca2a346ae81c304161dbc0fb855915f2146c57983ef07da2bdc57a814502fa1aea0fdc6d50162030455c82b507aa05447b18aa7009600dc0678133095a2bdc0a281fa856b03b4116889881db13dc27c808301ce03d40768a0115ea279c71a8423084e0b6a060c151154e012c01b857f0b1213dc27c82af041a0b0c1538695056a020c06080e501d20f3c53b8af515e605044da42b582a21a54553820d0162012c386803709ea13dc1c18a7702821aec1ea85f9056a0e621c1c151037d0b0e16180cd01b2034c4f38e1b14010b0e553820d01620544025870d006e0b0c1c182b50d76050432d42b5855e054402884f509ee0f542fc8af90462332c338808b0b9e010401e8d9d05690e0e00d8aeb154e012c01b84f509ee0e0c35d83d50bf20e661828af8870716240a28af71dde0e445f3833a858705440408341154e006c5758151006e15fc1618af90bf2119c0a28af70ce604cc3cc8398858719c457d40b182a22a9c025803709ea13dc13d80b11572083413f8a01025e009c0628083019a03940748a7715ea050435d82b787ca3ad457b8675060902c613d801b15d602c41168e21154e00dc307857f09ee1a8c79987830c1a11941678af915ee03340a28466816309ec1cc401b82a22a9c1bc801b04f60b0c13e8a011572039c0588019045a09ec1bc8f6d067235ec1c140b1845a3d8c2a682ce80372a9c386801b157208340588af501c22bec15b870189ea13dc2e785d115f219c42ad40b195f62a9c00d8ab9041a15fc1bc8151009600dc30784f70ffe2be42fc86ab01621aec34ac0cd01ba196e0df8a76816305140588af680370de4307857f00361aac00c401b80362bea0fdc3470d75006e116837902a22a9c02586fd006e13dc3c1860d15f20ce4232821115ee051435d80cd02fa2bd42f68e93003635ec579851b03f60dfc485401b87da006c097417d8c3a13d427d860701be036c53b89e704ca05f21a3c20d04222ae41a38af88c4b28040cc8a768c33186450080e7052a355452d81911aa629da30cc1990a0b21bc53b44678096084435d434789ea13dc57d86711da105fe078817f0632162c51d417f82fe141457c865515ee07d60ae8db482ff05fc0fa8db5151a0c8c307861d0c0e05740aa867d143e0c3c177889e83eb03c4001827b045e2bec2f482ce82ff000c13d820f009613d427d822704ca3b044f382e906621c7c57d803501e20b3c2f485ed15ea3ad406d8d7c80072bec0018137028e36d453b40038c322be40bf846709ea13dc3128a3b03ea03340ce8a7702aa238447185350a66000c2f688e483eb05fc1a3820f009613d427d862d1cea099412789e7006a1aec35a86410d86))) (q (ReplayFast.packedGroup 6 0x161c2bf80bb086e187427b84fb0c0e09ac3c083f710de2b342ab8a91061e0bbc45b426b806e2c2c02380bb157a235410d8f391612051410086cb083a3c9c4f541eb89ea13dc0f541f7882629ea0f5c5eb13e502fe00183d903a2075421f80d5104a10744ed808f01561b1c36886d30e7e02fc223827b0b9e393c52041d589ea13e478841d1800625cc41241c184a2385a0c1cb1919722c320bfc4f50a4905f626484de82ef05dc23b8479147905de580847d14850536028810902ed03b61f78dd08007000c50f8e4d01d904b6307861b00a2015424941158182255a076ca3b0006287c0c080ed14ed03fe0278ddc81ef0fe475f40ed8006287c0c8819914b600fc50040c189ea13dc4d7407982023622033c5e70ab500fe027803e803713dc27c8638801f12941e484a88007000c00d8ac9022a086410a8ab90aae2a32001c00300362b240a1800f147603e403c89e701da045c060806681db006c56484f509f60ba417782ed151a2b6413581ec80f3003c51d80f90092000c57a801b1592050c27a84fb01b6019c08b82e905de2a3441f81ed1d6a093c30b406781f2012457a801b1592050c01b84f709f21b6436f86e51afa0f5475a83d915e60f44239812d06320534553400f80062bd400d8ac9028600dc028800f00ce1b7c07680791402011c35d8d5701fe2a34177825d022e296c07b801303a205dc4f3825703ed05de27d84f9007a159a07fc00315ea03b4007801b1592050c03c8a0100ce1b7c08a861d0c0e03fc174830d022e03ec0bd8a5a81ff006c08a85571572011c5648143006e13d427d8313107e07b45538af9049e207203cc00315ea03b403386df001e014400d8ac9028600dc27a84fb00f22ae407f8a8d008226fc52d80fb022e0ba41768313107e07b456c8aa715f2093c135846713ce190403e40ff80ce1b7c03c8ab900062bd4076800f00a2006c5648143006e0bbc12e811714b6001c00989bf0d7600f46ab89e704a6074203cc05100362b240a181150aae2a34177825d022e296c07b8079137d03b600d8ac90286033407080d501b6037c55c8a0113ce29dc0bf8093154e0a4c06240678006030403340b18442025614987fa80cf00dc0018af5001e006c56481431afa012c553801b159213d40338313151a0bbc3e34067822a187427b86071aa20c3a007c3d507ca0f642ea8af68007006c5648143022a00dc30e84f70c0e003c0018a5b01f6019c174830f022e155c36f86e115721c4439080951402011c0698d7d07aa0cd43298d51154e069413f8a3b093a17e457c409581d2000c52d80fb00362b2403382e9022a1874303830f001e13dc7348d51154e0c6451d80950b1629da04ac0030161019e0018a5b00ce065c53b406780362b240a1806702fe11c45534067812a2a340018a5b01f6006c564814300ce045c36f86cd157203b44f380fd84a601f2076cab9012a2a340018a5b01f6006c564814300ce045c37087210dbe1bd400780fd01da094428140ed89ea13dc42a88571c2e03b4553814d15f103f604a85890af2060c13840ed80362b240a185350669025607984f509f607ac04281be80fb024406c80a880cf000c52d801b1592003c0a18115006e183c30d861d0c2a13d427b84fb09f2181c17782ed151a2b64020855703d620fc2dc81ed062609ac55c808915f2093c55389e701b2012c76186cb040239442fc8af31cc61e6a001c00302e229da001c00301ae03444f38a01007a013c4df807c8007006c564800f09ea13ec00182e905de0bb45468ad9008216e40f6826b049e279c03380a9011a3624084807d833a28ea033c6cb0d9e1bfc076400f89ea13dc104821d04322be455c85eb07f6157a001c01b1592050c03e81a315d606f427b84fb012a1b2c38780fd001e1e04553800304f63d040d08a00801f006c08a861d0c0e0c3c5468ac902862ae407f800f02f2279a007c03704a602a472287a9001e019c35d40ff8b1215e4139817704e103f600d811509ea13ec2ab8ab901fa07b4189824f10462a9c159827b04fe355450040fd803604542ab8ac9028600dc30e84f509f6181c18680fd065e39a438f8007001a03e46be8177147617e44f38af90152093c2ff40fd86a601042bf858909ee35445538319147601444df82a70721025600d8ac902861c7436e8335022e047425080f915ee3bbc51d407d80362b244e784ed0dd61bb4388807d151a03b4174809481db006c56481150aae2ae410c8143006e13d427b84fb09f220fc0f6831303d62be41278aa7011239441598af304fe0f3c2178a00812b006c564811509da273c03e8a8d0aae2ae410c86eb0e3a1ba436d8143006e045c08e8335065e001c07c80ff01fa18fc314820114761e1c25185f90f1a195a03ec6eb0e3a1ba46ab86db028600dc10a82ef1072045c19a832f000e004c07f80fd0c7e18a410081d103aa18042ce875f0a01006e57d801b012a29dc0a080ed00fa00dc27b87ff15f22ae410d80dd0382162427a857909ee05e40bd89e704ea05f4160886883ef05ec56c40ef84e60dda04ac17101d9006e076801b0db613d427d80ef13ce00f404a826502ee2a3456c82f102da29dc0a0811701ee03e46c48051147503be03e801b0c820ad40fb8a01011e03bc05441f783ee03b400d86db009e026c4378a770282045c07b80f91b1228ec03cc079025d) (q (ReplayFast.packedGroup 6 0x65c52940798412086c10e821704ce2ad2033c4f509ee019a03bc0dd037900fe2f384588007000c79c803e80cb0f646be404387ba35f201fc00303aa00fc0218065162208442348aac80cb010c01f817f008601dc1088079007e000c209809505b62aac275806485b711a401f42678b1213d42bc84fb150e37e4287406580ca018410484f509f611a450b89df0d7e143c0f482e9049e3c4a03bc079008601940308209007e000c209809509ea13ec4c48a2700ee143c0f482e9049e099c78989ee84cf00fc021817f80ee13d427d8265018311a454d4079808600fc754807788d21afa021c03f0006104c1f48095008601dc5848b1101be05fc060841d1d5220944f681750106022453081911e12290c36880790e7e062c133844b0b9e17441688abe818301dc1a28b0102fe025400184131612037c5888ecf144a00dc72880c082ff000c27a8525007e0c8c0bf82db00ee27b404a800308262c2406f83e907d620941a38a611e121b2c0dd8200868f000c20983e900ee05fc4f6803f06460b6c1f580951612037c27a84fb011205d476786bb0c8202bc12781e91526095c0bd8eba80ef0d1c03b42ad9c7a1aea03bc003082602541cc800308260fa401f82ad068a0fdc1f5809502920c8c21b817f05b601dc35d806b0c821cfc78483bb144205d452e43bb8826111c7548825077605d404180890896109c52789f90b9e174452982d101620b3c1278a5104f614ea223c4231446284422584270ba227d44cd8a1880ef0fac04a814906460b6c035873f0e8e1d5403b44378006104c1f4803f068a0fac04a8149006e0804060c6eb086d01de04a81490006104c27b89eb13d2112c21385cf0ba2274c4f080e7045a0b4405882cf001e030412789df04f60ef429d854500ee26da21bc1bd01290fde1f5809502920c8c00184130086209403a841d1d660b6c35d806b0c821cfc2228aff13d63c2452f80ab1e4e0004502847b137e28fa16dc037007200d416d89d487d711a415a4399883a3aca156c00309ea149404a800308262c2c06f898902920fa4581804d02fe27bc01a86bb00d6190439f8825010602ac7938445011a282421180c682ff1074001403f800605fc01f82ad083a27ba1c1c0fb0d810ab6001817f007e183c303867d012a104c20e89ed13d6278c32a84eb12ad05fe2c484f50af213dc27d820902fe086c10e821704222ad45448a9d03d2098c766417f841213dc27d8ad1041e080c557403f868e0254156800308260fa401f809501ae00d400184f50a4a0e0c581403f8006104c01f8347012a035c01a82ad07d205fc5658383809a20ca01fc347012a035c01a860f0c0e19f4156800309ea0e0c1cc8a250a4a2c0472886cb007d0eee511817514bd0e0e1a380950c1e181c33e82ad0006104c1f4817f07060e6632a895687072c0410e809501ae00d4001804d1ca21b2c01a86bb0db613d427d8825011202ac30b800d049e045c0f48da2868f025400184131d490d160bf800285ff13d427b82ff07e10cbe22b8d78864f086c1098219152a3aa456842ff9bb6157a01fc0ab1e4e0244503803f14c10b6e4ee8ea913c501e6028807885870f942228dc909490b0606e80d713c10ade0a4813b14850ad6026804b15510ace481892a855b0524149c147159d09ae06f8edc83f7255c26a88b883a32c447758b0281fb17b435940bb89ee232414981cf0a7a233a04ac1d1000609ac05d89fb09ea13e4788841314fe025453482170072013c02184f709f629ec1f381fb1e7229f41598a6d055a038407e86f31e9228bc0808d89012637ec74f8a6b1c2e0ba44be40fd807e292c365841d01fa276a159ca7b0566036c20e89da8567025453480b114d6070c07381fb1e7229f401f8a7f14f60f9c10b8039009e010c2c4861d09f613e415989db012600cc0808a2f027e13c418d831914e629bc14a822d02ae11d47b182cf06c21ab41ca42b394d6012c5258a7f14f60f9c5348217007202441598e330d750ace525809114d63ce453e814b027e29bc517897d05d20bfc2b5825714e107ee53f8a7b07ce284c20e89db01b60acc0fd8143028a29bc2b78a7c83f7025453480b114d6070c0258a7f042e00e402186bb0c8207ec7848a4a83f702c453580e7009e026c4df8a2f09e20c6c0fd8a72856729ec20e89db01b6284c53f83e7012a29a410b8039009e010c2bf85890af229042f98dfb04e61ed415989bf145e04e430b42b38f6a276c5098a4b1d861b2c10081451e7229f2156ca6f14fe183c30384990caa19f4156409594fe0254537821d082629ec1f3860f09ea13ec3038f3914fa19f40a58655055a099473a89db049e149406d8a79009a185a156c57f0af229042f9896c812b29fc2098a7b09ea13ec114850f1d5207a417482fd14263ce453e8145083a00dc12783e70b1215e44ed827501b63914233809514d509ae05d826b15010aa61188d7684d7000c1358a0a852713dc46888c884d703944af8824817f15fc27a857909ee156c73b85f48177000c05d81d1017d07de1ba81e8817f13dc211896f14f2109c0fb40bb800602ec0e8817f14f102ee00180bf03ee06040ea841316160f742c383bb0afe02ec21b858909ee09ac576829308e20fdc55582ad05062252149caed161602ec2bf858909ea15e427b85f3157a0aa41408893112a14cc44b426b9446) (ReplayFast.packedGroup 6 0x9fc649469580a60894045468b838e07b2341c25709fe219a340cc6318de174463844df89d2139c69d44cd89a2137a0bec83502f90b9e017803105cd02260448085096505f60be84cd1355199e27f83e30e25196e14f87230b210b7e16f81e88a3309ec28c81f31b4e2ea458780cb01923164013807f01ca04bc64481911851196603f83388caf08ac118830e8c87094417588528c7f03e44ae4639806a03646be46319cba3c2a316c4f50c6a1882314c5a91cb507960ac8f0c82e70dbc6d7824105ba37bc2d481e502e514862908d50876f03d419f83b708b1188e32e86228bfb169c34785910d3a09342fe80328c4b08a419c4623820a3d6a1ddc22902a305441dd407d81b20834341807c81673b4c17886f50dbe127204ac0950165186604a892e8c1b02547984601812a1f922b6c0950ad917e604a8f848bab02547cb45c3812a36e22d2c0951d210b8604a82e08b3b02546df4575812a35322b7c0950f2115ae04a87508acf02543b5455f812a1a022acc0950f35153e04a87248a9b02542ba4545812a36522a0c0951b1514ee04a8d8880670254019408b812a022a004c3d70011142e5aa825319bd14163468fb0868702541fc8db280cb0134032415b82b60d0a281c2dd12811406342862289e300e42a044d7805a135a124c04d04910bfe1fd82fe8743160c1d0449d82721272276c0fb12b904961eb8124814b102c052417f81ce05fa003c257000d117e22f8fca8993016c6cd44bb80b6361a185c05b06150c4602d8310861b016c18644a580b63d92251c05b0f49028e2c380a2894300ec6ac449d81f2045a249c05b0a15019606f806488f311e465981b7173d11e60d181a1177911de04a85891b8d11d60848e891aa9018e0e18062861f016c1874343868606fa225c66700b60cea223c54f0f71027639180c9018e116404e85c31e6910ee04a8658886f039c6aa80c708061bea124c3dd04910ab601a82ac87630e6c1eb83b0884f0f7c01d80df028e1aea1fbc035019e1ad21f4c3df07ce34b21dec037006a2c921ddc7791c42016c2c642498072381a052c249018602921d7c095011636fc11786788733025407a8d4d1b7e19e21a3c5770b0a09da141cb8f050631f21a2c42b19fd0c962c78420864718c47e742db833e06c460742c199f62d4412b8cd4807b00f468482f117e509ae02d8d44807b0bac01e41f98b5e0e2c32141d38b2e1a5a0aac1a916d504ae63982f1193503fe6258e0b182902563fb84c50fe5024e2d5827280b3051c5f84057877a34da00bc0d904a6074c37c86f30e5a1b2c1d78011015100261cd806b0e62390c1df400780ae002c0048007000a016417880171c7d018e7398e3704b900f61778bf880270104009803d030a28ba02fc003075220f201ec0130312004c0bc80130082017c00183a90c36187427a84fb022600f40318a1313f603e406a80d314f629b4132814d08e229a44ba8a6b031a29c417881171c6e3bb2031c185002500f601e84fb09f203fa009c04100be000c1d4809301b20254135884b0036004c55d8a6d146a060450c8d9f01f23992009c26b012a212c00d8093019e01040668003075213d427b814d0256004c2388d53145e27ec53e8a7f14d60fcc53c831b08f629cc4d282951b5a35541318ea9031d004e0958093019e010406680130162354c4fd4013825609ac0a680951096006c020805f00c60184066800302aa354c53e8a6b07e629e41cd847b07861b9c39e801303f105560958041019a354c517412b84d6053404a884b00360104238812b02aa183c303867d05b629ba0aac471029a212c00d815503020b0216dc4f714fa29fc1f9865511fd05560c08556825711c41928db508e205340aa884b0aae006c160812b0006187427a8607148629145078a31146e0afc21d412b8c0e183c33e82db064604ac557831915a104ae095898c8647000c27a882708d60f245138e9b09fe269a16dcacf06322ab2160c0030c0e183c33e84f509ee0c8c41382db1c460b0458843238c3a181c18784f509ee23bc478889d03d61f3a16dc00308d60f2474d88f684d7025404980d9019e036c02080cd000618743038a7b147e281455e8b0901622aac6a98acd063206fc0aa8a230aae0c3c2358a9105de227204ac0950126036c020826b14f50b0627f88fa812b03347ca809484d7057413542bf80060ea427f8a850f4e0c64518409581260364067804113f629b41338041029a02c41f98a7f14f2013c51783f9019a000c1d4860f0c3613d427b849708fa26944168dad1b7e089c2ab8159125d024e02089db0302024c4f489d70082276c03180cd0c1e186c04a8f95092102564ea80f900060ea4307861d0c2a13dc27c86071e1e1eac4f783ef0fce27b423c809484d703340df40938082276c049805f019a3e544eb89d501f2000c1d487e71cc9025642884a6812701040c089da8083035c0498041033a275a020c0d701260254759814d13de03444e980b113be099c4f4851b0082013c4df826a8083000c27a84f70082211c27f89dc84d7035c049819713b1024e04a80df019a1064135809302f2297c0bf819515d9099e21781d483d7000c1d480a70a362a120eac4f709f23cb20bfc295018905361fd81ea824b0e6c1df409581ba186c30e82bf0582013c049803d1b12025409281790312044a04aca35029a))))) (q (q (q (ReplayFast.packedGroup 6 0x54c38942f987de32dc3fb80910dce036e06d8616843f0be410f802d07491cae4d0842084bf09a412f46978fb21fa4667821719ed128606480fe85f30be43ed4261859a19bc32e866507ea1a34259807104c23c94018839f005e14041ba875a84c31a3420782608803000c5108a1b028e12821a4c86d0ece1df443783490e561e8434b88e912d210044b1486f9216242420088d690db350435b83490d2e243241ac4f90b0e20d2140c27d05022e3242bc53311c5211e42388a9114a12fc45344b1828e12c213bc5790b1209da3b5c5790b1209d23a3cc8d0ba232aa376c5771f750fbe3a386ec84db0fbc1e9426184c209b23a8c1530ea118c63b5886c878308e41b583c086fb0df431848558b960a9a177ccd119ea0bbc5f5485186da219443084bf10c515ee2bd8dce85cf1a34173889a908b228c22088a88d83165c2ca896289a72204158885c851324e448e84d31289034e42287d719861b046508cbd173221540698c85006e050c1ee851b051104ae0958bd117aa0bac5eb484790a2211c5fb82ef19b921565cc842b1979214642382ed05d62f92427c6cb1e4d14e629c89c913751fde3fb8bd8870705041c1484799b22fbc1788d06908b01340258047174d20b601b803b006a2c9a3edc21f1c8e1f6a3c8c79110591bb63768bc9027a2f520cac845032a0644616484598ba066c5ff481d903a232c4b0453d8a7a21e241ec1a3033a30f241ccc9f193632946398683167920d61e887268fb31fa43ec47e58fca2d323c8c0dd0f2120b63c880e101b22d0a413cc8f036a303a412c02b1ee9208e1ab86209027065c0ce8c088d9f06a460c43e98b5a1b3c40985d10f890c6e4ba8dfb10cd09be001826f13c22adc5608683150d06c65ce8c1d036232c218bc3d907d10c5618a8d0d18760c646784315862e30cc18a8c26862f0c5c18d8ce68c6f0c5c18d8c7e81ff18dc07f47898f122e6229dc1130a751d6e27c875a903b14f44b3481383422e22408c68d054a1d6434f82e68f8b065c3e2480f981e174460e47ff827a3c8c7258c768f8301243e047fb970e066460247f7990a3284627806318f11fce0d08b688f8b0674603461980921f12155c5cb055503fe07f8619170206c45fe47d78fae2f623bfc3151819034e069877e8f0b065c5ff474782821e12399c1a10e65034e07080d287670f8c27f83b30e8d1fa610d82130432088c66d47e596b617445ac47d984461f62199c14700920644199831918ad1a2e34581ed0fb713ec31042238412088c37c47d9842a087466947d797a617445ee47d5991617446524335842a0cd2391c72318c91f3e456853311551b4e0b38032866b0bbc19a43f787ee1b4c71a47c5809a012c61247c18096011c5b6433196562cf41988b38873b10fc65b83e707b20e7465f412b82560bb41778c748f7b06845d041ab833a30ba0d2c1a518ba06c45ff41a58356069461643b387661b2a16dc2db0e6706745b740a1872202840b443b38e660eca3dcc211171a06cc60647b581b6033c5e147af806e3aba02cc6d500b11e0e06f87828f4f32dc37e86e70d751bb60a1814102723042373c6ed0dcd1e965628ac30c410b565af8ef31785070e5998b29166a2cc40e182d48c6f186431b819f03362da237dcca719761bec6298cc502861c02198c31906611e6e3cd8d3d07ba34d23cdc3e707b234e23c8c79101ae037c5a747919676036c649476f8ede2e3c0678b3a81ab1e443cd80db01aa2c723cdcb43019e2e623c8c0d701be0344590478d8f1a1e440cc819117151e46605819316fd1e366298b9f034a307a3c4c1b318311e1e5e1819918851e160a3813b17991b3e2d686ce8f0703445e1477f9c5638a45d84249823a092436f4777971e06cc60742db85b60664616476f81ae034458f476d814a0b823b5c2b111151d7e3de82b10f5d1c960a08724866b050c77c833481a7034c5cc47558cde1aca3a8c68d02621a7c738474784a602ba39ec0d301b22c7239bc86705622222397cc1f03662e7a396c6730d651c960a2813918351c8e0c88c328e4313fc129886680870134021471d90ca0ac4443432d865a0cd238dc25501511c560cb8a108e273c7409840058c82001405444278db6109a050c0a1054d16a60a78efe8a4f16a431a8d428017050404c83830dbe002c29347118b9e1ac2387c15d1e190e2626283888e030f7c78c46ff8af2161c21046fd8096011c5c646fb809a012c64146f98df21bec10d820d19d11bee37c8ce1042233da37cc20f043a086467146ed8422087463f46e7990e083c65246e58dc60ec2370c1530ad91a7610e8f828c8b085478b4221844207fa31bcc03189606645c24631870e21fa30cc619035606540d38b6a8c3303fc0c9819116e916b60cb81548a3b0a7c6bf41558a3a06b40aa451d970206cc5fe409196722c945958b3d166e04e418c820f05de249200ac091011e2e02006c72908d6003400a86308a1710a42128bc085830b043f4850a8a03150434e44018b5a191429985d31d1a14721e0c4010b62140217cc05b05f10766027861883af0e6c39787331caa0f02030c49d0dbe1b3437a81d903ae018431b46d5828a05240a58bd48da32cfc1298c76894f00dc758403f87f600fa23dc47b01f2129a367cb83188e06645ff41c98392080a173c7ab05ce0f42363cc6f09d2314a360cb99190a) (q (ReplayFast.packedGroup 6 0x72417742a18c5a3d82068c0d101ae2c8a144c4170b2109b61d1846284c30e7c231421f9b6e0aaa0f5c6fb169107261f48be905d62f820e1c6070c3a186c2ac40b7816e28b20d8c0dd0e79064e2d582748257174469540c790ca0db445440c3852a1e8a051cb5116c617445af40a18b6a1fec0c9819116ed026e3c38cc4802f358c64c4015802a056400b85c9018d005600b85c9002a1a342e780a102c2026c1fc8d4b01120b343aa872d082e1974332863d08261e4c1bc80c302f60b7c0f7870b1dbe228442980a31f5e22c2061c4030b921a346f8835706b235546b787ab0879028e480893110be0d2c496409b8142005c2e4868d0b9e352c06382cd0eaa021c32e86650c7a030c051809b1aaa0a843ac88351ee5030e6f88d551be5028e05184388143005c2e480150d1a173c6a580a107f21d5439686b303b602247ca84b30cca18f40a98413082e1e4c095842f03620e4406185370cb506c61bd85cf05a21a346cc80c50f160814014847d03d2204c3ad8737057e07ac471412b8b9e02841fc8d4b0eaa1acc33284130f26105c20c80170b9218f41bc84b302a60054044865d08063e54396868d1136006c2c881b107220a6c3ac87ab02560b4c1b285ad069106c61a8818e8257226c1738e1305bd02866dd8d4b002e172400a868d0b9e1d5439686b303b602247ca865d0cca18f416880c7010e04ac2018df3086606c406182a1053e14dc3ac88110222104470982e9006207a43c280a08363005c2e485cf0eaa352c359865d0c7a031c0438391025702242e48d99080637cc21980c5005600a413040d3991e069c62340c78966100c43540a18df20fbc1ce8b4319261fdc1298c78812306840ce8b7c807b1bdc1874017802e3a7400b8175002e062401e808903b6352c00b81590116359c1ea856d03ca0b3433286730cba19bc32985cf13420054168868d09421c4c0df80c9018e1e446cc82a1004e023437c812305d214ec3c982fb031602843c884a10f0a0242050c2891986344c1998c408123186437c8839101e04f43ff82010e3e1b2c0558330807b352c00b81e5059a19742e789a10d5606243244017802e37f40bc8d4b002e024435082cd0cca197433785cf1342005404482d10d1a2b9401e80a3104a15ec05081c910821884087846281430e4415380a10b12043a01ec0150112352c2e782d113420b34337865d0ce6199400b80910d423e54572868d03b605ec06984c90c1a0d5c0b2862108c600c40f388470e6621142e8803d0f79034e3c8868d192e290408780d30e1620943c485a70836118c16f868b0255034e1c7821f040a09b437c80d30fae0c240e182ed0fa9024600b82cd0cba173c6a589a10112076c35585770b0602440a9808b07ea3e9a048cd4b002e0b3432e86ab0b9600542e789a101222b9433986ef0112081433782d103620c5446f84c711b5070e1f786f9073a034a0d8c1b10ba20b6a048c5830aee05b43878420802f00546a585cf01120b4416686650ce619bc32989a10122157c00b87510dc213ec27b85791e723ab475a8a410406378c37f80410df23a8415a818d02821e3c6be8edf1d8d005e00a82cd0cde157c6a585cf01120b444d080171c62070a095cbe307de04ac3604017859a19cc00a866f0cba199404886a10abe0fbc6a585cf01120b4432989a10d1a1e4438987090192031c28e8df1054200ac01485c50df23bf43c9882d0c3207a40c7837705d21e147b782f90d82321463c86d11686005c6614713802a0b34337855f1a96173c04482d11342070a192c57d06491b0e1b883908b8b3ce46e640919a96173c16689a10c7a17140488e311b7603fa048c5cf1a962684166863d0b8a172c04886488b8b1c3c0c2864885f7041417d81e90c4200c4231453b83121bfa1cec791077a0e721e0cc8d033a30aa1a2c345176106c641e81b085b70b6c4134289851214cc4858869123e25a41e0894685bf0b7c18643098e8e32b216fc2df0611005605c80148a6f187430d853a85c30b841864407983a06a462843e985de0bc41768cce83b701d403884b2802b005434682cd0cba19941f4815903ca12cc03a83f90b5610842c38f79080e1014311810503b600ca1f4c2cd0b9e00546a580890cca1974339855f031e14dc1678d971f26155c1f44537802a173c1668d4b011217142af818f0b56199432e868d0ed62664385439d873a14da360ccb70a6f1f5c40780490a6d17162e582cf0dd9157e6a58f94802b063400a857f0c1e1aac27b84f90e2e3ce42c385790b9e352c04483750abe0b3c14a8d490e5511f627b8a6f14f228bc53583f308fa0c6447a457b8b8a0dec3ac86ef1dfa3c7c21c42018df2186410044a1807600d43f243e98b961a342d5870a879b06740d08b7886931b041a4426183fe044200ac17b0029087e6b3837b0eb20f3401881fe802b063400a41c387d2055200ac2cd0d1a1c4c00a86a11a96172c2e48f95094102461fa84b302a6128200ac2cd0cba352c34685cf0d5600544d08e6f1b220e4200ac2cd0cca197435587510cde098429380890ce6194c6a5824f0d1a173c2d584210806101477e8375030e062c10f83ef105a15ec38482cf01aa09ec14880150f8a02445b8821d1025024618b86190d6a185c36185ad0385005606a83ef105a02443d3801510151e163e288130ba21d6e0ce87848e27) (ReplayFast.packedGroup 6 0x14e20f2c4af095a0ebc0f7860b00b6370a0ecc64f0d4d06c614682970b2103762e7800107f20c1c74080dd1e0e06c42e786b10541066632584af073103760d885cf00020fe418381d901ba02142ae815d1c023aac0cc8e6e83b3173c00083f9060e100c358868d0d420794165828d051103760d88e810b9e00041fc83070972037419841d38b2e1c140e940dd8c9603d41fc804f01b906c674085cf00020fe4183840303623c1c358815300a20d0c1138487090a14b407a8575082e076425c83af091a009c7de85cf0d62031423c41d98c0a2c6c1d78513103906c624285cf00020fe4183840303620b2c0ec81e58d1a2a84350825e83b306c40ddc2cb06e60e5a0d8c2951a910376217839d075d029e0d68b94800300042bc85871e721d5c0bd80011e72183c30d80a70dae0b9a053c0dd0b9e1acc000818b030e12b420c84af0e5a181c27b85791e720794001803b08e603b4053837b03b2108c10481b114da276c53f8a13196a29e453780d902860a6a0d8c00900060f8c020803b09ea13dc77481bb0536065c52e40098082000c01d8a271606050400440a78002173c06e84190afe1ac430786ab01da01440c581870c0e13dc2bc8f3903ca186c2c4861509ea13ec239839f0362395c1018a9b054e0e441b983710d160c6c001803b09ea1c540a082ef07c60a6c053873715750bbe0cb8a6283cb19bc0f2423d80060f8c05586cb0dba075c5658a5d151e097451041838c1e181c234867881bb00040c380dd02f629945408191148d0376000823d0306061c20c800300763ce423980ed03162b0c58c8a8114522c1406e807905de050414d423d82f608f2173c60f0b0e186c30a8579092e062c0c6875704ce070a11ec5cf000213dc1e283fd1af21a5427a857f0fba145c0c5818d15a62ac454b8a65145236740314001830e00020d2c1a50a1500060bd80010b9e08f43594001847a000471d815305a507ae0f58bde82c31b1c4c0415582c205540ce87f2857720ec1ba8312847b05ec00086690cde08f428e8406847b19bc16940a1890e14742914001847a000405083f90972054c13c82a182f60b4a11ec0a102f6061c2d640a18002005e2e786b28003061c05084af095a08f424280010316005c20c8413054232d45a48cc9198232ec5cf842b03ae213a150c01703b208242e7837b084632d41de8b4917be332464c8cc1197603640eb80090d96050c65380af0452244214dc04d0d7601ac36287310541002602680088003173c14d8419047a1214050818b08e6105c20982fb00ee0b9c0008ac50342068c5d982bb19f90b9e58d81a103462f1c15d8d2a80030bbc000407782820b9c515847c8003086c06e804d105a394435a86bb0dd61b2c39c86c505422d7403b80ab099e000217dcb070342068c5e08d2705770dec074843105f50a861cd8e5507850a6e050817b0b5908f60bd82d30143061c388868d014205ec33284af0b1a0aea07fc4030e4d02860c384190cca05ec388868d014217247838417081a104c227859108120bec1a88f3f00aa11fc28280ff06ee1db436140ff9cde0e42050c7110b9e0dec05086650d1a05ec257858d01fd02862e784ad0832062c209882d0cca105c6a18459019a10341bd87110d1a05ec339864b0b4e1a841f78591047a0ba4361829b0df214ac3e082a101422dc41f18d81065908f61a88377047a0e42263c4c7149a06bc53a433186621cba2d6c017032e1a022d3c64f0d1a1d2215dc78505560a8415d85d10d9d160e5b98b9080b3050402c416182c216b22aac1430c89135e1b884d688ef10147db432b8b820caa22fc61d08ed078e2aa81e28813102422f42878b660a1a1ccc3f90731046e01b811a855b035c156457b8b5617522b1c58f0b851476541819714cd142e5d68b6f034e2e0a263c19703462962250c58d101a18d40178f60825704ac694447d8cda101a21ec0a50a6d0e264c084d10711101e257858c873f161c2bf839f03850fa67bb8c8e873f121421e439d8c063e920ccca8314920664506437b81d22682111c2230d2d0b7e33286b2857b19bc6fb42a58aee15f415242bb988e31442e88c4e83df0af415d808a83c7078c314409b85be07ba00ac01501361f84166434b965e06a459542d385a6314c0d48c1e862b03a46aa42d3832e0b4a04dc09b059907961fe85630ab5026e00a8ad50136173c0c481e50629026e6dd809b05990cc60d0819d16fd026e00a87e1013638c4198834982f21e32199c50b11cd0cc60c2809a8613035c055409b81360b32048c0911ef50bee32d878a8543204c2034261985e06cc5d8409b802a1a342e786470fc22b542c2857f0136016c150824309760b741b0810f04c20c52150c01501362b741b883911bbd026e2e780150fc22b5418a83f501362b7417d409b8b9e00543f08ad506122b74198809b161e063a04dc01515aa173c3f083150826005456a85850aee0cc413a85cf0fc20c54150830915ba0be43d9809b1f42214442243318b9e00543f08ad5062a0cc43f08add1a96032218ac5830aee0c542104331802a0a842e787e115aa0c240bd878c836306c43b743159a962682150c6470d1a054c098802f021a042c15043098b0615dc6a5870f0e550bee70084b285f31ccc3bb42ef87c60f7469742e78282051c5fa42db835a2f0a169c19d18150aae3ad8f6e8393))) (q (ReplayFast.packedGroup 6 0xa342f686ab05a20dd419c8482854f19c402086530006183c2bf858909ee13ec28e8f33056e030429180ef05d20dd474f83170d360a9c1338715032e09a43d7846b14c1148e1b98df1062d0ade15b80028a3b1ac4015817d9e5e05f2255c6530956000a28bc00d0c1e15fc27a84f70c0e19dc335814d0462332c197851f1132212c289cad502f9142e20c800d801a128600183a90b0e15e47d3400d9d4e003432985890c3a13d427d84df06c212840f2831104ca063a006cea7001a19c426c8e1f092211a434d8a9b08f113c600183a90af213ec1148de289bf000c1d485870af21d5a26cc04114f60384536400d89ea183c3038677100e194c2c4861d09f600341b084a10952134635485fe801b201c00640ef8b1215e428780ee84d309a400144af94e2052457044ad952e13c455844ab94fa284c74c8a4a8953187418885890af209c41b344a180062b8450e8e9914ad11e62468653000600ec6be88330ea629f423f8978856f2afc6d88a18852711e46f38213151104fe15b813e8297052c1498a7c893301340238a028923000c1ef83e116110ce60388338891b3b3c76a400d831a000c58a83e10ca6000c58a8b0d145200344f844838c1e18543bc8eab038511fe00183a9105511f65348a7113b61a0c53f414b8296052453744799bce2ad209fca7d027e28ba024c04b009228ca236c7fd101214d4400445d9d0e367443344538afe15e422985f087e301d403983f0827b1174537813d145d117609d8147146d114e73c85f488a339b437188ba832b17642f040778d1a16fc2d180770b21034e0ca80d3181d0a2664e8319190109a61eb83e11601080e14482690406328a227c0010029010e108804281870db419484c101850c7e18f836d09b2030a223c62b1b1e02ea219c1ff088e081a10bc21d042e335a214c4910852187c2b7432992ae0ca4454442f8c6225b2214c6030c121242205c4830f610e76074839c87fb139464a43f7888a0f941fb405980b21b541fe428982920a221cec42f07390ff61fe8ca2880f10a42128bae87fb050c0a38bda87ef0f7c1f38d30873f0f942228dc9073d022e25784ad01150fb61da8648878b1dfc60843af83aa0b7a194c32911bd030e0618920873f0f94254439d87da11621cbc0810cb10dfe0af84b286f723e44a4436d914e2374194894a846f249c11b893e86d30ac4441433386fe2372196c5690f2a0caa145c247051506662068198862f1c744aa41cb84960b8c0e542fb808e0fda095c12b19f90bbe62481a918250b9e1488c4b036a2ff2170c0371b1a13b216fc00307521bfa16dc21904363422162c08700fe1162117cf511d2608bc33e42a18992209417042958542137c14a42a189be331a14dc6070c1e19f2089ce6b06aa093408980328533038410c861681e703cc6a9429589ca3312148c1a9035e3052146c5ed0d610a2609f814b182109a60a3813b1869097e22884531aed08f659c8b470a362d02101c13d183507d622b8455011507be10b866683d7229c1b6886283cb25644838369115106662ed819883c7045431541d780060ea454b8ab11b1e3a1c77640bf8afe15e405f85ee83a71acc2e3409d81d202720ddc15f1b4906662f185908307000c1f183d71605030e46c832911450286028804f016d0026061892b01861fe400484ad095e060c06e8f330186250c24c80c3030613741b289ab1372136c43a845d0c5e2614702879d0e9611b41d485a3089a02820c1c001018625520bfc5450871030e061816189a213144a740dd858a0b1c045400980123ccc06e800112a9037600480c39e660004031c4c5129100260048063018613444a140c380121374031c94f098a136c0318984815b154435c4077881a17d2031c51f0cde00ae2d18fac801300044b8800909ba26a2004c4c31291000601585870af2000400183a90ead00061b280010056098c03b85cf0d6612bc07a83f90c1e186c18380c30dae16740a684f709f63c1c3c086bf0846000c1d48615030e05ec0c5818d05ce0e7c076817f052a002404682cb07c6093c031823d015a010436581d714f1018e4f189d913aa277403189de81870d94000802b04c61c4403b4009801229fa03bc5cf07f20c1c0a6843f00060ea427a84f7055e2a8400c85af16323a1c0e9814d09ea13dc3038183033201540f08848805705ec03b85cf01863c1c358802b000207d4169402b80ee05842e7800101ba121401585cd080610ca015c15301ce393c16582cf018a12e413481e30056102c7b0875682c301dc0618f07000207d42e786b108f1030e03b80dd0002173c06186b10d42058425582951de905862e780dd00ee030c6f986b0818700042e78aa103760a5431d40a188061d5a03bc0010b9e061c0bd80770d62193c0b085cb0142030c35540a18b9e02820b0c07702f6061c2e780010f46028635882df0b4e055203bc1ef156605ec0f78001030e173c03b804f0186039c14c870905a6131c2438dbd03ca07aa03bc18708f2061c0bd818b031a07bc06e833102a60584050807706e60e5203bc05b00020a4419881530a3a03742e781eb08fa18d403b8a9909422f8a0f5c55d1dee36ac25c40778f761814242833301aa19a425087b7062e08440f5805d00ee13a47af416185b605820f7c001030e173c16587a306e607bc1c881d883df0e5c23c41d383a6) (q (ReplayFast.packedGroup 6 0x13d45738b1913e21a0c54b40b182be2e5a055cae714520bc454b4019801a002c32980030752162430e857909f602c420c80d904ea0064055866f027e0ba41868627061605d454d8de300e6047c2a7826703060ad410082b503062a6c06c8003007613dc12984b1156a2b444f18dd90461094e27b8a6d13b60fcc118c25510d10806001803b14e212c4563413f801602ac337800d0b1215e4058841904ea187427a84fb03da09bc146820102ea04fa100c0b10832003400c800b015619bc27d85890af209d427a81ed1dbe09bc14683670f921802055c00d003216242bc80b1083209d4307861d09ea13ec30386790bfe0c2c10081750155080630e830b0af2162413a8edf0582214a00cc00d0b1215e4058841904ea002c3398675003102c600680030752187405882010a760c32100c0b105be002c33a8201017213c2100c00d00060ea430e853b062102c616f84f509f602c405c81ec816302c42bc800d0b1209c400e8edf0016080433785790afe17cc00682df0b1218740bc8361045f13d427b88af06ce1f3c5714201801a02c416f80030752183c3038679107e14ec76f87c703df05e411240b18b1215e4006850f04e2002c33982df0c3a05e4055c36106ce2b9a046c4f5115225644a886c910c90226128825513b9006627880b0801b062c005860f0c0e003426f83f9001200640a680f50cf217b420c830702f602240ed84b3059e054c21e401989ee13e400584df00121c5c1fc800d0ca6000c01d822f0cde060c0bd818d01b2006400a808903b612cc0fb813702a621046d085370402023436580ab03dd07de00183a90c1e186c30a84f509f6181c0fb87da803308bc00586b100120062117c57f15aa183c303800d0cf2002c004822f0033063400c8003075215a4266422f89ea13dc04489a283df27740f789ee828f05040a38a1a844b000c5408b0d152e28a45328ad3042a045e213825c801b05ec00640b18b1215e41398003075213d422e400d801600341fc800906fd006e5408a2907062992006c00b0cea011c33984f709f2002438b83eb031a11a435f800300762a045868a2914ca27c40a08700801700340ba800a801b003400d829b0c3a0c3441f8edf01620bfc0a6841900e6180407dc5890af209c42548deb10a502c6250800a803705ec005c00d0536162430e857900360d8400582ff029a1064112822b04ea01f4185836680db126405882b48017002c00ec003075214ea00dc18b0017006c0ea800b001a0a6c303860f0cf601b4303860f001a19ec14d85e9055e1874186883f1dbe14c40a58653049e007407d8a1308fe29bc19a8a6881f71244001803b00823a8c76c823101f6045c36f86db0dea08bc10a8ee0845f1fbc35d401d89ea13dc45f88c11172230c46286330039002e248800d05361874186883f1dbe1364149822f00161f3423c422f94fa284c525847f045d002e26c800d0015006e006829b0006162430e857909be0bfc6ed814d08320824115865704e6036400d81c114fa284c525847f0a120f84117c7cb02350706273819714c1006e00686070c1e19ec14d861d0cae194c15b83770d6237fc18b400b8526124432980031d463b64118800b08d62b3c12e8e670aa9003600681750035028653489751cc2219a00dc01b001a08bc0c48ea9031609dc050867109ea0b44137828d0b12187409fc36106cd006e006822f031606247548277014219c427a82d104de0a3419380d909ee13ec174811f1d3e393409f8003007613ec27c884b0092006c13486bb016e19046ab804f0066023438d89dd0382277a050c00d045e0624754818b04ee162430e836102ae183c3038677029a11a403e80a104a6047c1b342d1845a17b47a84253887603a42a7407d800600ec5708a57095e27945458ab7153e0f84129804b00f908be00183a90b0e15e41178420854f09dc00184f508f908c654984eb152108be0c4800c808f000c1d4860f0c36185427a860704520bf43ed400d854e08c428b800314fa0f8423f8a13008e00340bc86530c1e181c2f6822f02f6112433f833714f2274423d8a2e854f145c3388231008e05e400183a90b1213d42bc817b04ea13c418d428d800613d44f28a8b0e422b8a118c5170ce2011c00681790c1e13dc27d860702f608c42f6822f089219fc19b8e9f13a2212c0bb89371dce24ea118c0470a2e05ec33881790b1215e413a84f102f213d41378041054e08c414642a782f213d413785890af209d4020861d0d620a34254860106b60e3c3af8804851b000c5708a1d13ca2a2c571846b076508c625486010fea223426d87ec808f003402381d58832063a023c00d091a000c1d4860f09ea13dc303818d008e053413184690e321afc2f6828d045e093c1ba81d5013211fc4ba83f3132107561168055003607542418f0681330104001803b07520fac13486bb0c2e1b6c3f389d501322762023c18d054e00342468003046219c406c804714fa292c23f8a7f13b60f8478480790759011e338800307523b942a3807909ce29844f682ad008e0fac1338a068493000c01d83eb04d21aec3208249015e0ab46fa424980060ea44ee87e713aa27a412489ee81b3010453680d913b508c6006860f09ea13dc30386770cd608c4665832f0a3e2264425857f0a250a9e285818f09560034246860f0afe145c15380f5045a) (ReplayFast.packedGroup 6 0x8da009c5890af209d427a80a104de0a3404488670026219200cc00705be002c03380070b1215e4002818b04ea13ec27a85ff001613dc2ad860102ea15fc30e84530bea0c2c12c80f700f9004e0018ee509ce3a3a006c005001615fc2bc85f1044a2a0407b8b19162a139c08a40078312001600380050016003400c8187003600ec009401b801611bc2a64019801a00ac003c0070b12187427a8579001a09d400d801904de0c440f0828c8037003400580f3000e02fa006c1850009001e0c38005800a001c006801b001600ee07e82de803700ac009802b000600ec5408a29163227c4020814107c604fc7608e7505d2093c722846708d22ac2009c557027d003600282630c3a00341878013000e00ac27b84fb06ee117c3c0801b042e137a00dc00300762a0458c8ab103ae01040a383e31aae119a006c013000a098c003802b02f6011423486bf0c1e15fc355800b00061abc0068a8116322ac409e804107c6012c02f801a8057053416f4013800a098c0038003049e004c0bd802b09be085c04a8da915022c646c78041028e0f8c256402b829a073a009c24f000a098c003800b0c1e186c30e861509ee181c015817b06ea11a40dd8f871d2e1afc2468013130e01243d581830c2e02644ed402b80160dd44d840078832001427a84fb04ca0634003802b1dbe1874188800b03f601b4753402b800a063427a84fb04ca1874188800b1f0e02d2003c61d0622002c27a84f71cfa3b440a68ea7015607ea002c0030076162427a8579011a00ac023827501b20064050826f051a0224433800707c601e408b84ff0b9e277450a82b902821c34002898a800f02240018a95144e27bc70a8213000e050425383ab1c05011e015808d0b1202c40468047005615fc2bc817901823b7c2c4857904e21874186800b00060ea476d80bb15822b8c54a820104a21ea2023c02b011a162402380b18d520062023c02b0c3a03ba015c0b709f602c427a81ed05d2023415d8a9b03ee011c0c680d902f607bc07d800b1b8a00ac0a583af03060ad40768a4b142629f423f811a81db002c00183a901da240c3f384e7055a2982076c7af080102de0f7800b0d5e02c4023818d02f6023407d80030752183c30e84f506360c3c1bb8df109ee13ec10382330af215fc2f9860f0c36187430a84f50c0e02dc4a681f5154a15640a981c08163011c0c6817b0c3615e404681ef01f6000c1d4860f0b12185427a8607049e0dd413987db0626088c06c800b00060ea46e2802b02960ebc0c182b50c2e1f9c0ac40478af215fc04681ef01f617cc005860f0d5e19440768371008e11a40058e210b12186c745839110aa099c6e28f8c808f183c30d85790afe02340f780fb0be605ec0c686150386099c24b800b01da0dc41668046811b02c42c484f509f61344058861d062216242bc82710c02002c0f7806706ce023453884e915bd02c600580b103df15fc2bc822f046209242f881ef003210643b542498af2181c005860f0c36162430e8e7913060c341158271152e1e94573864315a508c60bd8a81032e2992117c57f0af217d4112c00b03c62c342748a80842f002c07e420195c629fc5688a95144e298c0208147042a0b820f7cb190016000c1d4861d09ea13dc74383110156231a0e7c00b09ea13dc73e8ed1100e240c410822482b3276c4ec89d500820e0a006c22d0afe16242bc85ef1e9e003209ec0f507f2167208bc00b09ea13dc43381cf0a7a21da03ec36700f902862c4857904e2000c1d484f50141006630e84f509f600640f640fb80161aca079c06705bd03be18880ed80160cea060c4190be502fe300800b09ee13d42ad84530afe15e42fa898304563b7c30e830d083203ea05bc00b0565011e06c848d00060ea42c484f50af2011c077827306360ba406082488163019c26f4095801618741878446808b08b4005860f0c36187430a86071c4238442ac401989e20c32006c00b1eda0b2c04180be8017002c0068e810032002c006829b05fe021473f4019801603cc006c00b030a0b7a005c0190162003400580950cde03b402981ef00aa060c001803b008a0144009813d0d761b6c08b804f016d045e02a805300a2187427a84f70aae0c3c76f87c30fa21f4c15f874315a22b8c31f8a2681db002c076815901620064006861d0312045c185822706860b7a0f7c1ef043a084454e41ef95a2083c557411781da002c4be8019016211c40248ec1012a19bc35f813d001a062415384490b1218740ba836106ce000c57189e514ae0f8c15640ed8162006400580950cde003407684190bda18042ab82771dbe1874187822e81db02c400c800d00160254337806d80060ea42c385790842155c30e830f0b1218043b980b502f20d9c0768a5714e228745638a8b15c62b7c10b806d022d025600680b10c3a07bc1868095009e014405bc175016d07be04a800b00423d6c00c8ec10c1e181c0588679029a025400183a90b0e15e4210804503dd025600c860f0c0e02c433c814d096e15e400580030752161c3438421012a37940a980b5816a05e429b41e18c020d9a058c0b10016003433986751d52062409fc277027d02c600c84f509f6003430e80b10622099427b8e9f0af2181c0058673045a19d40af80030752183c2c3868708420e640af856d09ee078440040b1803202c4005413f8006)))) (q (q (ReplayFast.packedGroup 6 0x5d45c54043808606245b3404380a62ea4105803900a22dfc09d8055178202b436f806508322f0a00dc01b01a210643c1401b85d201445bf80af16ce127436f87350d9a1b6c01b813b01ae2edc02a8bc100a62ea4012805d00862f1c06d8ba301ba1aec7248bbf003613f406183b08037014c5d4820d0052008c03981e904ca093c59180d50035037602a8bc1004a0f5c7248bbe81b70ba40288b7f015e2d9c24e86df0dea00dc09d80551782014c5d4805d04160bcc0328d7d16462f0c1eb8415177d02be17480d7176e014c5d483011746036c0c48b2304ae0bcc37986cb015d036e0c480d081af014c02881bb0fbd0356104820d005203d42f58a0d067e3d4406082ce818711ac0188bc4815b0bc424e406184ae0bc403040298052326405680c3186206a463140c3805205c464c40ad815a05c463140ad829e162c73f8d0301d62d4405686cb1e3502b60c08bed158a3ca40878cf902861b740568ac50ec613b41788cf9020a3352056c18719f500a6014819d186100c60af86751c7500a6018819718c605d40848ccd19f23414273802902f633ec056817916a102b65f680d7037a1ba432086db1c72257203cc40d082e01b202cc4d5073d00c60a9819713a2318a014c13b028230c47268bec80371ed475c82d48007000c014824106e639ac05685ab01b601e4076811b1d2a266400d840f081a1a3c07b8773038a00c402c8389199a0e3c09784951dde38043cc86ad0566030c045c4e909ce344202cc9990b3602e41b980ad199a03b41208773044e093c06e859b0dfa20b406a8ccd049e03c435886af058e17a465b86e700b2022c7ac405981aa016403586170e7e2d0c58e85a1168903c6666824f071e04bc24a8087026e380423985e903a1037637e8bdf169232ec6448cc5194e0f7c107814301e1006e1b9800304821dcc0e28e951cd616ac01489990d1e03dc06d80ad00f2103405c817101aa103c0e087c1049e037409b811d003617a47b38cb7039d006e1b9899900063a5473585ab00521a3c07b817101ba04747cc807f00350476700838f0d620cc206ec373000609043b981dd038a39ac2d5802913321a3c07b80db015a01e408d840d017205c406a81c1077a103c3e08227049e070c06e81c707de0cc47b38b710b062d943c480af05da1b2c36e869d0c7e04740488c1708d60af401d41d18dce32dc3ac806b0c2e0f3c3988b3f047a012c5a041c7972e26620e1c373000609043b981c51d2a39ac2d5802913321a3c07b80db015a01e408d840d0382071c5cb81c2839f02443dc861683870f5405c899902e203543e0824f07de0cc40e18f67071e185c72785e90dcd070e1b981ce838316ac1b980031cd600a44cc868f01ee02b406d807901da10340e181c0839f1ac47cc845a838713a41e641c18b6e250a08dc37302ea39aa078c7b50c2d036e1b9800313323a54120877303ba071c11380b901b6192477880f1052e16fc16740f1852e116a06dc999052e0dcc1208773044e03d42ef82ce8007000c056c2e502ca3132001c0b906e6090471785630ed21dcc4cc82270b561a3c056833d023603c42df8002815b02e41b982411c5e158c3b487731332089c2d5868f02ce02b40198f990182046c1da8b170842182c1db40ad82ca059c07880330bbe0fb2001c3730ac602e41208e2f0ed21dcc4cc82270b56093c347845b0442182c30982e501e202fc2ef85bd0aa61774001864901ba02b44b7813706761e6c18f8d191a1e34545a98ceb0422013406d40f18ac63804167812301e21a1c0c783b50da506ee5d4831916fd06c604c880c83330b1409941958b3e2bc4381825a831b026409a409f9afe027c065413f85020a0a00dc13f05a5001e00d800683173dc45898f630615060e2b085ee82ff15141e3803282fb0ccc482417782ea2f9a0accfc911b905461b884c8829b3f3c3178928829718bc0fc88dc828f192c2b580ba813f027c036413f9aaa0cc2053c28b014d04f655282a30229000e001819480ef000c03b413180063e2a096c0030331047e001840a8237000c0d841178006140208ac0030cb5043e0018150820b000c1dd40fd8006188a07dc0030bf903de0018436813b000c04e40f380061412077c0030b1903b60018d9081b3000c79d40c1800639ba05fc0031e6d02ee00184ba812f000c04b40b7800610b205ac003021d02c60018f1c8157000c17b40a780061792050c0030a2902660018e70812b000c32f408d80061042044c0030f1501f6001810480f3000c6b9406d80061642033c38711d5017e48e817310b9012e1cd83c2809317240bf404780061a3434f8822808b2ed45d2831916e901065b880910caa00ee5cd81a1033a2dea015c36910c100761778197033a3002003c00705ce0674601401b83460b9a00cc019035e068c0db8b80803300640538c4a8033065c0d08b8480270e2c43e400d844210ca005cfd10945001e0cb8290800b0b641a640038006002c03880750972000c096800b07e2015402884f509ee1fc423681d0800700140c080030016003407b80fd029a002c307857f0d46004c003822d04be05f2009c00b11e6078a006c01d0009001e42188f312ad000e0028181003200340058005000e16242bc818b04ea0b7c07b81750c02000c1d484f509f61acc0098de303da021408f854f0ad2099c797813102ee) (q (ReplayFast.packedGroup 6 0x524273847300d60f6c007874d0e9e1ce43208125077e3474008809d1a4232bc20a830916a90276239806b012a348c1ed8037195e0524273800f0ea61cec06f8444812b00dc65781971dde31aa035c06b006e32bc0cb849518d501ae2118037195e01ac69184e71f56065c2718c6b161e2acc4ad406b88462ba42428d1f084a10ac6908bbb07f20272026c4131a4100de0c0803701a2383c0748d2317f605142398d2107ca1394007874f0c82061478d8b54806f3a046dd84851a3e348421283d9009a12042438473029e2ba440680391c9a00bc085805b17f600dc2cd802901c203ac68e81250e6202540ad8d0b016a01aa04ac03715d2025433682db1a1601ae0a1806a81d70fd47b0862d097102d6685820f0432087410a8ced19f6349405a8cde81d305c463540b5838a124c57481071a36148405a809918d6069c61c40dd8966192c25c40db8b9203b206bc355007d035611f8f6a8117022c65184e5194103460a78e7e81871614350884c815b0dac11c8194803716142be80e90111000e00d8002814f006c0bf409f8036051a024c01b0091025e00d842880fb006c08b4077803603ea03ac01b064101ce00d85f880e3006c2bd406f8036169202bc01b0a05014e00d856e809f006c2b5403f8036159a01ec01b0a8900ee00d85408067006c019400d801a1ab42d185bf0d1a013c6f88053007a387423780890d32015c01f803b091d00fe6e284648077006c00686ad007a013c05d805705ba1a3402d8df108c216fc2d1856700da15041598e1d01121a646a9805300de14bc288811f007e00ec273803b09ca1e22037c2dd00b61bdc0fe806e80af16fc02786ab1be21a3400686ad007a014c02b406f86e2389202bc5a31c3a354c044806f0176016c02b80b517cd01be1ac815480ab13a4680403d80a6013c6f885bf0d561a3402a803d00de1a64765832c80df02ec02d85a3013e054403e805706b206040aa40578b460e94036403d80aa013c6f885bf0d5602ec16e868d0746015c05f803c80af006c16e805b049a092c1a8803300fa0c3201ec05b0b4616fc346806d04da0e8403e803c80ab013c00d82dd00b6159c0bb815080a7013c05d8e4d021a33340a8405180a218dc1444051878a3052027c00d0d3e37b4006804f0d3e006c125824d1af6374c1b8817502ca0a840bc826b00660c9411483b503d1013e006869f1af6193432786110d1a113422a83d30036179c02d8413081a04b41d38fb9049a092c26b8032801b0dc40278e830019013e00d82dd00b6013c327856700ed013e25a801b0b7e147c2d185f10bea0fec22b8f3305ba016c005804f1abe396402882a9060a11dc03b83590225014600d82dd061a0c2c115812103e9013e308897e801b3ccc00d82dd1f2216fc2d1804f1cd636bc1b0800d1ee2062c2c78f63015a0c2c11382c903ea1a1c78a85ee809f12d416e805b0b4616fc346835900da1014027864d1abe02d4231404f80361a342df85a306b201b420280d905ba3e442bd801b0b463dc47b1830d0616040c1138033059207d40ef8083030501060528c92804306745ca401f8b2a0c7200dc01b00421fe200dc8150036010435680d10bce01c40378891037e007a020c06f01a201d404b8458803f01cc0388341009e014402088088037034440a8097003601bc03a84590b7e2b5200dc06f01a201d404b8459082610644398071056612e400f833f00523a0c02b801b0982205a00dc04f003601540298051018631146798d37098234cc5b0827f041a0f5c40c812905f5015e02a881f106e20a440d849b00ad007e037807508b216fc346840d00e2013c0288073097a36d4053801e8043130c3fa401f8f1a008400f816881a3013c02a84350fda0344267883081a313043fc40c38792126c41740b38b6216ea057ccb3032e31b2056c5490eb1029627483fc80d3100c0344097809e015444d40698b5601b2032c097014901862178028809703ac0df40439b26383c3278098807306c42438dba804b04246c9402382ae048a00dc01b177605ec00d8bbb030e01443c6401b80362e7c0c2801b173e060459180d7176e014c5d4805116fe01c45b380391746008c312802500ea0ee45b3805116fe0ba424e86df0e8a014c5d480391746035c5db82f50272006c5cf836500aa2f04039805d09fa37bc2868bc70422146c1ee86390a8600a42e7869080472c8c01182e90085008e0288b7f00a62ea401c8ba3004616e2021c05517822efc0288b7f093a1b6439c804308a22f12021c055178201445bf813901f2399402a8bc107ae035c5db80531752030c0ed8bc708e6146c025403984ae02ca011cbbf00a22dfc09c80f900362e7c06b8bb700aa2f04011807300ea13f40308ba303ce00e42358bc504f219d429340398dca046200dc055178201445bf802300e604ec00d80391746079c2dc824f09fa010c59180d10a522d9c0328bbf073601a402a8bc1177e0f5c0288b7f01ae2edc03880751cbe11ac5e280c30a4e12e2032c0551782014c5d4805d0a1a2f1c10883dd0c2d010e02881b9069100e60288b7f027601545e08053175200e41058043177e02bc0c48b67015a1b7c20a8065178502be0298ba9003601445bf8b2304ae02cc2948b668087014c5d4820b007201445bf813b00aa2f0402e83d700862c8c06882570d7602cc3208b671d8a) (ReplayFast.packedGroup 6 0x23400181d5083e10741aa8f4d03da00cc01f818c8067112c33281c9008222a2012ce4d0012006c35986a1005609ec347835902ce125477789d119ca021c0428025009e122473d80330a9608140e5850700da100c16280458082037c48d40338a6233941bc827b007215940f886f702f2166404981c910a500964e8808500363394777849502ca059c1ab8e4d00121acc015827b014e1a3c023862d1f1a1fac01986f7040a072403a802480670214001809b0392072c0198409004b0b1402088bd09b622d200dc025016a009413d801b01a62c3c0538e408037003c783808f0192182c03f801a801f04cc09a807f001d009613d802501ca061c3ba402582e206940c3802480570024053837101861aac0048371018609ec359868f00b60144077802b008a06fc0728b6f035a05c45ff404580561a3c02d805101de0ba417c82ab01b2303c7658d55062a0d6421181ab0f222cb404084e9080605d403681511796106c33884650e4a1d041fb402b8d1e016c02880ef0ca606cc0d4819d00560be415580d91aaa0c541ac80811926100c0ba806d02a22f4c20d846501f232440528729192900ae02881bf01ca05c45c1402998560f040d98f02801300243f080290056246c27089368057002401487e100b100a60048ddf014e1a8c2bb87e106f200e4015805d00be01540f9805307263d142988045017a247435c81730051011601c8285008a1c1a02fc4cf11b101766ba84cf123d015615880a70d4615dc3f0805307263d142988055017a017c35c891c80ab1f8428c8679099e18d448e40538ece011635b84cf12461d9448a402b8012377c05386a30b0a15dc6ba87e106f209ec01c891b12a6237c05e802b0de20abc4cc8316805714c47748e5b0d72077c04f8be6805309ec165803901c200a426d84d2804f0b8c172807c80130acc0158027001209ec01c8015014e1a8c022801305a6066414a4045892a2c3c198885b019d00ae06d8027804e00e4004801504f602a4022802905620c5c34480550676345c42c4027801209ec013802b008a00a418b84bf01c1009e16e800904f60dbc6d7849501b63d2c038833080132a8413d80a70012016c05d82dd06e211847a58053094a02ac198400984f62a8419d805d0652018448d80bd176e03240658b0f00fe009c097800880c309ec7068bb7017a246a02ec27b098a000c0704021836a0082028c3710111012e3468066808b029c0e9403980c62552009c37300e1002e3278f070d56012c01c81d901d6004c337872d0c9e3c1c355804b0016017400181e48017172c2c2857700161bbc6bd83030eba3bbc048806106fa01440d0804480c3238442b88e480bb3c1c02bc4cf098a2462009c64f0d56002c2e581790dda380472789d1002500e601c8ca9036e2e4a025ce31016e039c376403983462ee201ac0f105d63154610819118f100c6611827f16e9004e3778f070c9e123a008c4170021003e01380c48013319c6538191186d000601880ed02ba36d42fb8073009606fc7948f01019a03cc02d802900ba000413d8e09012a087c004800f070a00e46948d2b16ae30fc1f3821b006a095409588e5024e1af2000c15d1b6a03b407981bf009600c4039800103b2004c004c0091c39004e0ae8db51e02012c0078013005234ac5ab8bbd0436095403040018052020c000812b0146003c06e825500ae0e141be86a50dda2162039c07301db03b47ca407382ba06fc0798e1d0cc203d4121817100e6157a07ac39502e23612079c3971f2903c63918ca080ab1acc015849f00a9027e0b3809e80e3216c03840ed8ce6387205fcf070d1a113405f829f1be502a62e780a881c7029c6f840cf82da05bc37640b7816e1bb2063cf6917a502be0638958814f191c15984cb014d02a63598054814f029c3278936811f023c5878362814f193c04ec4c5126900ae359802a81331efc345402183660082047c2471afd016626784cb122d00661a581970139002e00c80071c9a063c765835f0152023c263838500161ac4057400b81c63b2c00582450119002e0718ecb00160a74046400b814e38c476584f3054a0d9c20c832b00b6002c02c848b013102a600c80070dde39340c78e311e0e04d4099802f010e10641e880fe811f023c0d181af1891023e654819718d1018604780cf12f602a202ac2cb00c100ae165802a80830104273805480d3110c29f85d28023004409e40678b9201a2009c067002503ae2b886ae81d305f44a740e185960dec01440df880e0d1206cc2ab161e0be205bc5cb1bd20d1a015c02b005102ae1b8816b015502d61f481b703462e3a055c2dd0bf5029e765828f017e38c2033c38d00cd004e009888e813b067459440958b0215ca044c3370242132202cc5cd00b2029a03bcbcf18c211ac62f4071830a01ae120819280cb03242e08088805700ac49e405981b20192021c68d008501360388002807700ec03b40378cca03f2012c02506ba0b946c9401b825e04cc230810b01e500462188115003602da007c01118d6003c0d48c388023003c61c8171033a32ba007c037195e065c6358495006e32bc57480951a46139c0078d1f09161224008804d09aa3ea44be89570202016c055867a809b00dc65780951a46139c4954011806e32bc04a8d2309ce11cc035804d0292037c02c82c2801f00dc65780951a46))) (q (ReplayFast.packedGroup 5 0x1e7c3b080b90b560dd406a800500de251400f84cb128e24d41e58802803b2414002c4c5000a241c26e8001098a256a002c4c50b6e13142eb816309ba24ac159895b0b9200144328faf06f218f2002c5d709ba256c495804b000a1e5c3b24005846a058c6a3800511bd006e2cb80b30efa1adc260814c8007000c1b640018b9e000200cc0bf007100562e780e08027019401c400d801a00e2008cf330071003e34c8038801716fc01c40098b4600e2003c44d0071000e26283288003038c0008887098a2212000c00104f60b2c0038d7b0005001e13d800105960024350804c8003001c13d801300720004158886304f6131418b400780720004158827b000e0c5c2628862800f0dcc120800700d605e41b040078016000400380090d4209ec1718357069e0b9401e801100d63b2c007401180121a841aa868f05c60b9401e806d0b260d5c30f834f05ba182c01c86b3056216cc13d80a7062e1ecc3d6885306461e7c3b0800f1d96063c7268019003a00ec20b8023006e1cdc04c808b040601a414c8034801f055421c8e4d03a9002e01c8001000e002435082b1001e0b8c1728011004e002a008c0390002002435082b100fa2192007c03900020ac4003800f0022217426d8862802331340bc806a801f00e41588353001e3134432400f86a600e41588c4d0015001e0538e4100720004158827b000e0c5c005c86309822172003c00706e6002c6e5400784f6001c00a86ef040d001e0038001001e004200ac2e304963782008c00700020084018400f827e066c0cf827d16d9001e13d80a7000e39045874001801209ec347801b0d421acc0078f290002383c6c980430b1616a4068802f005a11840588663010607fc7c687590d260f3a000c00f030e00e4004802b00361acc007827b002600040088c2b005206cc0d4807f1756355462d4011814e02bc0b88097098a132c0f5899c80033ca4053868f002a113c33280371d020004780815d01ae098401480af0882358417182e51ad201240e488a2801f002400d86b3005609ec3478039001e036415582f906a60d5c18a8ecb00d60f040578041002a199408f80fe801f002400d86b304f6029c34780391c9a00947658475001e063c1a7844f006600441ce8041008a24aa008c7e300fe004401f4033801e104c01987e300fe00fe07f80c880671fac05040259c9a002400d86b30d42029c3478039004a0d3c227835306a200fc03c8041006624ac05087eb008b01dc0cb80c7192900fe359827b031a04cc09a8663010e021403f802f005a07fc088803311361162019c43500890096726800900361acc350802b014e1a3c0128e6b031e) (q (ReplayFast.packedGroup 3 0xe3c002800100161a340078009000e003400981310676000c77b808a802b015c783800100320e42002c0110003005400080050bae24a40a5894e802b005400280e9000a00544a785d7125218bc0ac4015802a001448c84cf1285005600a85d7000a24a4317868d003a0304431807b11b900562eb8005125218bc00e8597110a16cc11d801f10c623e400a8fb5015a005c3cf81cd0c8e250c00d877b123214c42e48f7d128a0e042998287128d007e00e8005110a08ec2eb859705ae229c002806f128a13bc2d580b9110a16cc2eb89290b2e1a144a187650f3e1dc41ff801f087e110421089190a4a03fa00fc5d70eca) (ReplayFast.packedGroup 1 0x205847e2895b0003000400180110565000e00184cb0139000e02b80151e0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23320 : (runProg 6 (evenMask 217) (s23320,get4 s23320 0) p23320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h91 h96 h102 h110 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u102 (R u78 Z2383 78) 102) 110)
  have u106 := (R u110 (R u102 (R u78 Z2392 78) 102) 110)
  have u126 := (R u110 (R u102 (R u78 Z2394 78) 102) 110)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23320 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4452 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,Z6070,Z966,Z966⟩,⟨(R u53 Z1885 53),Z7178,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z169 68),(R (R Z5236 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R Z6346 u64 64),Z1137,Z1137⟩,⟨Z2219,Z7414,Z2219,Z2219⟩,Z3104⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z6634,Z1328,Z1328⟩,⟨Z2581,Z7673,Z2581,Z2581⟩,Z3531⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z5725 u109 109) u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u15 Z1567 15),Z6917,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u117 Z2743 117),Z3829⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4563 u106 106) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z6142,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1973 102),Z7209,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z218 65),(R (R Z5327 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,Z6412,Z1172,Z1172⟩,⟨Z2254,Z7438,Z2254,Z2254⟩,Z3246⟩,⟨⟨(R u78 Z478 78),(R (R Z5605 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1367,Z6725,Z1367,Z1367⟩,⟨Z2648,(R Z7758 u64 64),Z2648,Z2648⟩,Z3586⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5799 u112 112),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u65 Z1698 65),Z6957,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2780 117),Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4655 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z6213,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2038,Z7281,Z2038,Z2038⟩,(R u57 Z3010 57)⟩,⟨⟨Z317,(R Z5398 u112 112),Z317,Z317⟩,⟨Z1215,Z6486,Z1215,Z1215⟩,⟨(R u47 Z2403 47),(R Z7473 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3355⟩,⟨⟨(R u4 Z557 4),(R (R Z5624 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z6786,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2680,Z3690⟩,⟨⟨Z811,(R Z5860 u126 126),Z811,Z811⟩,⟨Z1788,(R Z7021 u64 64),Z1788,Z1788⟩,(R u117 Z2835 117),Z4252⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5118 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1107,Z6274,Z1107,Z1107⟩,⟨(R u121 Z2125 121),Z7338,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3088⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z6550,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z7567,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3418⟩,⟨⟨Z599,(R (R Z5640 u32 32) u96 96),Z599,Z599⟩,⟨Z1498,(R Z6877 u64 64),Z1498,Z1498⟩,Z2716,Z3778⟩,⟨⟨Z901,Z5982,Z901,Z901⟩,⟨(R u4 Z1833 4),Z7083,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2898,(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4460 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,Z6094,Z970,Z970⟩,⟨(R u117 Z1909 117),Z7186,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z173 68),(R (R Z5241 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1154,Z6358,Z1154,Z1154⟩,⟨Z2230,(R Z7422 u64 64),Z2230,Z2230⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5515 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,Z6654,Z1335,Z1335⟩,⟨Z2600,Z7695,Z2600,Z2600⟩,Z3539⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5755 u106 106),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1571,Z6930,Z1571,Z1571⟩,(R u117 Z2748 117),Z3837⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4592 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z6166 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u47 Z1986 47),(R Z7226 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z249 u14 14),(R (R (R Z5345 u32 32) u96 96) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1179,Z6422,Z1179,Z1179⟩,⟨Z2267,Z7444,Z2267,Z2267⟩,(R Z3261 u111 111)⟩,⟨⟨(R u15 Z500 15),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1398,Z6748,Z1398,Z1398⟩,⟨Z2660,(R Z7786 u64 64),Z2660,Z2660⟩,Z3594⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z5819 u109 109) u112 112),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1712,(R Z6970 u64 64),Z1712,Z1712⟩,(R u117 Z2786 117),Z4127⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4676,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R Z6232 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2055,Z7297,Z2055,Z2055⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z332 u79 79),Z5404,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1229 u96 96),Z6502,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u47 Z2407 47),(R Z7488 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3373⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1470,(R Z6792 u64 64),Z1470,Z1470⟩,Z2693,Z3707⟩,⟨⟨(R u65 Z851 65),(R Z5866 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z7038,Z1805,Z1805⟩,(R u117 Z2846 117),(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5122 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1117,Z6294,Z1117,Z1117⟩,⟨Z2150,Z7353,Z2150,Z2150⟩,Z3092⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,(R Z6568 u64 64),Z1288,Z1288⟩,⟨(R u47 Z2463 47),Z7586,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3470⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z5645 u32 32) u96 96) u126 126),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1507,Z6901,Z1507,Z1507⟩,(R u53 Z2722 53),Z3787⟩,⟨⟨Z913,Z6002,Z913,Z913⟩,⟨(R u4 Z1838 4),Z7107,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2903,(R (R Z4370 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4466 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z6106,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z7191,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z180 1),(R Z5260 u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,Z6378,Z1160,Z1160⟩,⟨(R Z2238 u111 111),Z7426,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z431 65),Z5539,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,Z6682,Z1339,Z1339⟩,⟨Z2607,Z7718,Z2607,Z2607⟩,Z3548⟩,⟨⟨(R u15 Z706 15),(R Z5774 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6935,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,(R u117 Z2752 117),Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4624 u109 109) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z6178,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2013,(R Z7237 u64 64),Z2013,Z2013⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z256 78),(R (R (R Z5350 u32 32) u96 96) u126 126),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1186,(R Z6446 u64 64),Z1186,Z1186⟩,⟨(R (R Z2289 u106 106) u112 112),Z7459,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R Z543 u91 91),(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1418,Z6765,Z1418,Z1418⟩,⟨Z2666,Z7810,Z2666,Z2666⟩,Z3633⟩,⟨⟨(R u15 Z722 15),(R Z5839 u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1736,Z6976,Z1736,Z1736⟩,(R u53 Z2809 53),Z4146⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4727,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,Z6242,Z1087,Z1087⟩,⟨Z2062,Z7305,Z2062,Z2062⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z339 4),Z5409,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1234 u96 96),Z6526,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z7502,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3380⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1475,(R Z6828 u64 64),Z1475,Z1475⟩,Z2703,Z3727⟩,⟨⟨Z885,(R Z5950 u64 64),Z885,Z885⟩,⟨Z1815,Z7068,Z1815,Z1815⟩,Z2878,Z4292⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5126 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,Z6310,Z1124,Z1124⟩,⟨(R Z2161 u46 46),(R Z7397 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3096⟩,⟨⟨(R u68 Z377 68),(R (R Z5468 u91 91) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,(R Z6600 u64 64),Z1305,Z1305⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7599,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3489⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5649 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u78 Z1532 78),Z6906,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2732 53),Z3799⟩,⟨⟨Z917,(R Z6026 u64 64),Z917,Z917⟩,⟨(R u68 Z1854 68),Z7123,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2907,(R (R Z4436 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4520,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z6122,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z7196,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z208 65),(R Z5276 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,(R Z6400 u64 64),Z1165,Z1165⟩,⟨Z2242,(R Z7433 u64 64),Z2242,Z2242⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1349,(R Z6710 u64 64),Z1349,Z1349⟩,⟨Z2613,(R Z7732 u64 64),Z2613,Z2613⟩,Z3577⟩,⟨⟨(R u15 Z710 15),(R (R Z5789 u109 109) u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6940,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R u53 Z2757 53),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4649 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),Z6194,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2027 u111 111),(R Z7256 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R (R Z5375 u106 106) u112 112),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R Z1208 u32 32),Z6462,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2294 u106 106) u112 112),Z7466,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3341⟩,⟨⟨(R u4 Z548 4),(R (R Z5619 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6780,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2671,(R Z7832 u64 64),Z2671,Z2671⟩,Z3642⟩,⟨⟨Z758,(R (R Z5852 u112 112) u126 126),Z758,Z758⟩,⟨(R Z1762 u106 106),Z6992,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2821 53),(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1097,Z6260,Z1097,Z1097⟩,⟨(R Z2081 u112 112),(R Z7331 u64 64),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z6538,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2415 47),Z7516,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3412⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1487,Z6857,Z1487,Z1487⟩,Z2710,Z3737⟩,⟨⟨Z890,Z5966,Z890,Z890⟩,⟨(R u4 Z1825 4),Z7076,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2892,Z4310⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5184,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,Z6322,Z1128,Z1128⟩,⟨(R u47 Z2196 47),Z7405,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3100⟩,⟨⟨(R u1 Z389 1),(R (R Z5491 u91 91) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1319,Z6622,Z1319,Z1319⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7642 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3496⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z5717 u109 109),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1553,Z6911,Z1553,Z1553⟩,(R u117 Z2738 117),Z3823⟩,⟨⟨Z941,Z6038,Z941,Z941⟩,⟨(R u68 Z1862 68),Z7135,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2911,(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4454 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u91 91),Z6074,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z7179,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z170 68),(R (R Z5238 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R Z6348 u64 64),Z1146,Z1146⟩,⟨Z2223,Z7416,Z2223,Z2223⟩,Z3105⟩,⟨⟨(R u65 Z418 65),(R (R Z5512 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1329,Z6646,Z1329,Z1329⟩,⟨Z2582,(R Z7677 u64 64),Z2582,Z2582⟩,Z3534⟩,⟨⟨(R u78 Z692 78),(R Z5731 u109 109),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1568,Z6920,Z1568,Z1568⟩,(R u117 Z2744 117),Z3830⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4567 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),Z6146,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,Z7218,Z1977,Z1977⟩,Z2946⟩,⟨⟨(R u65 Z219 65),(R (R Z5341 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1175,Z6414,Z1175,Z1175⟩,⟨Z2256,Z7439,Z2256,Z2256⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z5606 u32 32) u96 96) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1394,(R Z6730 u64 64),Z1394,Z1394⟩,⟨Z2649,(R Z7762 u64 64),Z2649,Z2649⟩,Z3589⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5801 u112 112),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u65 Z1700 65),(R Z6958 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 (R u102 Z2782 102) 117),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4659 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z6214,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2047,(R Z7282 u64 64),Z2047,Z2047⟩,(R u57 Z3012 57)⟩,⟨⟨Z323,(R Z5399 u112 112),Z323,Z323⟩,⟨Z1218,(R Z6490 u64 64),Z1218,Z1218⟩,⟨(R u47 Z2404 47),Z7477,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3357⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1446 u96 96),Z6787,(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2689,Z3691⟩,⟨⟨(R u1 Z814 1),Z5861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z7026 u64 64),Z1789,Z1789⟩,(R u117 Z2836 117),(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1113,Z6286,Z1113,Z1113⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z7342 u64 64),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3089⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z6562,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z7576,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3420⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5641 u32 32) u96 96) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1499,(R Z6883 u64 64),Z1499,Z1499⟩,Z2717,Z3780⟩,⟨⟨Z903,Z5986,Z903,Z903⟩,⟨(R u4 Z1834 4),Z7087,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2899,(R (R Z4340 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4462 u32 32) u96 96) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R Z6098 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),(R Z7187 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z174 68),(R (R Z5244 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1155,Z6362,Z1155,Z1155⟩,⟨Z2235,Z7423,Z2235,Z2235⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5516 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,Z6666,Z1336,Z1336⟩,⟨Z2601,(R Z7696 u64 64),Z2601,Z2601⟩,Z3540⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z5756 u106 106),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u15 Z1572 15),(R Z6931 u64 64),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u117 Z2749 117),Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4599,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z6168 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u47 Z1995 47),Z7228,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z5346 u32 32) u96 96),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1180,Z6426,Z1180,Z1180⟩,⟨Z2268,Z7447,Z2268,Z2268⟩,(R Z3263 u111 111)⟩,⟨⟨(R u15 Z512 15),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1403,Z6749,Z1403,Z1403⟩,⟨Z2661,(R Z7796 u64 64),Z2661,Z2661⟩,Z3596⟩,⟨⟨(R u15 Z719 15),(R (R Z5822 u109 109) u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1726,Z6972,Z1726,Z1726⟩,(R u117 (R u102 Z2789 102) 117),(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4683,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z6234,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2056 u38 38),Z7298,(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z333 u79 79),Z5405,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1230 u96 96),Z6506,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z7492,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3375⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,(R Z6805 u64 64),Z1471,Z1471⟩,Z2694,Z3710⟩,⟨⟨Z859,Z5867,Z859,Z859⟩,⟨Z1808,Z7041,Z1808,Z1808⟩,(R u117 Z2847 117),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5123 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1119,Z6298,Z1119,Z1119⟩,⟨Z2151,(R Z7361 u64 64),Z2151,Z2151⟩,Z3093⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1299,Z6570,Z1299,Z1299⟩,⟨Z2472,(R Z7587 u64 64),Z2472,Z2472⟩,Z3471⟩,⟨⟨(R u78 Z679 78),(R (R Z5646 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1509,Z6902,Z1509,Z1509⟩,(R u53 Z2725 53),Z3789⟩,⟨⟨Z914,Z6006,Z914,Z914⟩,⟨(R u68 Z1848 68),Z7108,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2904,(R (R Z4372 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4467 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z6110,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z7192,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z202 65),Z5262,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,Z6382,Z1161,Z1161⟩,⟨Z2239,Z7428,Z2239,Z2239⟩,(R Z3180 u64 64)⟩,⟨⟨Z436,Z5585,Z436,Z436⟩,⟨Z1340,(R Z6685 u64 64),Z1340,Z1340⟩,⟨Z2608,Z7721,Z2608,Z2608⟩,Z3550⟩,⟨⟨(R u15 Z707 15),(R Z5778 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6936,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2753,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4626 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,Z6182,Z1018,Z1018⟩,⟨(R Z2024 u111 111),Z7242,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z262 78),(R (R Z5351 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1203 u32 32),(R Z6448 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7460 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z5616 u32 32) u96 96) u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1419 u32 32),Z6766,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2667,(R Z7811 u64 64),Z2667,Z2667⟩,Z3635⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5842 u112 112),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R Z1738 u38 38),(R Z6981 u64 64),(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u53 Z2810 53),(R Z4158 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5075 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z6246,Z1088,Z1088⟩,⟨Z2066,(R Z7306 u64 64),Z2066,Z2066⟩,Z3052⟩,⟨⟨(R u4 Z340 4),Z5411,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R Z6530 u64 64),Z1235,Z1235⟩,⟨(R u47 Z2412 47),Z7510,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3382⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,(R Z6838 u64 64),Z1476,Z1476⟩,Z2704,Z3729⟩,⟨⟨Z887,Z5954,Z887,Z887⟩,⟨Z1816,Z7070,Z1816,Z1816⟩,(R Z2880 u64 64),Z4296⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5175 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,Z6314,Z1125,Z1125⟩,⟨Z2189,Z7400,Z2189,Z2189⟩,Z3097⟩,⟨⟨(R u68 Z378 68),(R (R Z5472 u91 91) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1313,Z6602,Z1313,Z1313⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7626 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3491⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5650 u32 32) u96 96) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1534 78),Z6907,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 Z2735 53),Z3800⟩,⟨⟨Z935,(R Z6028 u64 64),Z935,Z935⟩,⟨(R u68 Z1857 68),Z7126,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2908,(R (R (R Z4438 u32 32) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4524 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z6126,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z7197,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z212 65),(R Z5287 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1166,Z6402,Z1166,Z1166⟩,⟨Z2243,Z7434,Z2243,Z2243⟩,Z3211⟩,⟨⟨Z464,(R (R (R Z5601 u32 32) u96 96) u112 112),Z464,Z464⟩,⟨Z1358,(R Z6712 u64 64),Z1358,Z1358⟩,⟨Z2623,(R Z7740 u64 64),Z2623,Z2623⟩,Z3581⟩,⟨⟨(R u15 Z711 15),(R Z5790 u109 109),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u1 Z1663 1),Z6941,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2758 53),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4650 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),Z6202,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2028 u111 111),Z7259,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z3001 57)⟩,⟨⟨Z281,(R Z5376 u106 106),Z281,Z281⟩,⟨Z1209,Z6466,Z1209,Z1209⟩,⟨(R u47 Z2306 47),(R Z7467 u64 64),(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3351⟩,⟨⟨(R u4 Z551 4),(R (R Z5620 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6781,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2672,(R Z7836 u64 64),Z2672,Z2672⟩,Z3645⟩,⟨⟨(R u15 Z765 15),(R Z5855 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R Z7000 u64 64),Z1765,Z1765⟩,(R u53 Z2822 53),(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5102 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1098,Z6262,Z1098,Z1098⟩,⟨(R u57 Z2086 57),Z7333,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1250 57),Z6542,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z7520,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3413⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1495,Z6861,Z1495,Z1495⟩,Z2713,Z3741⟩,⟨⟨Z895,Z5970,Z895,Z895⟩,⟨(R u4 Z1827 4),Z7077,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2893,Z4312⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5195 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,Z6326,Z1129,Z1129⟩,⟨Z2198,(R Z7410 u64 64),Z2198,Z2198⟩,Z3101⟩,⟨⟨(R u1 Z392 1),(R Z5494 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R Z6626 u64 64),Z1322,Z1322⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3498⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z5718 u112 112),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1564,Z6912,Z1564,Z1564⟩,(R u117 Z2740 117),Z3826⟩,⟨⟨Z942,Z6042,Z942,Z942⟩,⟨(R u68 Z1863 68),(R Z7136 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2917 57),(R (R Z4446 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4456 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z968 u91 91),Z6078,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z7180,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z171 68),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1150,Z6350,Z1150,Z1150⟩,⟨Z2224,Z7417,Z2224,Z2224⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1330,(R Z6650 u64 64),Z1330,Z1330⟩,⟨Z2585,(R Z7681 u64 64),Z2585,Z2585⟩,Z3536⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5737 u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u15 Z1569 15),Z6923,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u117 Z2745 117),Z3833⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4579 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z6150,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u47 Z1982 47),Z7220,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u57 Z2947 57)⟩,⟨⟨Z225,(R (R Z5343 u32 32) u96 96),Z225,Z225⟩,⟨Z1177,Z6416,Z1177,Z1177⟩,⟨Z2264,Z7442,Z2264,Z2264⟩,Z3259⟩,⟨⟨Z493,(R (R Z5607 u32 32) u96 96),Z493,Z493⟩,⟨Z1396,Z6733,Z1396,Z1396⟩,⟨Z2658,(R Z7768 u64 64),Z2658,Z2658⟩,Z3591⟩,⟨⟨(R u15 Z716 15),Z5802,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1703 65),Z6962,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2783 117),Z3882⟩⟩,⟨⟨⟨Z88,(R Z4669 u112 112),Z88,Z88⟩,⟨(R u117 Z1062 117),Z6226,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2052 u38 38),(R Z7286 u64 64),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z328 u79 79),(R (R Z5401 u112 112) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1221,(R Z6492 u64 64),Z1221,Z1221⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z7478 u64 64),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3359⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z6788,Z1447,Z1447⟩,Z2690,Z3692⟩,⟨⟨(R u65 Z840 65),(R Z5862 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R Z7030 u64 64),Z1799,Z1799⟩,(R u117 Z2843 117),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1114,(R Z6290 u64 64),Z1114,Z1114⟩,⟨Z2138,Z7347,Z2138,Z2138⟩,Z3090⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z6564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2459 47),Z7579,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3422⟩,⟨⟨(R u78 Z631 78),(R (R Z5642 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1500,Z6886,Z1500,Z1500⟩,Z2718,Z3784⟩,⟨⟨Z908,Z5990,Z908,Z908⟩,⟨(R u4 Z1836 4),Z7089,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2901,(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4464 u32 32) u96 96) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z6100 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z7189,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R u121 Z2935 121)⟩,⟨⟨Z175,(R (R (R Z5245 u32 32) u96 96) u126 126),Z175,Z175⟩,⟨Z1157,Z6370,Z1157,Z1157⟩,⟨(R Z2236 u111 111),Z7424,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,(R Z6670 u64 64),Z1337,Z1337⟩,⟨Z2602,Z7699,Z2602,Z2602⟩,Z3546⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z5758 u106 106),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u15 Z1573 15),Z6933,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u117 Z2750 117),Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z6170,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2007,Z7229,Z2007,Z2007⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R Z5347 u32 32) u96 96),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1181,Z6430,Z1181,Z1181⟩,⟨Z2276,Z7451,Z2276,Z2276⟩,Z3295⟩,⟨⟨Z517,(R (R (R Z5611 u32 32) u96 96) u106 106),Z517,Z517⟩,⟨Z1404,Z6752,Z1404,Z1404⟩,⟨Z2663,Z7801,Z2663,Z2663⟩,Z3613⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5836 u109 109),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R Z1734 u38 38),Z6973,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u53 Z2807 53),(R (R Z4139 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4704 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z6236,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z2059 102),Z7299,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u121 Z3036 121)⟩,⟨⟨Z334,Z5407,Z334,Z334⟩,⟨(R Z1232 u96 96),Z6510,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u47 Z2409 47),(R Z7500 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3376⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,Z6821,Z1473,Z1473⟩,Z2697,Z3725⟩,⟨⟨Z864,Z5915,Z864,Z864⟩,⟨Z1813,Z7042,Z1813,Z1813⟩,(R u117 Z2848 117),(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5124 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1120,Z6302,Z1120,Z1120⟩,⟨(R Z2157 u46 46),(R Z7369 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3094⟩,⟨⟨(R u68 Z372 68),(R (R Z5456 u91 91) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,Z6578,Z1300,Z1300⟩,⟨Z2507,(R Z7596 u64 64),Z2507,Z2507⟩,Z3472⟩,⟨⟨(R u78 Z680 78),(R (R Z5647 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1518,Z6904,Z1518,Z1518⟩,(R u53 Z2729 53),Z3794⟩,⟨⟨Z915,Z6010,Z915,Z915⟩,⟨(R u68 Z1851 68),(R Z7117 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2905,(R (R Z4428 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4468 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),Z6114,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1963 102),Z7193,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z206 65),Z5263,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,Z6394,Z1163,Z1163⟩,⟨(R Z2240 u111 111),Z7429,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z440,(R (R (R Z5598 u32 32) u96 96) u106 106),Z440,Z440⟩,⟨Z1346,(R Z6686 u64 64),Z1346,Z1346⟩,⟨Z2610,(R Z7722 u64 64),Z2610,Z2610⟩,Z3566⟩,⟨⟨(R u15 Z708 15),(R Z5782 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6937,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,(R u53 Z2754 53),Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4628 u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z6186,Z1023,Z1023⟩,⟨(R Z2025 u111 111),Z7243,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z5366 u112 112),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1205,Z6450,Z1205,Z1205⟩,⟨(R (R Z2291 u106 106) u112 112),Z7461,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3321⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z5617 u32 32) u96 96) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1420 u32 32),Z6768,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2668,(R Z7822 u64 64),Z2668,Z2668⟩,Z3637⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z5843 u112 112),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u102 Z1744 102),Z6983,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u53 Z2817 53),Z4175⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5082,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,Z6250,Z1090,Z1090⟩,⟨(R u102 Z2068 102),Z7314,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3072⟩,⟨⟨(R u4 Z341 4),Z5412,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z6532 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2413 47),(R Z7511 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3384⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1484,(R Z6847 u64 64),Z1484,Z1484⟩,Z2707,Z3732⟩,⟨⟨Z888,Z5958,Z888,Z888⟩,⟨Z1818,Z7071,Z1818,Z1818⟩,(R Z2881 u64 64),Z4303⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5177 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,Z6316,Z1126,Z1126⟩,⟨Z2193,Z7401,Z2193,Z2193⟩,Z3098⟩,⟨⟨(R u68 Z379 68),(R Z5476 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,Z6606,Z1316,Z1316⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7633,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3493⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z5651 u32 32) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u78 Z1543 78),Z6908,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2736 53),Z3801⟩,⟨⟨Z938,Z6030,Z938,Z938⟩,⟨(R u68 Z1859 68),(R Z7127 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2909,(R (R (R Z4440 u32 32) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4543,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),Z6130,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7200,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z213 65),(R (R Z5317 u91 91) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1167,Z6406,Z1167,Z1167⟩,⟨Z2245,Z7435,Z2245,Z2245⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z466 u14 14),(R (R Z5602 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1363,Z6716,Z1363,Z1363⟩,⟨Z2634,(R Z7747 u64 64),Z2634,Z2634⟩,Z3583⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R (R Z5794 u109 109) u126 126),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u65 Z1689 65),Z6944,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2760 53),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4651 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),Z6206,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2029 u111 111),Z7263,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u15 Z301 15),(R (R Z5390 u109 109) u112 112),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1211,Z6470,Z1211,Z1211⟩,⟨(R Z2320 u46 46),Z7468,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3352⟩,⟨⟨(R u4 Z554 4),(R (R Z5621 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6782,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2677,(R Z7842 u64 64),Z2677,Z2677⟩,Z3649⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5856,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1782,(R Z7008 u64 64),Z1782,Z1782⟩,(R u117 Z2833 117),(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5116 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1102,Z6266,Z1102,Z1102⟩,⟨(R u57 Z2089 57),Z7334,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3084⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z6544,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z7525,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3415⟩,⟨⟨(R u68 Z590 68),(R (R Z5638 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1496,(R Z6862 u64 64),Z1496,Z1496⟩,Z2714,Z3756⟩,⟨⟨Z897,Z5974,Z897,Z897⟩,⟨(R u4 Z1828 4),Z7080,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2894,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,Z6330,Z1134,Z1134⟩,⟨(R u47 Z2207 47),Z7411,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3102⟩,⟨⟨(R u1 Z395 1),(R Z5498 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1325,(R Z6628 u64 64),Z1325,Z1325⟩,⟨Z2560,(R Z7659 u64 64),Z2560,Z2560⟩,Z3500⟩,⟨⟨(R u78 Z689 78),Z5719,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u15 Z1565 15),Z6915,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2741 117),Z3827⟩,⟨⟨Z947,Z6054,Z947,Z947⟩,⟨(R u68 Z1864 68),Z7173,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2927 57),(R (R Z4448 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4459 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z969 u91 91),Z6082,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z7182,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z172 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,Z6354,Z1151,Z1151⟩,⟨Z2225,Z7421,Z2225,Z2225⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1334,(R Z6652 u64 64),Z1334,Z1334⟩,⟨Z2599,Z7691,Z2599,Z2599⟩,Z3538⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z5743,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u15 Z1570 15),Z6924,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u117 Z2747 117),Z3835⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4586 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z6162,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,Z7221,Z1984,Z1984⟩,(R u57 Z2948 57)⟩,⟨⟨Z228,(R (R (R Z5344 u32 32) u96 96) u109 109),Z228,Z228⟩,⟨Z1178,Z6418,Z1178,Z1178⟩,⟨Z2266,(R Z7443 u64 64),Z2266,Z2266⟩,(R Z3260 u111 111)⟩,⟨⟨(R u15 Z499 15),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1397,Z6740,Z1397,Z1397⟩,⟨Z2659,(R Z7781 u64 64),Z2659,Z2659⟩,Z3593⟩,⟨⟨(R u15 Z717 15),Z5804,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1706,Z6964,Z1706,Z1706⟩,(R u117 (R u102 Z2785 102) 117),(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4674,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R Z6230 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2053 u38 38),Z7295,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z329 u79 79),Z5403,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1224,Z6494,Z1224,Z1224⟩,⟨(R u47 Z2406 47),(R Z7482 u64 64),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3372⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,Z6791,Z1469,Z1469⟩,Z2692,Z3696⟩,⟨⟨(R u65 Z845 65),Z5865,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R Z7036 u64 64),Z1802,Z1802⟩,(R u117 Z2844 117),(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5121 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1116,(R Z6292 u64 64),Z1116,Z1116⟩,⟨Z2145,(R Z7352 u64 64),Z2145,Z2145⟩,Z3091⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1282 u91 91),(R Z6566 u64 64),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2461 47),Z7582,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3430⟩,⟨⟨(R u78 Z633 78),(R (R Z5644 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1505,(R Z6900 u64 64),Z1505,Z1505⟩,(R u53 Z2721 53),Z3786⟩,⟨⟨Z911,Z5998,Z911,Z911⟩,⟨(R u4 Z1837 4),Z7098,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2902,(R Z4368 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4465 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z6102,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7190,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z176 1),(R (R Z5246 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,Z6374,Z1158,Z1158⟩,⟨(R Z2237 u111 111),Z7425,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5520 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R Z6672 u64 64),Z1338,Z1338⟩,⟨Z2606,(R Z7717 u64 64),Z2606,Z2606⟩,Z3547⟩,⟨⟨(R u78 Z699 78),(R (R Z5773 u106 106) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1594,Z6934,Z1594,Z1594⟩,(R u117 Z2751 117),Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4612,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z6174,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2010,Z7232,Z2010,Z2010⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R Z5348 u32 32) u96 96),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1182,Z6442,Z1182,Z1182⟩,⟨Z2278,(R Z7452 u64 64),Z2278,Z2278⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z5614 u32 32) u96 96) u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),Z6764,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2665,(R Z7802 u64 64),Z2665,Z2665⟩,Z3620⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5838 u112 112),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R Z1735 u38 38),Z6975,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u53 Z2808 53),(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4708,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z6238,Z1076,Z1076⟩,⟨(R u102 Z2060 102),Z7301,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z335 4),Z5408,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1233 u96 96),Z6514,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z7501,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3378⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,Z6823,Z1474,Z1474⟩,Z2699,Z3726⟩,⟨⟨Z882,Z5923,Z882,Z882⟩,⟨Z1814,Z7056,Z1814,Z1814⟩,Z2859,Z4291⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,Z6306,Z1123,Z1123⟩,⟨(R Z2159 u46 46),(R Z7387 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3095⟩,⟨⟨(R u68 Z373 68),(R (R Z5467 u91 91) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,Z6594,Z1302,Z1302⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7597,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3488⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5648 u32 32) u96 96) u126 126),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1531,Z6905,Z1531,Z1531⟩,(R u53 Z2731 53),Z3797⟩,⟨⟨Z916,Z6022,Z916,Z916⟩,⟨(R u68 Z1853 68),Z7122,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2906,(R (R Z4434 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4516 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z6118,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z7194,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z207 65),Z5264,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1164,(R Z6398 u64 64),Z1164,Z1164⟩,⟨(R Z2241 u111 111),Z7432,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z461 u14 14),(R (R Z5599 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1347,(R Z6688 u64 64),Z1347,Z1347⟩,⟨Z2611,(R Z7726 u64 64),Z2611,Z2611⟩,Z3575⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5787 u106 106),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6938,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 Z2755 53),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4632 u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),Z6190,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2026,(R Z7247 u64 64),Z2026,Z2026⟩,(R u121 Z2976 121)⟩,⟨⟨(R u78 Z268 78),Z5368,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1207 u32 32),Z6454,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2292 u106 106),Z7462,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3331⟩,⟨⟨Z546,(R (R (R Z5618 u32 32) u96 96) u112 112),Z546,Z546⟩,⟨Z1436,Z6779,Z1436,Z1436⟩,⟨Z2669,(R Z7826 u64 64),Z2669,Z2669⟩,Z3641⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z5845 u112 112) u126 126),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u102 Z1750 102),(R Z6991 u64 64),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u53 Z2819 53),Z4186⟩⟩,⟨⟨⟨(R u4 Z143 4),Z5083,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1093,Z6254,Z1093,Z1093⟩,⟨(R u102 Z2072 102),Z7330,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z6534,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z7512,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3385⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,(R Z6855 u64 64),Z1485,Z1485⟩,Z2709,Z3733⟩,⟨⟨Z889,Z5962,Z889,Z889⟩,⟨(R u4 Z1822 4),Z7072,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2883 u64 64),Z4309⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5183,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,Z6318,Z1127,Z1127⟩,⟨(R u47 Z2194 47),Z7403,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3099⟩,⟨⟨Z387,(R Z5478 u91 91),Z387,Z387⟩,⟨Z1317,Z6610,Z1317,Z1317⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7641,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6909,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,(R u117 Z2737 117),Z3806⟩,⟨⟨Z940,Z6034,Z940,Z940⟩,⟨(R u68 Z1860 68),Z7131,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2910,(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4560 u106 106) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),Z6138,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z7201 u64 64),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z214 65),(R Z5324 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,Z6410,Z1169,Z1169⟩,⟨Z2248,Z7436,Z2248,Z2248⟩,Z3244⟩,⟨⟨(R u78 Z472 78),(R (R Z5603 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1364,Z6719,Z1364,Z1364⟩,⟨Z2635,(R Z7753 u64 64),Z2635,Z2635⟩,Z3585⟩,⟨⟨(R u15 Z713 15),(R Z5795 u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1694 65),(R Z6945 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2762 53),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4652 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z6210,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,(R Z7264 u64 64),Z2030,Z2030⟩,(R u57 Z3003 57)⟩,⟨⟨Z304,(R Z5397 u112 112),Z304,Z304⟩,⟨Z1212,Z6474,Z1212,Z1212⟩,⟨(R u47 Z2402 47),Z7472,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3353⟩,⟨⟨(R u4 Z555 4),(R (R Z5622 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1444 u91 91),Z6785,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2678,Z3651⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5859,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1787,(R Z7015 u64 64),Z1787,Z1787⟩,(R u117 Z2834 117),Z4220⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1104,Z6270,Z1104,Z1104⟩,⟨(R u121 Z2123 121),Z7335,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3086⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),Z6546,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2418 47),(R Z7530 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3417⟩,⟨⟨(R u68 Z592 68),(R (R Z5639 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1497,(R Z6873 u64 64),Z1497,Z1497⟩,Z2715,Z3775⟩,⟨⟨Z899,Z5978,Z899,Z899⟩,⟨(R u4 Z1831 4),(R Z7081 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2895,(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5222 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z6342,Z1135,Z1135⟩,⟨Z2217,Z7412,Z2217,Z2217⟩,Z3103⟩,⟨⟨(R u1 Z396 1),(R Z5500 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1326,Z6630,Z1326,Z1326⟩,⟨Z2576,Z7667,Z2576,Z2576⟩,Z3505⟩,⟨⟨(R u78 Z690 78),Z5724,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1566,(R Z6916 u64 64),Z1566,Z1566⟩,(R u117 Z2742 117),Z3828⟩,⟨⟨(R Z964 u91 91),Z6062,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,Z7176,Z1871,Z1871⟩,(R u57 Z2928 57),(R (R Z4450 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23320 ok23320)
