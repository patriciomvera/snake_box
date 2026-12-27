import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s15612 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 6124985643284297842702) (lf 155659) (lf 155659)) (lf 103916265447589) (lf 17114521807) (lf 3424599)) (node (node (lf 14026940557) (lf 8560226080294565445652) (lf 14026940557) (lf 14026940557)) (lf 138551150149804) (lf 811083) (lf 112162668904506)) (node (node (lf 1279055281267048460) (lf 990895282852429856) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 6107553867) (lf 974947) (lf 117659824472116)) (node (lf 1417261) (lf 8855446076609906933904) (lf 3260681) (lf 138555109113976))) (node (node (node (lf 1646737) (lf 990896381156114446) (lf 1646737) (lf 1646737)) (lf 104465886920854) (lf 15101206689) (lf 3424613)) (node (node (lf 12080816274) (lf 8560009910810986151962) (lf 12080816274) (lf 12080816274)) (lf 5033746499) (lf 7315693613) (lf 117661435084876)) (node (node (lf 99517413531813) (lf 8560145024297365651492) (lf 99517413531813) (lf 99517413531813)) (lf 112713566560397) (lf 8523800679) (lf 119858981978166)) (node (lf 8707655931444491223180) (lf 119311441649815) (lf 3195173) (lf 6493893502061884063756))) (node (node (node (lf 1155085) (lf 6125039689778361270292) (lf 1155085) (lf 1155085)) (lf 94905178124558541550665770) (lf 108203214782563847118798918) (lf 3424627)) (node (node (lf 3825475609) (lf 8560136011600552755226) (lf 3825475609) (lf 3825475609)) (lf 12027664488512367419458) (lf 7449927759) (lf 138554572243056)) (node (node (lf 2751782949) (lf 7969840217733447778360) (lf 2751782949) (lf 2751782949)) (lf 114912858300615) (lf 16711884985) (lf 131955086458956)) (node (lf 131404458762415) (lf 1008925627905540248) (lf 3506485) (lf 6493947545257412608012))) (node (node (node (lf 1140973581) (lf 6936804515414115024916) (lf 1140973581) (lf 1140973581)) (lf 4094124085) (lf 132506789404873) (lf 3408255)) (node (node (lf 102264984453258) (lf 990883188224344096) (lf 102264984453258) (lf 102264984453258)) (lf 5973352521) (lf 7584161873) (lf 100067235512366)) (node (node (lf 15637749925) (lf 7674737355146901635140) (lf 15637749925) (lf 15637749925)) (lf 62128917192783) (lf 8523849841) (lf 125359358771296)) (node (lf 132503030833297) (lf 139103322218701) (lf 3342663) (lf 990882087370522636)))) (node (node (node (node (lf 548883) (lf 7010456380421731205134) (lf 548883) (lf 548883)) (lf 1499191) (lf 139653010866382) (lf 3277145)) (node (node (lf 1204243) (lf 6789122477532624715798) (lf 1204243) (lf 1204243)) (lf 69823216705583) (lf 1958125) (lf 1671244)) (node (node (lf 15033704600) (lf 990900780410650656) (lf 15033704600) (lf 15033704600)) (lf 13893198019) (lf 13651140118577370775602) (lf 126455917625396)) (node (lf 103915728511147) (lf 6107619411) (lf 3162383) (lf 8412697195586731589710))) (node (node (node (lf 109962438312080) (lf 7969669061156398088212) (lf 109962438312080) (lf 109962438312080)) (lf 94300641405253634983526424) (lf 827491) (lf 3408231)) (node (node (lf 10256777044238889312274) (lf 990883187821690906) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 13624729795) (lf 16175177957) (lf 139651667968076)) (node (node (lf 1026919682631049378) (lf 7969849215037097885734) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 130305886822541) (lf 7986667575) (lf 139650191573046)) (node (lf 1433647) (lf 6510288983) (lf 3227943) (lf 5903624713299868942348))) (node (node (node (lf 112711552835723) (lf 7674566191972782178324) (lf 112711552835723) (lf 112711552835723)) (lf 94905178124557991190806554) (lf 130857454854342) (lf 3424633)) (node (node (lf 10805780631) (lf 7969930273233320935450) (lf 10805780631) (lf 10805780631)) (lf 963883583378350274) (lf 7449731119) (lf 98967589650476)) (node (node (lf 3288670245) (lf 990896383974686776) (lf 3288670245) (lf 3288670245)) (lf 131405666967751) (lf 1040507) (lf 123159127523406)) (node (lf 131404458745999) (lf 1117015867454455960) (lf 3277113) (lf 7969687071156861091852))) (node (node (node (lf 2214731789) (lf 7010609506107596963860) (lf 2214731789) (lf 2214731789)) (lf 8389107771) (lf 136905372803241) (lf 1409068)) (node (node (lf 2214813717) (lf 7674638256163890004000) (lf 2214813717) (lf 2214813717)) (lf 14027399367) (lf 132507192074449) (lf 117659421818926)) (node (node (lf 1400875) (lf 1044956072983199812) (lf 1400875) (lf 1400875)) (lf 132505178595533) (lf 8523751521) (lf 138553498501216)) (node (lf 1080961229026295952) (lf 1135030266232520908) (lf 3490125) (lf 990888684440387596)))) (node (node (node (node (lf 1335443) (lf 7010483402019495477262) (lf 1335443) (lf 1335443)) (lf 34638307581975) (lf 53332287299617) (lf 3440987)) (node (node (lf 10403094675) (lf 1044956069896192022) (lf 10403094675) (lf 10403094675)) (lf 140200551866543) (lf 1958059) (lf 1835104)) (node (node (lf 2617548835) (lf 1044956070567280672) (lf 2617548835) (lf 2617548835)) (lf 8043708269824413548682) (lf 2072805) (lf 139650057355316)) (node (lf 97318390243469) (lf 186922480205844) (lf 3227927) (lf 9371972930014716657754))) (node (node (node (lf 10403029131) (lf 6493947549655459119124) (lf 10403029131) (lf 10403029131)) (lf 136901614280873) (lf 13134568226422340206660) (lf 3359083)) (node (node (lf 1253401) (lf 990888685379911706) (lf 1253401) (lf 1253401)) (lf 112163609419970) (lf 15906676941) (lf 138552827412566)) (node (node (lf 10846928735012546469922) (lf 990896383437815856) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 8707800064226900869260) (lf 66528440164409) (lf 131953878499386)) (node (lf 34637770711055) (lf 8120901705) (lf 3457325) (lf 6936642381429482881036))) (node (node (node (lf 112161729912970) (lf 7674584206371291693076) (lf 112161729912970) (lf 112161729912970)) (lf 105015911211163) (lf 62129454243941) (lf 3375485)) (node (node (lf 12416393365) (lf 1044956070164627482) (lf 12416393365) (lf 12416393365)) (lf 1035945575865442498) (lf 16175194287) (lf 123156845821996)) (node (node (lf 7046832169) (lf 990906279579484216) (lf 7046832169) (lf 7046832169)) (lf 13893198023) (lf 16980353213) (lf 131955757547606)) (node (lf 8781505959783715618958) (lf 12765696388194831515674) (lf 3440955) (lf 6493974566855176880140))) (node (node (node (lf 5436088337) (lf 8560136008302017871892) (lf 5436088337) (lf 5436088337)) (lf 8389107757) (lf 9150666052579047833768) (lf 112161863598126)) (node (node (lf 4093861909) (lf 6936804522011184791584) (lf 4093861909) (lf 4093861909)) (lf 14564270277) (lf 132507057856689) (lf 131953073193006)) (node (node (lf 11745468587) (lf 1044956073788506192) (lf 11745468587) (lf 11745468587)) (lf 132505178579145) (lf 8121098337) (lf 138553766936676)) (node (lf 3959873587) (lf 15101288655) (lf 3244369) (lf 990895281510252556)))) (node (node (node (node (lf 598033) (lf 7969741115451901263886) (lf 598033) (lf 598033)) (lf 104465954168998) (lf 15101305041) (lf 3318163)) (node (node (lf 434197) (lf 6936696432321592819738) (lf 434197) (lf 434197)) (lf 139650796044470) (lf 8389533805) (lf 2031736)) (node (node (lf 1351717) (lf 7674692301558441803812) (lf 1351717) (lf 1351717)) (lf 12249124496039062568972) (lf 8523817079) (lf 8855419039062914973748)) (node (lf 103915460010125) (lf 12618104419557713788998) (lf 3522845) (lf 9372081021903331885156))) (node (node (node (lf 11476787339) (lf 7969687075554907602964) (lf 11476787339) (lf 11476787339)) (lf 1116994424628740248) (lf 15638241445) (lf 3539307)) (node (node (lf 5972893719) (lf 7010609509406131847194) (lf 5972893719) (lf 5972893719)) (lf 125358017413317) (lf 15906480301) (lf 138553095848026)) (node (node (lf 819750800968704162) (lf 8560262124484747264048) (lf 819750800968704162) (lf 819750800968704162)) (lf 1695823) (lf 66527500640313) (lf 119860458373196)) (node (lf 97318524510351) (lf 136903762043033) (lf 3309873) (lf 8559955859918876213260))) (node (node (node (lf 95667176464522) (lf 7674638249566820237332) (lf 95667176464522) (lf 95667176464522)) (lf 103366643761306) (lf 108807751488355205487591464) (lf 3473789)) (node (node (lf 14564139161) (lf 990882088712699936) (lf 14564139161) (lf 14564139161)) (lf 5973286983) (lf 17114718415) (lf 138550008840236)) (node (node (lf 12416524455) (lf 990899682778054716) (lf 12416524455) (lf 12416524455)) (lf 8781587041621250719886) (lf 14093884496544902529086) (lf 126458467762266)) (node (lf 11216124826914795094032) (lf 120960977551514) (lf 3350935) (lf 7969714092754625363980))) (node (node (node (lf 11879456911) (lf 990899680093700116) (lf 11879456911) (lf 11879456911)) (lf 1135011022429913260) (lf 909411) (lf 138550545711156)) (node (node (lf 4093911053) (lf 7010609512704666730528) (lf 4093911053) (lf 4093911053)) (lf 15638143177) (lf 1085498367919587504) (lf 100067638165556)) (node (lf 11745452171) (lf 8855446076609906966728) (lf 3383707) (lf 138553901154406)) (node (lf 31339638464533) (lf 17114603727) (lf 3424597) (lf 7969930265536739541004))))) (node (node (node (node (node (lf 286731) (lf 7010429358823966933006) (lf 286731) (lf 286731)) (lf 103916265447573) (lf 123159933796558) (lf 3473751)) (node (node (lf 11879587985) (lf 990910675210141716) (lf 11879587985) (lf 11879587985)) (lf 1564735) (lf 811051) (lf 123157785346106)) (node (node (lf 1318945) (lf 8560136014899087638560) (lf 1318945) (lf 1318945)) (lf 13893214411) (lf 811091) (lf 119858847760436)) (node (lf 26941055082509) (lf 8855446076609772716176) (lf 3293449) (lf 139654620758136))) (node (node (node (lf 1384601) (lf 990899679691046926) (lf 1384601) (lf 1384601)) (lf 1515577) (lf 123709890961569) (lf 3457381)) (node (node (lf 12080840853) (lf 7969732114849716273178) (lf 12080840853) (lf 12080840853)) (lf 5570617411) (lf 8389501005) (lf 123158993305676)) (node (node (lf 810742502202319010) (lf 990899681167441956) (lf 810742502202319010) (lf 810742502202319010)) (lf 121509793849485) (lf 8523800663) (lf 123157516910646)) (node (lf 8707709976289488486540) (lf 14430036119) (lf 3227941) (lf 7674485122781442850828))) (node (node (node (lf 5167751181) (lf 6493974571253223391252) (lf 5167751181) (lf 5167751181)) (lf 94905178124558541550665754) (lf 108203214782563847118798886) (lf 3473779)) (node (node (lf 5972959257) (lf 990896381961420826) (lf 5972959257) (lf 5972959257)) (lf 12027736550504854519879) (lf 7449927727) (lf 139654083887216)) (node (node (lf 3288670247) (lf 990895284463042616) (lf 3288670247) (lf 3288670247)) (lf 14027448523) (lf 136904835801273) (lf 138552156323916)) (node (lf 131403519221903) (lf 1117015867454570648) (lf 3473719) (lf 6789095450437302304780))) (node (node (node (lf 2214731791) (lf 7674674278363839266836) (lf 2214731791) (lf 2214731791)) (lf 68723570860085) (lf 132506789404841) (lf 3441023)) (node (node (lf 119857170497674) (lf 6789194540624220913696) (lf 119857170497674) (lf 119857170497674)) (lf 7047094345) (lf 7584161841) (lf 102266258800686)) (node (node (lf 12416589993) (lf 990900782826569796) (lf 12416589993) (lf 12416589993)) (lf 62128917192781) (lf 8523849825) (lf 126458870415456)) (node (lf 797232803100295312) (lf 1135030266232520908) (lf 3375437) (lf 990883186882166796)))) (node (node (node (node (lf 1204363) (lf 990876589946519566) (lf 1204363) (lf 1204363)) (lf 31339772796951) (lf 139652608213198) (lf 3342681)) (node (node (lf 1543675923) (lf 7969714098252183502870) (lf 1543675923) (lf 1543675923)) (lf 69823216672815) (lf 1941707) (lf 1687630)) (node (node (lf 15033704592) (lf 990906277968871456) (lf 15033704592) (lf 15033704592)) (lf 14698537163) (lf 2072825) (lf 131953475846196)) (node (lf 97318390292621) (lf 5973254165) (lf 3244303) (lf 8486484171881704013902))) (node (node (node (lf 1006739467) (lf 990874391325884436) (lf 1006739467) (lf 1006739467)) (lf 11511308765289750265880) (lf 843875) (lf 3424615)) (node (node (lf 100065759912082) (lf 6936768489915630878746) (lf 100065759912082) (lf 100065759912082)) (lf 1613893) (lf 16980517101) (lf 136353267253326)) (node (node (lf 1026919682631073957) (lf 990896382766727206) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 130306960629901) (lf 2039929) (lf 117660227125306)) (node (lf 34637904994343) (lf 8120901719) (lf 3260711) (lf 6124985642184786214924))) (node (node (node (lf 112711552868493) (lf 7969714097152671875092) (lf 112711552868493) (lf 112711552868493)) (lf 105016045559979) (lf 130857454854310) (lf 3449251)) (node (node (lf 12416393367) (lf 990906277566218266) (lf 12416393367) (lf 12416393367)) (lf 1035941177416278210) (lf 16175194343) (lf 8043591158634331406380)) (node (node (lf 3825541157) (lf 8560145035292481929272) (lf 3825541157) (lf 3825541157)) (lf 114912858267791) (lf 1007707) (lf 131955220676686)) (node (lf 7010555477762724118670) (lf 1794139) (lf 3309881) (lf 990876589812301836))) (node (node (node (lf 3288473613) (lf 7674692292762348781588) (lf 3288473613) (lf 3288473613)) (lf 4094074925) (lf 9150666052579048063176) (lf 112161729380396)) (node (node (lf 2214813709) (lf 7969786161343779700768) (lf 2214813709) (lf 2214813709)) (lf 14564270279) (lf 132507192074417) (lf 119858445107246)) (node (node (lf 3154485291) (lf 990910678565584966) (lf 3154485291) (lf 3154485291)) (lf 132505178595529) (lf 8389599345) (lf 139653010145376)) (node (lf 1080961228892078224) (lf 138553297944780) (lf 3440975) (lf 6936804511016068513804)))) (node (node (node (node (lf 1597587) (lf 7674566188674247294990) (lf 1597587) (lf 1597587)) (lf 93696104730989123407855654) (lf 6510288929) (lf 3473755)) (node (node (lf 10403111059) (lf 6125039693076896153626) (lf 10403111059) (lf 10403111059)) (lf 140200551833775) (lf 1663147) (lf 1867876)) (node (node (lf 11208532131) (lf 990888686051000356) (lf 11208532131) (lf 11208532131)) (lf 1679437) (lf 2072757) (lf 8043699249423435006004)) (node (lf 103915728511117) (lf 186922882859028) (lf 3277079) (lf 9371981937213971415130))) (node (node (node (lf 11476770955) (lf 6789095454835348815892) (lf 11476770955) (lf 11476770955)) (lf 136901614280857) (lf 13134568226422340206628) (lf 3441003)) (node (node (lf 1677910037) (lf 8560081968405024210970) (lf 1677910037) (lf 1677910037)) (lf 1026932878649893058) (lf 15906676909) (lf 139652339056726)) (node (node (lf 10847144912193109426215) (lf 990899681972748336) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 8707854109071898132620) (lf 8121032793) (lf 136351925076026)) (node (lf 91277957943850287122169894) (lf 103972048137830297584074776) (lf 3457327) (lf 7674512144379207122956))) (node (node (node (lf 112161729937549) (lf 990882087907393556) (lf 112161729937549) (lf 112161729937549)) (lf 104466222637226) (lf 66527500755045) (lf 3391869)) (node (node (lf 14563877013) (lf 6493992592248802672672) (lf 14563877013) (lf 14563877013)) (lf 1646665) (lf 17114718439) (lf 125355869110316)) (node (node (lf 7046897705) (lf 990910677626060856) (lf 7046897705) (lf 7046897705)) (lf 13893197967) (lf 139104060407996) (lf 136353804124246)) (node (lf 1450033) (lf 14832853195) (lf 3473723) (lf 6789122472035066576908))) (node (node (node (lf 5436219409) (lf 7969849205141493235732) (lf 5436219409) (lf 5436219409)) (lf 103916399665325) (lf 9150666052578913616040) (lf 126455514972206)) (node (node (lf 4093861901) (lf 7674674284960909033504) (lf 4093861901) (lf 4093861901)) (lf 15638012101) (lf 132507057660081) (lf 136351119769646)) (node (node (lf 12550774955) (lf 1044956074325377112) (lf 12550774955) (lf 12550774955)) (lf 132506252353741) (lf 3416479) (lf 139653278580836)) (node (lf 1482805) (lf 17114603739) (lf 3260753) (lf 990896381021896716)))) (node (node (node (node (lf 1188989886728962064) (lf 990883187016384526) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 104465954168982) (lf 15101304993) (lf 3514795)) (node (node (lf 98966248267922) (lf 7674566195271317061658) (lf 98966248267922) (lf 98966248267922)) (lf 139650796044462) (lf 7584194637) (lf 2064508)) (node (node (lf 55528894341157) (lf 7969840206738331500580) (lf 55528894341157) (lf 55528894341157)) (lf 12249124497688531337228) (lf 8121147495) (lf 102266795671606)) (node (lf 130304812884109) (lf 12618104419557713788950) (lf 3178785) (lf 120960775381080))) (node (node (node (lf 13624270987) (lf 990876590349172756) (lf 13624270987) (lf 13624270987)) (lf 1116994424628641944) (lf 128108474179749) (lf 3285391)) (node (node (lf 2214797333) (lf 7674692296060883664922) (lf 2214797333) (lf 2214797333)) (lf 1630279) (lf 1957999) (lf 131956697071716)) (node (node (lf 1035923583082487970) (lf 1044956071641022512) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 44535523106831) (lf 13872496543862660726840) (lf 123158993305676)) (node (lf 105015240155303) (lf 136904298930377) (lf 3375413) (lf 990874390789013516))) (node (node (node (lf 113259362508938) (lf 7969786154746709934100) (lf 113259362508938) (lf 113259362508938)) (lf 104466155389082) (lf 108807751488355205353373736) (lf 3506557)) (node (node (lf 1269787) (lf 6494001599448057430048) (lf 1269787) (lf 1269787)) (lf 7047028807) (lf 17114718383) (lf 9150548925446248644652)) (node (node (lf 15637749927) (lf 7969930291925018607676) (lf 15637749927) (lf 15637749927)) (lf 1712209) (lf 17114718399) (lf 131956025983066)) (node (lf 11216124826914660876304) (lf 123709890977997) (lf 3547567) (lf 990879888347234316))) (node (node (node (lf 14026940559) (lf 990900779605344276) (lf 14026940559) (lf 14026940559)) (lf 138551150198964) (lf 1007727) (lf 139650057355316)) (node (node (lf 4093812749) (lf 7231970441589584003104) (lf 4093812749) (lf 4093812749)) (lf 1663051) (lf 1085498367919390896) (lf 102266661453876)) (node (lf 12550758563) (lf 8265082710607389065360) (lf 3178761) (lf 136355548954736)) (node (lf 33538661720085) (lf 14698602703) (lf 3473749) (lf 990906276626694156))))) (node (node (node (node (node (lf 548875) (lf 990873291411587086) (lf 548875) (lf 548875)) (lf 12416622741) (lf 139653010899158) (lf 3178841)) (node (node (lf 14027071633) (lf 1044956069761974292) (lf 14027071633) (lf 14027071633)) (lf 34638576148527) (lf 614443) (lf 131953878499386)) (node (node (lf 1297089471455625232) (lf 990896382364074016) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 13758980291) (lf 811059) (lf 123157382692916)) (node (lf 90673421238059478307651596) (lf 712787) (lf 3326217) (lf 139654889193596))) (node (node (node (lf 1646745) (lf 5903633724897170210836) (lf 1646745) (lf 1646745)) (lf 66524279136309) (lf 123709622460577) (lf 3506533)) (node (node (lf 1252030384833749010) (lf 990882088310046746) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 13356277955) (lf 8389500973) (lf 125358016593996)) (node (node (lf 1026915284316102818) (lf 1044956070835716132) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 121510062301325) (lf 7986798679) (lf 131953610063926)) (node (lf 8707709974640019669132) (lf 118761685827734) (lf 3309861) (lf 990869992742436876))) (node (node (node (lf 9887797121270329483274) (lf 6789122476433113088020) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 94905178124558541550600218) (lf 108203214782563297027211302) (lf 3506547)) (node (node (lf 5973155865) (lf 990899680496353306) (lf 5973155865) (lf 5973155865)) (lf 127008023060679) (lf 8523735119) (lf 139654889193596)) (node (node (lf 3825541159) (lf 8560136028093227171896) (lf 3825541159) (lf 3825541159)) (lf 114912858300559) (lf 136904768684216) (lf 139651667968076)) (node (lf 105015105904783) (lf 1117012018962432152) (lf 3178809) (lf 6936669403027247153164))) (node (node (node (lf 3288473615) (lf 7969822183543728963604) (lf 3288473615) (lf 3288473615)) (lf 4094124077) (lf 136905372803301) (lf 3506559)) (node (node (lf 119859250946194) (lf 6936768493214165762080) (lf 119859250946194) (lf 119859250946194)) (lf 7047159881) (lf 62129454063665) (lf 112161863598126)) (node (node (lf 15637815465) (lf 990906280384790596) (lf 15637815465) (lf 15637815465)) (lf 101553310987325458780586000) (lf 8523817073) (lf 131956428636256)) (node (lf 1080961229026328744) (lf 123160135155916) (lf 3440973) (lf 6936768482219049484300)))) (node (node (node (node (lf 1335435) (lf 6125039686479826386958) (lf 1335435) (lf 1335435)) (lf 34638441930775) (lf 1843297) (lf 3359067)) (node (node (lf 1812127763) (lf 990879889018322966) (lf 1812127763) (lf 1812127763)) (lf 105015911309487) (lf 1941675) (lf 1753174)) (node (node (lf 123156108083344) (lf 8560226086891635212320) (lf 123156108083344) (lf 123156108083344)) (lf 13893197963) (lf 2040037) (lf 136351522422836)) (node (lf 103915460059277) (lf 186922882973764) (lf 3260687) (lf 9371927887421373104206))) (node (node (node (lf 2885804043) (lf 5903651739295679725588) (lf 2885804043) (lf 2885804043)) (lf 136901614297257) (lf 1876069) (lf 3457383)) (node (node (lf 117657945956498) (lf 7674638252865355120666) (lf 117657945956498) (lf 117657945956498)) (lf 5167980613) (lf 16175177933) (lf 119861129461846)) (node (node (lf 1368103) (lf 8560262118987189125158) (lf 1368103) (lf 1368103)) (lf 8707854109071898132676) (lf 8121147481) (lf 123157785346106)) (node (lf 26941189316623) (lf 66526963769431) (lf 3309863) (lf 6493920523659648335884))) (node (node (node (lf 94567664820362) (lf 990879888884105236) (lf 94567664820362) (lf 94567664820362)) (lf 105016045559963) (lf 130857387475110) (lf 3187075)) (node (node (lf 14563877015) (lf 8560226083593100328986) (lf 14563877015) (lf 14563877015)) (lf 1035945575462789314) (lf 17114734831) (lf 102266124582956)) (node (node (lf 7046766629) (lf 990899682509619256) (lf 7046766629) (lf 7046766629)) (lf 16040730831) (lf 1007675) (lf 136353267253326)) (node (lf 8781505959783715651750) (lf 1558312547387064394) (lf 3359035) (lf 8559982881516640485388))) (node (node (node (lf 5435957261) (lf 7969840197942238478356) (lf 5435957261) (lf 5435957261)) (lf 68723570810925) (lf 9150666052579048063144) (lf 136350985551916)) (node (node (lf 4093911067) (lf 990888685782564896) (lf 4093911067) (lf 4093911067)) (lf 15638012103) (lf 132507191877809) (lf 123156980039726)) (node (node (lf 3959791659) (lf 1044956073117417542) (lf 3959791659) (lf 3959791659)) (lf 132506252353743) (lf 8389599329) (lf 126459138850916)) (node (lf 3691421747) (lf 138553499295948) (lf 3457359) (lf 990893082486964236)))) (node (node (node (node (lf 1597603) (lf 7969714093854136991758) (lf 1597603) (lf 1597603)) (lf 105015777091751) (lf 6510223393) (lf 3490139)) (node (node (lf 1220629) (lf 6493974574551758274586) (lf 1220629) (lf 1220629)) (lf 105015844192430) (lf 130857723052202) (lf 1884262)) (node (node (lf 11476967587) (lf 7674674287159932289060) (lf 11476967587) (lf 11476967587)) (lf 44535388872717) (lf 1876149) (lf 8412634130898297126964)) (node (lf 130304812916909) (lf 1761367) (lf 3293463) (lf 9372081016405773746266))) (node (node (node (lf 13624254603) (lf 6936669407425293664276) (lf 13624254603) (lf 13624254603)) (lf 833265998702641304) (lf 13134568224772871192612) (lf 3457387)) (node (node (lf 2214797335) (lf 6936804518712649908250) (lf 2214797335) (lf 2214797335)) (lf 125357748953282) (lf 16980484301) (lf 123159932829786)) (node (node (lf 127005875298467) (lf 990906279042613296) (lf 127005875298467) (lf 127005875298467)) (lf 8707854107422429315212) (lf 8121032761) (lf 138550948364346)) (node (lf 97318524510375) (lf 136904298930391) (lf 3178801) (lf 7969660049559096819724))) (node (node (node (lf 1215997189231337482) (lf 7010510426915794632724) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 104466222637210) (lf 66528037642343) (lf 3416479)) (node (node (lf 12416458905) (lf 6789140497428692369440) (lf 12416458905) (lf 12416458905)) (lf 4899528773) (lf 16040911055) (lf 131952938975276)) (node (node (lf 11342766245) (lf 1044956072177893432) (lf 11342766245) (lf 11342766245)) (lf 13893165199) (lf 2089087) (lf 138552827412566)) (node (lf 62125695688749) (lf 14832853147) (lf 3506491) (lf 6936696424625011425292))) (node (node (node (lf 9731956877) (lf 990896381558767636) (lf 9731956877) (lf 9731956877)) (lf 139100906021037) (lf 893027) (lf 1474612)) (node (node (lf 2214764557) (lf 7969822190140798730272) (lf 2214764557) (lf 2214764557)) (lf 14564335817) (lf 132506789224625) (lf 138550143057966)) (node (lf 11611234443) (lf 132506252353737) (lf 3449251) (lf 131956831289446)) (node (lf 33538930286629) (lf 15101255887) (lf 3342673) (lf 990899679556829196)))) (node (node (node (node (lf 1253521) (lf 7969786151448175050766) (lf 1253521) (lf 1253521)) (lf 101167352037526) (lf 15101272273) (lf 3375461)) (node (node (lf 10201768082) (lf 7969714100451206758426) (lf 10201768082) (lf 10201768082)) (lf 139650796011694) (lf 8389501029) (lf 2080894)) (node (node (lf 10773132750418941878306) (lf 990895283120865316) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 121510062301387) (lf 8121147479) (lf 113261912113206)) (node (lf 6936768500368374268044) (lf 12618104419007622332438) (lf 3244321) (lf 120960775577688))) (node (node (node (lf 11476885643) (lf 8559982885914686996500) (lf 11476885643) (lf 11476885643)) (lf 1116994424494424216) (lf 1062977070777794724) (lf 3482023)) (node (node (lf 3825410069) (lf 7969840201240773361690) (lf 3825410069) (lf 3825410069)) (lf 47834058006599) (lf 7584211023) (lf 136354743648356)) (node (node (lf 1035927981128999074) (lf 7010609525898806263864) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 12322920481182758551622) (lf 16712016089) (lf 125358016593996)) (node (lf 97318524477583) (lf 136904298930329) (lf 3424565) (lf 5903651734897633214476))) (node (node (node (lf 113261375783055) (lf 990888684977258516) (lf 113261375783055) (lf 113261375783055)) (lf 1548349) (lf 132506789404901) (lf 3359103)) (node (node (lf 6107389979) (lf 7010510433512864399392) (lf 6107389979) (lf 6107389979)) (lf 5973286981) (lf 16040714415) (lf 8855419034664868462636)) (node (node (lf 11879653541) (lf 990910677894496316) (lf 11879653541) (lf 11879653541)) (lf 53331750412365) (lf 17114710206) (lf 136354072559706)) (node (lf 132503030849709) (lf 139103322218715) (lf 3227975) (lf 8560009903114404757516))) (node (node (node (lf 10805715085) (lf 7969930269934786052116) (lf 10805715085) (lf 10805715085)) (lf 138551150198956) (lf 909387) (lf 1490998)) (node (node (lf 1279055281669750804) (lf 7674692299359418548256) (lf 1279055281669750804) (lf 1279055281669750804)) (lf 5302231115) (lf 1085498367650955440) (lf 112162266251316)) (node (lf 12550758539) (lf 8855378520966094717072) (lf 3211529) (lf 138554572243056)) (node (lf 11363464596172608782356) (lf 17114554583) (lf 3490133) (lf 990910674673270796))))) (node (node (node (node (node (lf 286739) (lf 6125012664882062114830) (lf 286739) (lf 286739)) (lf 103915996881045) (lf 139653010899150) (lf 3227993)) (node (node (lf 14027202705) (lf 990876590483390486) (lf 14027202705) (lf 14027202705)) (lf 69823216705591) (lf 109412288176133264657432618) (lf 136351925076026)) (node (node (lf 10805772432) (lf 990899680899006496) (lf 10805772432) (lf 10805772432)) (lf 14698520779) (lf 679987) (lf 125356405981236)) (node (lf 90673421238057828838834188) (lf 745555) (lf 3195149) (lf 9150548943038434689100))) (node (node (node (lf 1646761) (lf 6789077440436839301140) (lf 1646761) (lf 1646761)) (lf 11511025036863824265240) (lf 1013430876934635680) (lf 3359079)) (node (node (lf 1252047977019793426) (lf 7010510430214329516058) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 13624713411) (lf 7315497005) (lf 131955086458956)) (node (node (lf 1026919682362613922) (lf 990888686185218086) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 130306155323533) (lf 7986798647) (lf 136351656640566)) (node (lf 8707709976289488437388) (lf 1777753) (lf 3162407) (lf 5682263784414951669772))) (node (node (node (lf 95117487743115) (lf 6936696429023057936404) (lf 95117487743115) (lf 95117487743115)) (lf 94905178115550791936065562) (lf 128108608413863) (lf 3252619)) (node (node (lf 10268893333) (lf 990900780007997466) (lf 10268893333) (lf 10268893333)) (lf 127008023109831) (lf 8523735087) (lf 95669054717996)) (node (node (lf 7046766631) (lf 7969849224932702535736) (lf 7046766631) (lf 7046766631)) (lf 14027448519) (lf 1024123) (lf 119860592590926)) (node (lf 105015105872015) (lf 9150593986187843141784) (lf 3211577) (lf 7674539165976971395084))) (node (node (node (lf 5435957263) (lf 990893083023835156) (lf 5435957263) (lf 5435957263)) (lf 68723570860077) (lf 136905372803273) (lf 3539327)) (node (node (lf 119859250946186) (lf 7010555469509138186272) (lf 119859250946186) (lf 119859250946186)) (lf 13490512069) (lf 7583965233) (lf 113261375242286)) (node (node (lf 15637881001) (lf 990910678431367236) (lf 15637881001) (lf 15637881001)) (lf 101553901350691461164236816) (lf 8523817057) (lf 136354475212896)) (node (lf 1080961229026328720) (lf 138553499295962) (lf 3457357) (lf 7969786150348663422988)))) (node (node (node (node (lf 1597579) (lf 6493974567954688507918) (lf 1597579) (lf 1597579)) (lf 31339772698647) (lf 6510288977) (lf 3391835)) (node (node (lf 10134659219) (lf 990906277297782806) (lf 10134659219) (lf 10134659219)) (lf 140200551866551) (lf 1958091) (lf 1785946)) (node (node (lf 123156108083344) (lf 990910676015448096) (lf 123156108083344) (lf 123156108083344)) (lf 14698504387) (lf 2039989) (lf 138550545711156)) (node (lf 103915728511141) (lf 186922882973716) (lf 3162391) (lf 8486529214475047567450))) (node (node (node (lf 9597722763) (lf 6125012668180596998164) (lf 9597722763) (lf 9597722763)) (lf 136901614297241) (lf 57731139018789) (lf 3309929)) (node (node (lf 117659959230615) (lf 7969786158045244817434) (lf 117659959230615) (lf 117659959230615)) (lf 6778626117) (lf 16175177901) (lf 136353804124246)) (node (node (lf 56628540203047) (lf 7969849220534656024624) (lf 56628540203047) (lf 56628540203047)) (lf 8117504253868195217548) (lf 8121147449) (lf 126456320278586)) (node (lf 34637904994319) (lf 8120967257) (lf 3440941) (lf 6789068428839538032652))) (node (node (node (lf 112159850864778) (lf 8560009907512451268628) (lf 112159850864778) (lf 112159850864778)) (lf 103916399583387) (lf 1908841) (lf 3219847)) (node (node (lf 10805780629) (lf 990910675612794906) (lf 10805780629) (lf 10805780629)) (lf 1035945575865450695) (lf 16175194319) (lf 119858310889516)) (node (node (lf 3825606697) (lf 7969930289725995352120) (lf 3825606697) (lf 3825606697)) (lf 14027448463) (lf 1711436586065690684) (lf 119861129461846)) (node (lf 8781505959783715651726) (lf 1558312547387064346) (lf 3391803) (lf 6125039685380314759180))) (node (node (node (lf 3288604689) (lf 990895282047123476) (lf 3288604689) (lf 3288604689)) (lf 8389107765) (lf 9150634525732254580904) (lf 1425454)) (node (node (lf 1812111373) (lf 8560081971703559094304) (lf 1812111373) (lf 1812111373)) (lf 14027399365) (lf 132507057856721) (lf 125356003328046)) (node (node (lf 3959808043) (lf 990910679236673616) (lf 3959808043) (lf 3959808043)) (lf 132505178595473) (lf 8389533793) (lf 131956697071716)) (node (lf 3959857203) (lf 15101288663) (lf 3490127) (lf 7969840193544191967244)))) (node (node (node (node (lf 106663500726410) (lf 990879888481452046) (lf 106663500726410) (lf 106663500726410)) (lf 105015777091735) (lf 15101305049) (lf 3539291)) (node (node (lf 204821) (lf 6789122479731647971354) (lf 204821) (lf 204821)) (lf 1144019321196298414) (lf 7584194661) (lf 1966192)) (node (node (lf 11476983971) (lf 990893084097576996) (lf 11476983971) (lf 11476983971)) (lf 12249124497688531386436) (lf 138555109966004) (lf 8412697181293080428596)) (node (lf 130304007577741) (lf 48934106488855) (lf 3326231) (lf 9298194966416557129828))) (node (node (node (lf 10403045515) (lf 7674539170375017906196) (lf 10403045515) (lf 10403045515)) (lf 1116994424628740264) (lf 15638241477) (lf 3506539)) (node (node (lf 3825410071) (lf 990893083426488346) (lf 3825410071) (lf 3825410071)) (lf 125358017388738) (lf 16980484269) (lf 136354072559706)) (node (node (lf 127005875364007) (lf 990910677089189936) (lf 127005875364007) (lf 127005875364007)) (lf 8707854109071898083468) (lf 8120901689) (lf 139650460008506)) (node (lf 105015240155307) (lf 136903762043081) (lf 3244337) (lf 990873291277369356))) (node (node (node (lf 1216014781417381898) (lf 6936768486617095995412) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 855787295844155546) (lf 66528037642341) (lf 3441021)) (node (node (lf 14563942553) (lf 6936714450018637217824) (lf 14563942553) (lf 14563942553)) (lf 5436416071) (lf 16040911023) (lf 136350985551916)) (node (node (lf 11879653543) (lf 7231979464182001549372) (lf 11879653543) (lf 11879653543)) (lf 16040714383) (lf 8523800639) (lf 125358956118106)) (node (lf 11215841098488869093392) (lf 14698504347) (lf 3522875) (lf 7674566187574735667212))) (node (node (node (lf 10805715087) (lf 8560145015501272629268) (lf 10805715087) (lf 10805715087)) (lf 103916332548268) (lf 892971) (lf 112162266251316)) (node (node (lf 4093911061) (lf 990893083829141536) (lf 4093911061) (lf 4093911061)) (lf 15638077641) (lf 1085498367919587536) (lf 139649654702126)) (node (lf 12550791339) (lf 132506252353681) (lf 3514795) (lf 136354877866086)) (node (lf 33538930286613) (lf 17114603735) (lf 3375445) (lf 990900779068473356)))) (node (node (node (node (lf 1384593) (lf 990888684574605326) (lf 1384593) (lf 1384593)) (lf 855785096552431766) (lf 15101272225) (lf 3391845)) (node (node (lf 98966248267922) (lf 990879889286758426) (lf 98966248267922) (lf 98966248267922)) (lf 4765294659) (lf 7315693645) (lf 113263388508236)) (node (node (lf 10773348927599370633253) (lf 990896382632509476) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 114912724082829) (lf 8121147447) (lf 117659958689846)) (node (lf 8707709976289488486564) (lf 14564384919) (lf 3277089) (lf 5903597691702104670220))) (node (node (node (lf 13624369291) (lf 6051252713483388846100) (lf 13624369291) (lf 13624369291)) (lf 1531963) (lf 1892455) (lf 3359091)) (node (node (lf 5972893717) (lf 990895282449776666) (lf 5972893717) (lf 5972893717)) (lf 56630687948871) (lf 8523735143) (lf 139653278580836)) (node (node (lf 1035927981531652258) (lf 7674692312553558081592) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12322920480632667160590) (lf 16712016057) (lf 126457528238156)) (node (lf 105015240155279) (lf 1117015867454570696) (lf 3473717) (lf 6125012663782550487052))) (node (node (node (lf 113261375774858) (lf 8560081965106489327636) (lf 113261375774858) (lf 113261375774858)) (lf 33539064504365) (lf 136905372803303) (lf 3383707)) (node (node (lf 120409073868939) (lf 7969741125347505913888) (lf 120409073868939) (lf 120409073868939)) (lf 7047028805) (lf 1974385) (lf 98967723868206)) (node (node (lf 12416524453) (lf 1044956072446328892) (lf 12416524453) (lf 12416524453)) (lf 62127843434573) (lf 8523849849) (lf 139652607492186)) (node (lf 132503030833321) (lf 139103053766861) (lf 3260743) (lf 6936714439023520940044))) (node (node (node (lf 11879456909) (lf 990906277163565076) (lf 11879456909) (lf 11879456909)) (lf 1135011022429913260) (lf 909355) (lf 1523770)) (node (node (lf 1279055281669750796) (lf 7969840204539308245024) (lf 1279055281669750796) (lf 1279055281669750796)) (lf 6107537483) (lf 1085497268139327664) (lf 113261777895476)) (node (lf 6862972516324592599178) (lf 8855446076609906966672) (lf 3227913) (lf 139654083887216)) (node (lf 11363464594523139899412) (lf 17114554575) (lf 3359063) (lf 1044956069225103372))))))
set_option maxRecDepth 524288 in
private def p15612 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa72508c17304a517c6019804c8bb7176c2f845fb855e127c30985f78be610c21ccc2bb0731177e157849f070a0e342fd85f70be6177c2188399089e0aec22444d789ae1122507c09904de0e442a785fd0cb5283615282c89417127c1d48385055e0e3418b85e70bf528260ad8138940f183c1e64a0584de153a501c5770a11191e15786469403004c16540d981b20f224ffc163046925d61c483ab12ea27e61cc86010c2116e62dc857c806f00dc02f4643893e190a323c6470c7526964d2854e933f12942a7498181521f162c785588cbf00dc02d44238846151232ac07b00b919361c482ff0799192e0ae812a8c930c041e64647871a19162fc861083b715f42dc81da8c870abc218463f893a153a31ec07900b905ae0b583c2859b0a94166463b85fe25d223ac54708e9180e21586028a0f0bfc2834639863a27e2319c0f70f8908e62a68238888310ac220462f8196267a313c15f130109162a68244886310a421844438856110a30fc6550c3d186e32f86328bff197c31345df8cbe17fa2d5c63b0b55163631d858c8bbb18ec2ef45a98c8e16a22c8c6470b21176e32385dc8b33176c2cc45fd8c3617f22f4c61b0bd10f0e31e83c28c17192c32445bd8c9616f22fcc64b0bf117662ec860a8beb17642fa45e18bb2178230cc6190c5d16e630c85b88b5b18642d645a58c3216922d3c64d0b4d142632285088c6f190c28446338c7e1422243c639090d161631b84868b0718cc243401b8b0a006a2bec583003515ee2be801a8ab315ec00d42418a9a0902124c54d0491090e2a68242848f1534123454f8a8e153a2a4c5490ab10f362a583cc879f152c1e743d18a960f42219c429086510d62148434830f129c0c349e7895e279a4f1c4ad13c526f60b889bc933b01fc4ce498582b626124fec3df12f127ce2a389f28077016401c803b092927ee1ea80e492b7256c47e840f11fd256e20a841312b527e61a1841906f50d1603d834513e927de15482ca93eb00ec02d49f38a9615243ca49e783c20dba117c22f13cd10be483842f11b127c64e4842693df1fcc43a80f51209043e06b810e93930eec4e449ed81d203d43e549eb87720e924f4c13b0441279e116802893cb0abc3fac879118a03bc3fa49e3899e0da427d436f899e0dbc27d49e18856130c293812f088516c631e85b091270c044ba4841912a210c07787d0847305bc11c47cf91261f3c0778840939f117c4e749df831212524eec4cf06da13ea4edc45f13b3132c27c49d7851e274a2f6c63d0bd922663e287d501de22623e2c0e901ea1f12311c54d02de0a1412045bf8c4618f42df49d5892213ea4e8c9d109f516ce2d985d28b5f16bc28449d3899a15724e8c4910341273e265844a8be718f43114441897e11022cfc1050be618ec2cf457f8c8e15fc00d49cd8cde0a2433f46218c42192c32b49cb837604ea303c0c30c0d1816302858f8c9a163a4d5c16f135527261de80288c0f0ecc3038647138f167408249c5938a1b3413186c8938b099c13686fa9387022c053464f86ee00a2320c64b0c8214222c4c64d0b11180e29283990c0611022c3c64f0b0d270606b8083005126fe04280288b4717dc1c740e78c8e168a072c0e7001603924dec1dd09a2073a4ddc2210432024c06580ac9373052408e461589b618522ebc5d70bb6185a4dbc4d30ab9180632586008bdf186c2f745078a9a037428349a98bb6175a2e1c5c30c5b18f431646538a9a0a1c4d4463586fe1942318c02703d5111621584448c1b010c15783188b03160400d45cb8c32172a1cdc389073515ce25684f6878718d424341cd89a207321dfc5730ca50c360bb84948613197c30641e7877e00941e141e583ce007c0f24017861a0c2400b461585221572149c2930ab915e62bc8631090d15de2bb86148c1f195430749b58026038a4d9c62b0cc5179e31e85e693630f844bb49af8972264a4d6c4b3132518ae325862a888b0afc22246038c5a18f430149ab890e184c31e8634935307c412045e38c1a197c2f149a781b208f24d2c60d0cbe19422d9c63d0b6504f609c84d702791726115801b0b92160631d858093470a9416549a182aa044c093499f842e08d24cec193009905e62688053009a12b401a81790929266e28780a286930ba41a4837c933303440144985888e0bb44c241258226049428a8122932f0aa418182c8932b0d4415482c885a30b444ca82cf059a0d1c152832c932b0b9c174832c85a30d44168499382e612524c8c3030929263e0ac80288137024404d498d81c2038c128898b87ae12524c4c1710972261e1838494930b04f400a82cc93070354083490d89c6139c4864981840208d22f2c04d009e12e40cf45a18c9e16822e6c155022604f2283c2470a0e0f420c3c11b04d6061a23bc5490a460e1423ac4750a9e19442bc85cd0c7e0904241850888eb11d423b8509048216be320864b0ba115d604780a0830f0abc0218429086a18842ba85af0bca061c242831892ff00741e0497d8bd2121c2bb863686ff197c2e6437986f200841bf4187894e061a4bdc5910c8e162a4bcc30707b125de25a85528b9f198432a85ce830f010c0c3423983de090211bc239004608da4bac54b070e0f3232ec2a505ce143415a410b8cbe1972084c109003a042a168c2a905a111b600e802303d511ae235802708d9) (q (ReplayFast.packedGroup 6 0x22ae50982548beb004c050436591561f9200dc01b0bea0d92597c021004a041a596c8ed10ba03a44584b2b90ce22dc07787ec82b3056409d4b2981022bb2593c46d164b020c0834b2382ca07aa590c95310ce0e2c4a64b1f801e016a49bcac104b5141e49b885d071624ca243c2ff090e0f0c4d486130a0d281e5038660963b00c40284b15895e13ea585c1d309f926be18389ae960b2b0453f4a339466124458e4af182e212bc24a4a9185da0b222f0c4b9152217840d14ac1801a004407147df808609ac3ef464f86ea193a539c08114e5002616c800892eb14744ba4abb85ca2c12159c0b51575055617482b2824b05540924abf83e22c7a554c0b91615011603580449533019c5604a8b81722afa187c30f15e129462b48a5094bb01fc58a416182c22972527c4a91515085e13a8a4e8197032c10b49c38166270a220c5210881272e0ab89ca838701940ec8aa90b6900be01781c29503055454042e785ce2a62506c2e71419268e17389a2963f05b41438240963b0a3c1294b1b81ea218258cc5d7048d2c5e17c83c8962b05740c881ea96270bdc27a816508e52c4617080730ab12c3e0408052961b0ba41a382ce96170e5c04680a880130e5c0044b09804e00840f184d103d52c1e03d834f0cbd2c160a980c50afd2c0e03f8aec94d702041928436884b1094535465d81a61972580c08703d52bfe01f803d09292bf6267830315f712b424a431789460bfc18b49bf819226fa57cc1b915ef01e401d4af585fa0c5a0e8c2e90595033e06781068397074424881ca8c1318241964af3804a0ad2578c00f002603841ec4aef80fa2bb6018804c8c1312e4026832e8c070afc22986028b03160430483b295d7009c01183c095d3008c00f810695cf04440984ae5864e013a455c0eb11552b4e4558ad310ad0d2e174834b05912b8e1a7807b00b52b8620f8108834f0d2c02d419d833a12340d34adf87aa0f9a56ec01d009d2b6e005804c95b30bcc15a4ad787aa0faa56ac07d009d2b4e07488e495a301f402642a5854a0b9c1584acf85ae0b02566c16700512b2e015806100ad2b2617582c880eb00bc03a804e958f059c11e4ac588da05c451c4033806600d424a40cd873e033221dc2f308752b0e0d88054952f055454b4ac18676015a550c4af1541033606680ac838701d402641b98372070c24a4abf872e029a022c1830089268600e8025070212b41bd443988722682113c57d0b96089a55ec021003e0ad400a8126947b02e41728a3c9577052c106822695730d54164497f804225fa55bc00d00b116e603785b8956b0e041bd87a7895a0cd23b6c2dd0b0108161028a768c6718cc3d380ed0f6118a62898511024d067e0cf81a500fe013a30fc61f0c511156059808b0149047622a876c800f001c08e45a580ea00bc02c408f818e023c04e412180460484051411f8b4a047a559c01f003a08f2558c025004e08f2557c0c9020d2ab606780a28eef0244050445188a21dda555c707055e1bf2554c58900a92a9e05a80a6954b01bc0ed4aa3890a0f42550c1e109f5186630c857c94ef034405149c7810229da2dcc57f138d075e2dc81d6953f02041bd415f82be049a54ec1dd09f12a6e04383808bb7176c1b24a99854a0ad254bc11302452a5603f804c952711345048448952312e40d24a8f81a6026a326c4f309da1252087c083021d149e265845f09ed13fe293864c89fb13fc24484fc951b12b41b984f6815f032c0574a8b88ba132c27b4a898be6184a543c5e906312a1621883170bd317a43124a8385e60ae2540c113027129ae06b810d810a043219bc02f00ea01340278a5700b20c0c26e8a6a865f0cdc245832e86570cac191849494ff05ec12c4991819e0272258c2b5056212c44c84a7d80da156253dc4ef09d2125253cc087070529de192838294eb02041c04a73864e0e0a51cc023147129c60528007026129be17682ce94db122424783328db70ebc1d486da94d712e45144a6981aa189a533c027003e0e02532c2db0afd298e043838114c3009c0f44a5f8916124c0cf4327863e0c9c24a4a5d8872049a32ec091013910ee21d82b4886f00c402742b3854a10dc32e82b306e611ca52dc55f0ace1da252cc56d0f09295e017807500b529560198081009d17860ae81268013160400d85930bc202a400482c084bf1c3c36c825f0e69294e2d782388b4b16942be4217842e02ba22dc57d0c32116a166c2e705991b36130826b0d9929462b1877c949f05cc12c4a4d81a6028a525c17304ad287606b8a1d078129261d48099070a0e3a523c07d00a5291606480ae948701dc02e44c7898e1522520c48d04b128fe04c81fc947b05342c0499f84e2267a518c28f146228ca51dc28f04a928e600e81e8851b0a340bb825a946f0bfc18c4a3581320e42056c093015928ce147855c9463124412d4a2f85f211ca219c11b086528b6214864094570984289870a8527136c149451b8a3619020e7c171039d28a60b88494879f0e1c1e74a27855e10d24f0c56d0ef509b6252826c8b87128c2a7452789462692109c527025e27842e1821284db09b42a74a258856149c320416b899205aa511c02700460f22501c4831405090e0f8824294430c0c2014a1f8aba12441294a1d8042043250dc0d50475286600e8382942f09340724a15803a0f22509c25902ee) (ReplayFast.packedGroup 6 0xa0c4db87588dbb147c0b685d503e21a24134871682db05b43474583944a160a0b6c3870dba147c0f8854d0e3212040b68b33050618444db851b0e12144c3bc47198a3e153424085d50e86144c37e4717870e1c562a680dd1666280c58c46dd8baa046428f81f10a9a1d7c3c28745070e14442dd87728d97175434446b9844a1c422e9c2f506f516ee21485d3055e127c2dd46b18ae21dfa2eac6370d6215b42ea86908d631b7431b87150d961ae404c81fd07fa170435885fd16991b7638c86370e2a1b2c11281f3047e13342958209046e1c5c34883af0d1e0ff41ef86dc8e331c6434885710d2d1c6638a86530c6d1c5e256837313620f8427d82770a22064c38947158a9a1b2c28f84808e270dcc199832f14da0c1456c8a8c8dbb079c4a946cb8cea1b2c34886cf8ada188a365c6230baa18da333c37309f517562ea865387e61a3a2eac51f0ad60fdc34b868d06e60fe42ea463782321a72311c5130d35091e30886170c8226a424182468c1f144c3c245d5870a07c42a6868b112618445a786410d2a10a45278692878700941e1439987322de223fc2af08fd174600e837a8b7b008450a452d85fa25f223fc35d15e90f0e00e837c853307c4311429780260272124c4af09a22a72121c4a3078505b606e854d070e092208cc55f0d36090c143851f03e204642b2856714562b544d884ab0aa60f7428982610dfa2d4438141198a2614ac1048237048615941438555047e04643858225053224f208cc5670d22090c255855307ba26c40b6852b041208dc28882870aaa07c42a6823f08fe089449e82970a5a1b3c3ab81190e7111fe36487070dfa046423f416d8486154c288856703e22afc2de870513620f740b645bd8ba216f41128a3e82db2afc2e8818102da1752121c2430bef157c34d45bb8c6e14cc2fb424384860dfe2b286968487144c36584ab04ba0a1c0f886dd06fe133c4ee81dd03122bf424a830b08fe16ec2e882430472037437545bb8b7a07f223fc7030dbe1bf406e816f16310dfe33382870a3e183c0fe85bb02160dfc329847f0a91183e381860f0dfd199e1f782870a3e07c42a686670ca62dac23f85490cc616f432083850e25199e143851f03e215342e889a90b7a199c5af871383fa1c0236ec23f04ed1b2e2b386908baf133c55145d58a3e07c42a685d70ba217542de857703fa159438c838701ba2d4a2ebc28704862afc06e85650db905b628f85bd03fa0a1c0f8854d0bae19041c386cb0e2e05b438945d78852120c38b85d70e292d7e1c2864108f215225aac4c50a9107f60f881fc96971fac47880eb116928a61b984fc858b118426582c50891174e21482af16bd06160b981e282db2d840b681850ba51ad652d876a84932d2c5aa824889bb1374514463581ba1ad20fec225013209840fe4241848218d42a74b6184ca2afa585c01101c1183e143860e95470da42b9424981ba2a8c124460f898a1524330860f11252b5613085130e0916fe04c81ef152516c60188ad4863715943b541ff813207bc08d84330b7e07fa0c2c043055e12842f985e70b62190c18d8185089e0d6c5854a5383de294a549c51d0b45186e57f80e08b470e141d5861b0b45191625b8552879b190430883cc8b5f0e3c32283cc8a5f12ac2a9452d870e07bc24080990a5a14bc1c78b6103f914262ae84d9080512061c3809903de0374130850907a2121424085af048d2a1e24881a294bf12bc0d0453183de2d3a284c1ef0c22185c2bb85f90b7a26a41c781fd048e14c42418508944f014458e803507b125de5878b3109f5135601082b0858f0b1c26a8a928233127c15784ab09a20774514817105f6297c0d1811900822a1c51342ef95060ae417784f6928f0f7c4bb4873928e29dc4394b7386d22dcc5a3430d89a20c32578c4d115e12e0e0ab81e294c30084530498989b626225c0c37105692db65b6825a96ff093c24a4b47895a0da45a34b7d86d20c0c1984b7b85de0ae23dec0fb0f79284613a8a1096b32c5c17c8b5896f3134c2244a29896e28a25bbc2f1057125f64be8af48c8f0e1c32340d9956203625a6c38516992dd607488ae8a3710ac28d4b73805e0d625b8c03300a111d60f8847496df0b942c04b6d82e60a025a7c547070a2d3a5b5c4830a0a090223ac38508e92da6171857e96cf03bc3ed43c385fa0f0a23ac52908e92d9624981a096c704c42d5c5ab0b252d3e2158b4e96c317f42e04a378716243a2f4c5e9146d2d7e1c685fd0a11175e06e8b33048b175c1224b5d856a0cba599c0dd166504de09b821c96b700945acc02308e52c8e03f8b2296332c645994b5781d222da5aac5d116a70f44240864096a30e1c06e8b4b16652d3e2928640969b0eac1c74b4b8a9a184430b86411352120c1244b49801e004c0704b4786060cca4c3c4ad130d2d165598982830b010c25381849687008c00e81e2968321bc3f880f512012cfe0b181e2967b03ec48042a7854e0c4259dc0f1112d2ce60b9827304b10a461c3830107a108ee00f801d0475095e148817704ad2cde42e88b101de1fa2194c32106521252599c38716652cd645b88f701d61fb2599c2ff07a11ebe019804e834b03dc07c87ae833f067c01881a4966301fc0294a898912123c1964a1385e20ad2218c49708ae0e1c15782ff08622a241e8436586ca23924dac00f1369))) (q (q (ReplayFast.packedGroup 6 0x1f120d1c0b9076618140d1423f88f211f41f986eb08fa11e421684310dca144c36f89b108ae10a42a58099047e09d437181ef15261ba211fc3f90dce1b7c363823f0a3e187223ec5710dd910c637784570862190c2f486250bfa03bc3a744798aca1bda1e6c47d08f20f32143c59f0dc20a1c37144bf8a421a52000c1430b52162c02a800100062662226c289098d0a4625f844c848b091414849b3899612ac24a497b92f62b2a4cbc2f7070524ce01880e08c3f187c220412f851604ba307c7e9126a0c54499412f825e183a01fc03f0621183e1cd89b30865098e05b80a4824b0494540424184c609022fdc2690c1d129626785fa84cf12941334299891e0a622f4c49f0bd11ac62b386b0834f01ec0d3429f85aa0a7a0a0c14115cd192603086488a2f082c28b4161841605824c6c0d101a615124a6c149044d1c4e57f898c8c6f12b438945fb86062dca121c547048512062a58480801302e400445cd840e18da2c6c14f0b7110e61058438890b09c413786c889071214241854b070e0f32231c315120d11262fd863a86f70cdc1ac41258b9a117c124812486af0d5c1a9849486e325343b383a90d5d0b0631e835715ed06d62568449139e276c2938371036a265c326405788c6276201cc34500ba016c1c0837b0072134457d40058b1a177402b8005058115f60458a8a845b01b42be4219845a08624e5c04f032e00ca495c20b0ce920860d781ad1255206e40f881b03562082317c20b0c5d068e05c80a6822b12dc0ce81a3022a049a230c21b139608721b8c4ad09960dc423084f691b7203c0d888da8663124c1984a3792aa24940fc888493c315bc4f0487d87f20fdc16447c18f82103c20988488f8321f420a884a8bc703d407487c0836705bc0d941fd83fa178c4494a2d825e0e6a243c54b090d269625584cd09f1112626584488c1b07b451644a18946269431d41ff894207fa253c4a70c1928ae02180990f6d248e157811b1245289629b853512e520d641a83348fbf046c3ef4a1590961f64077889c941723540fd88f09407142c1f349dd909a2d9c44f4865920e28dc426442f885e244241ac30307011ec63d8884701d620d20e7c0c110c904f609e81cf027126ae1058a4c9353062c2f8499d83260a0214fc29f058126665b180a488ab25ec22a497589c625d24bec167133125d629a877a92b314cc3bd41c38056070a133c2670a9d0e461c28390819f01f40674953819202b249ec32507d9180e5288602923b0c9458741d9893e2a12039c07309ce07622bdc06d0af51dfe03b80ce8eeb093413d476b8efe1dd43b54729840629da142c737050a1ca243cc02106e2013a310c49d0c411e1609381a08f07056c09d47758ade1e122b4c5710ad11ce60fb81f912391c6e2de871985ea0e02384c709082a104c4b74709921e103c48546cf8f0a1dfc2b587828d6b157c39c46418c821ad43b346418c821e042b187828c83296c52c462381062cfa301c7650ac21da22d9cb6d04a904d600a8135059505ae0b586128b0b119c23480288893117c2244349809e014c257803286830ba41a4837d068212522b4c5690f0514960a78aa489872564437838b12b906ce26181b28993026443c424183de09021cdc5250735113629085488897127c2a742a98852127c17e85848533113422582a9152106ce1428299025e16cc0d9417b82f6096a222c03313390e6e260844484171c64311856d04161a421ccc4c10c05082e10587190ad60e64384849d0a8e1c6c14983f908521a5c337868b13ae224c264867e8417082c1ccc6530e35082e38c867d0c46151c38d83f90d9e0e1428e83ab0e1210a43458893060218444ba86010c16190415f839b041614ec22783990d29114e22b84530ee91cae49e87248e3f1cac0b6871e927b05b439846cf8e361b3c49e86908dd30fdc374493d87ee1a322b9c4cd0ae51b3e36787188e3724f434e416b885205aa2cfc28905161c6a1b3c0710b3e0d9a4a6c3af0d2105ae250816a927b144c34d855f0e3124de26881dd0a351de6072843702e6068a3b9c41b07b114b6157852c8eab11bc27e474f870e0abc1c847398ac21dea38cc50f0d31132618084c913551c5e530808706f9188632186210a9d1c462b787668e13145434946dd873e079a365ca9509f518661ae82fd1415116630c84588d730dcc197466785ee2b320dac157022e06d409c45a98b2216a453846498056015231bc18f152d027e0288053163a2cc4523800b003a027c59645e98c860abc2f445d580a22c740be82588b83002c00e809e8b770e2432445a38a9e194428fc3091125146e256866688ff03d459e447582f624da219c52316a90e4e2568b7c847f128421941f1803e11ca0b6c63702da07c42b683f30d2107f624f847e83e305b42ea851f0a5607c42a681fd047e1a441d7839307da1d0c1fe81e70eaa1e6c1c285a30b7602643b885150e1d0e4e0b6851f03e215341fe868d070a1b2c2dd830f8a221a4a11fc1fd07e605b20fec5d5023208fc34883af0f0a1d142898711013207f42e085fd07260abc2888772847f04640b685d5047e146c3c283dd0a220c3c15b851308ea0abc3b9460f84c2183c388451b8baa04643a244758a56082435c8237129905b636e816d0ada1a442ea811903e215343af873904d20fdc251854f0e9e195c1c284750a36) (ReplayFast.packedGroup 6 0x2bac13c85e301ce07ac025850d07c6156c238803110262d245094471935e2bb21f1c4df0aba136c24b404b92fe09e40f580e708061364286804b15d909e6073847103d7042407383e30bc607ac13c870188fe14261ea8a0284f309344fd824d06661c0425a820b04f10f8e08480e70a120f8c3bac3d508fd0f8e4bf8aeb01ce1dd428583e28eeb137c42c80e50c2a07a2284c50901ce142c374c20b0ee9142607384df0a1215741ea84db15d625fc24bc1e910b111c64bf843683d714242ae83d514d9039e4d580e68377125c42940e78fca1ba44598417083a107c1fc80e7111e156c1e2885109be206c43584e1105a06ec0f581b70092064c194880110260a64238488f8fca22cc20b841d083e137c2ae84db105a21aa3f2c8b30dd2105c20e841f0fc9214e347869b0b461a2a3f2c50b09be206c43584e10f0214f4400478183261e023d8c1e50a7a064c4004735865e12d42888333060a0ad2374c8b3082e107c42b45e3860e28822dbc4b9031a1252259c5e3108110f61f388ac83231e842db873501d21ba20bac06f0f61039e4598417111e039c0ba85530a26142c25b8a4d078a014c23f41759166105c20e888f01ce137c41488d510a20f14429805302ea122426989ab08e2206c3f28801032210f408e4175809e00d4029817509be12cc51789cb10b12356073888f1166107420b83bd133620a443588d51662062c12c48d5907e233645f890101d221ba45dc55b092922ce43b81e6915b14f442c488f883e287241ac1bf0c7920a641a8829120121c607680e910e1039e4d580e69103242c46580eb0ff5039e073888f078f105c0f340e7911e079c20f88ad09be223c073888103cd039e17a841d01ce0f1a431c69b09421a3a42cc86310b1223e44780d31335223e43b8417083e223c456c8571133064c598488f90ee105c20e8881883e21aa43bc50b0ed5218e273886290d71f9440d486389c224ea42cc93509c625c23c0c1e50c2a09f2374c78109ca1ba242bc63313b9206e465887f01d2242a3f2c4e716591cd62db87a10fca03a4271888083631cd440d81b112611f96456885901d223a23e8c87f0ff603bc46547a1921a1e823d6c7d10fca1eb407c88568fa323943e880fb10851be637d86f902da1c32000c0b700011f9607a80f70fc90cc62468330906b20d43f880eb117d20d6076883490bf221407a87fe90bb217447648478f72217c41e45e3908e178c07587ac90bf03d43e647c781d203d43e346fd8dfa201242ec7e901ea21723a4c0f7117d06c60d889268ad70f541f4437b8ad61a62025c30300960b9c1bd46a381e2227a2b5c56b0d350d861b087490d4500061078000837706ec0f4427395820394139812690a3009c42843c5804200741e2485385e20ac41e2800f15b911c617c847110a3008c1e2482d94c228e41e247bd841609ea373c19513bd18ce4f6883b01d61eda2ddc6330b761b9c3de882c908f178c418483f8cfe09a434d47b981d203ac3dc483581f21f2a414c7db01e6227a410c7bb01ea20aa39ac82110351bd6130826f0e69182607a87f68097012402586088b9325c444789510dea08342e448278316065c24a48138c12013a407c86b01d222ea400c91112be03dc44247c589122a1a23fc7c508fe21323e2cb4101f203dc3db447f88fe1f6a3d1c8d101d222123b4c7c50ed10bae42787dd01de2282167c2eb059d1e7e07787d68e0312e419946fd81ea1e92377c7010df908fe11f86ee8b3f167c490477189162d92380c70f0e0213fc38144978932125c3b846f585be0b6c4b046e58f3e20fc42281f5108d07de0fb87a310d607e448c41f78f4607dc0fa885088971b9437a844b0ddd1e8e48a886303f624fa0c7c18f03c91da63b48825016e2112351c3610d4511465338b00823b114408e86bc88af1e8c0a581531249114622b84508f8b02ec3e247d98292053c46a47a3922e05344aa479f941607dc0fc88d6839f1b8c0e74769817a02ec059888886c71da440780610fa1019e3d180670fb10d861b183610d3d019e03680670f3d1f663eb806110251e8e034807100c61e8a3e2c0c1016a209a3d0c8e909c223ba3c0c85f09c221623b4c06900c61e82388c7690ad61c4236bc4df0f010e0e41a838283ab1b5c0ea86f28f031b3c35a85650f011dae348856f0d35180e26f86030ed51da63b485710f011ea605d87a88e930d7c3a447b180ca01ac3cf47a9817e02cc445474f816a030c41446eb835606bc40046e989ce22022e3c2870ded16863ec80f311390ace470814511ed055e0a98b68814b06f40ab8138800f052c10682b30b8a171c2c785a1000e0292319c5bb01f218ca373c0f101e61ea22ddc8990f6100060d6800087130e244fc85ba8ccf03540428666896712cc24a46e3817e030c06288448dc301dc55c8355163d0f0606b83c08d8f247c4a481f910e91a0e04c811b10a518d6482887501d2230a312c4130bf918164648415113917f631a86828bd317a447a840f11e517a620a8413129d1636060858c8b6f16dc27384e3119916de45684e1116516d655b81388b5324a420988dc8b3f21dc0fc894a838b07141a2849480bb017c02e800d003e04e211ac01d0469147e07d87d2898f29042a940e7804a2862001c0650b6e16d407385891372000c02a447d8956133427b447980662b92218caa905b2)) (q (ReplayFast.packedGroup 6 0x1b6a37dc883121e03d43fe46cd8eee25e2119c6cd04661bea29dc51d0a751b2604c86c88b8301442e080528eab114c0c7472191da22c407587e88e0723dc5ab88668de3219c47b80f50fd90886110821b1562263a36bc7eb163623c22a6c77708fd14b642b824d13dd14163818721044a1d72281c385141d0cce1b984ad0665140604c8508847f1bc411f86f2885310a42a6445784c2115a240c5190901121e214852c848f121c28185010a0a091a2a6c54d14a50f4636b877c848f091c1e8475387ca154a3a7c50f050105660ac822088af07bc123c54d048d0c7e1a484af0326115c18f84b880eb01d4484418582ee06123a5c2f509f51d263a480ed01e2213a3a4c83d01ee228218dc76706361d9239ac8c110e2240a139c4d103ba2c5211cc28904e608e2134c2690932153a247c3070f4d0006032800086c30d843b2448b8916123c27b473187b21c7e245848f060e1eba2dbc7110b6d114622883788e3b0cd43d4884a83d313c40f4435d86c21d2c1ae874088a704743b784530ef507de372841103ed0ebe1d483ae88a311444c48a628b9f009400e8380875f0ebc3c3456988261c721a5c45f0f05075e2b485ce834f069c007834a828706ac0a181d68e3b103c44d4263841a098a38dc41511911bd637a86748e3315142868a828e1f008c05642db85ca0b6c4b540c581720312380c15314c90c9e0408327161d031606288888dff01bc475881511ea222c00088de8dfb06bc0d58818864f17c419346ef860e0c2c1bc46eb810210da0f8c02103e101be375806f00c62072375c8eb00ca2052357c71f0d5d1b6643c8a9e890b22344848397121d09961d483af0ea508ce36682650d9108c6119823084d7121436c826b0e1d174601285d08da70da457e8b470922062c58a45a5899e0da42d289e28d631cac3bd46a39042223234fc73101ba1d6a18fc18d153e0c7c24a465d8ef61c94112870a8c631bf440b4609864e13ea145c875118603bc3f9421383da0a2c10946038c0606ac0d788068c0720240d688a68bcb1bac42a81ad10050bd626582f50ea9173e358877a807301ec01c45c9899a2c522b6c56d0d350be616d82df12c501ae17c88ed00d61f6a17cc06f00d21fa217ac2f905ea13f22b6c56d0d31171e38e82250dfd16de4f0877c8b5f1dbc15787408b4b2be41ac45418ac61a72284c3870b5d091606e824489cb077c0f0802889bb142c3488497892e1a7225cc48b091e13ea250c691092f158c34d444d90c61a22118c231005110f604c8aaa8793128434f86a5076f12742d141c3835e070a197c99f0c7e1b4a139c5cf0899043e0068b0a821b043420084970a1609ca086c4b904e60edc08689ab021e0f240c9832f08790f26139810d09be142c1e441c183820a6a25cc55104e506e64fa81b8860b0c14199427389ca09cc1f3810d021e0edc26f84070f0226ac26e855d14da12e226ec3e7142e215a1e4c46d0b7a18c41e44305860a2d7225cc3ed135610f61b08252876f137c08682f5153629e418183b7087a0bd421744b3836e070424a443d88da137451c442f8a160f221dbc4df021a0bd42728a9a821b0edc217810c850f15c434c4285850e0a142e343b78a7a04341db842f8aa21c421dbc109021a142408689ab076e10bc26f87a1138e210421e84e3114110f627187dd01de213a217c10d1356137c1db8191138e12cc21e842f09c61ee221ec0f501d6138c41e442f89c61f32197c42f065d0ee615a8382821b04341dc871109be14445ac88588773043426f871b0802125a0e7c0e90e9102ee05d81ce866b02ec3a7410d93560cd4086850b08790cd6285827387fa180a086c50b076e137c2a0850b041609ec14081730a1a0ee408683b709be13941c08a6706f212e40d08abd066a0c1c13988568a83139453a44578066115a272c4010c05136e43d88c701de1fda24bc5690d2111c640b884d111a1f6c4bd89c288c712e43b8833488af16dc026442f8a220bc439a8b7687c7018c037881e878f1f64469814b11c501d6304887a805f295c2d28075005e0c0c26e42cf859e232a1e0c25905350d8e4668363109a03b441d4363919a03dc35142cf916213944684279960611fa12fc4630fb5094e485887f01ea1fea0f5c8050f4a03bc4054117801a045c2f241bb938a097a0bac7a31221039e0ba83628097012c41b87c71135012e02587c701d61eca025c79f109100de01b865d01cd00de02584df006e2144517851106f5012e01b83c7009610741f980e7006e137c07288590c2a20b20c7c85f1221012e0f3803781ce012c1f980e50a8214f4073804b07e6107420b8037031e094c105850b0c2a287c2ad82510652012c1fc8037082e107420f83f30a1a137c42c81bb14ba07ac3d880f709c221fa0f5c6e503d5094e12689b50aba2a242868a12831f14f4073804b083a105c0c7803683d710bc383418f886e01fc42c40378a82012c1f980e701ca07ac2ad849104a6039c066804b083e10741fc81eb09b600dc26982cf082e142c536855b07760fcc29e852b0416143415c825d00ce1da437784df10b2063c22b86c70b92138451b41eb8096107c20b847f0096157407383f3142d012e0f5804b09be039c17a8a7507fe13642ae8a7304a203920f5c4df009625fc38c84d907fe0bd41e080e701ca15741268700809714f4073850912fe) (ReplayFast.packedGroup 6 0x27f40e981210d22036457883fb0536009c060895b0e3e1f0420780f0804f0424090833706c612d40408a550c9a009c162811301d1074e017803d021206ac05d819d13fa0ffc0d9837906ba03020cec1090dea1c444ad869081b319042048121096e27f426789e70f5d02ee01e8109005e06ac1b183d301b2079c51185bd0dba0ff43208121096e27f42888af10f5e02ec14d84cb05ea086c0e982ed033907062db81b3895e13343d78081154100f613d85510079067633786950cfe06cc33e41758ef61d443b2869f075a18120a1c4e312b103a6084869101d204f634886f30ace1bda05dc1e70b7a0fec2e9403d84f612dc01781090a2200f405d8a4d0146028453b8025003a004c15a809b027a06342fd8a73069a1eaa09ecb3507061c2434240bb807a09ec28884b7005e042442b8193031a048459680bb027a11e440d84e70d22105434f889e827b0424596812109a6136423580e10e0603645598ab1070217ea070c97502e902ee1ec83fd0dde079c2fd403d84f614440178109007a215c52680a3014229dc01280230026004459a82b5024e026c342870901761dc427a8a250d3102ee084802f10ae2934051801d004a15d455a8347074a0dc434c868d0cea19fc3ce879b0b7d026e1ec8979061617442fd403d896e064c0c6803d0d6a1e9c58a80330c120d0c36c403d8e3a0f62017c03d005e09dc07281090b6e251c3bb8b1d035500f6017827701ca043c4fd81090a5e02ec048809b151e16840708023007a048c32083ff099a186c4c384a913421c2436840bb8a5e0f5c13c81ab163a2ca432084ad027e01be2668494805f1ddc4fd802f00de19142db406f805e27ec29780318ada1a42017c03104f603941eb810f13f6042428880bb1266064c0cc802f0f4e024c0ce83fd07fe156c26981e70bf6079c19a8181010229d42e78a6705a62ac4110813d0d2211ac13284530b3e01bc49c8143125906760188120817727ec13d80e50062042409083fd03ce0ffc5a480bb10ba11442fd40bb821217ec08481f10b9e299c11e86f0806303941eb827b15e212dc08789fb169202ec4998031032606640c687a7012604744d984cd033a102414d83a501b2288c4f4828505361b1c37c40bb93f609ec07283d715e2043c08480bb03121b9c0ef864d136613340e0869113de1c2414280cd13d102ee4fd851101ca0f5c57884df0302043c5a4846303ae0ff41ff89a50b922b64247810910ba2c1c07385d105ee2b1c16486f1017601d40a782d503b5075e084829b0d2227bc0eb869c88c7144425b81e7144616f450983fb0c52118c2e989d08a6714cc29b89448a6714d42998940822f03e44ad871b0ad2103c08b43df87be1b320d5c7750b7503a62d480e911b6104c38240e98c0617940d581af01d220322d4c5a90e4a24bc20988e68e4b180c2f281ad01d22042391c8cf0dcb1ea448744b5864a2a7a09ec21b02790ee627d84fd03ef132c23741f18a2225d40c782f703e2265c25a83b883eb1b9418f876903ee03b40fa88a2891f2e04247471f8ec21f0238ec4b901021c7a388c081127a1cc207bc5bb127a0d8a062cad3018a03b407b88308e0b2dd442d46ff86e21c7437f45a1812224ca086cafd0dd900de086803681f31e7c2d080f901da1f220cbc1970dae154a376c9d3080d0b361c98303059a1692367c7670bfa14dc45a46b5899a133c203468581ca1d9c2fe8537119d17ee384869081e303c444e411d93ce278c0274119823a1dec39286c302321a12089c1130275084e28f869d0e0a1bb439182130ec50c7e3c3877c85db1cb418d856705d90c6e38682610e650bb62fd873683af159c39982890de506760eb808105d2067418f41d789fa13ec176819d89960b2a090c1d7063504562888115024206721d9c537076517c60b985f08397072c14243d18d9e1ad41e845b78e2216dc3b240f581ea285238dc41508261fe4075871a8f57173c05142eb908e0baa02bc057027104fe24689d480af015c09f47a981d61ff23b0c415082603a4464473b84d6130a36bc07f0dad1b4639d87050da21f7c3b0473593ee0e9236bc75d0f5d111e22387828643028c050801d15b50a9e19082a68387053c0e14479810211e2000c001116d147e3b387350e09069636b81a50a3d03ce3d480f30fa51ea607680f90f851e1e3c380f71675147e28f88f081e703cc44b43c7878e1f5446b818303b51c7645780eb0fcd0cd619a871c8e5b1cb4382435f86be1e8a371c6e30f9d1e9e0c6819b09291d6e3f8875b117d1e8e4b7887f071625923c0c88512e60e2c4b44001910e202c45880011151167e11b86f908a6167a16ac2d505b2259a3a6c4b7096a2c7238ec7a90e3a02e441245398a722dba07ac0f50f6a03ac41c40f581ea03a43e446e38dc61eac075882e8dc703d407487be818b1e0444a40c18e9a1e8a05dc0bb0dc60302061c0c301891e7e47f879f1179030647a80bd0182212a3d2c8f9117203a4434472d84c21cb23d1c80f11f9147e28f88448f3f03ac3f74787906603b4422478181e2210a08bc0f30fad044e08981168ed307dc3b4474d8e9a03b407b88368e9b226c07888488e6b089439143618e921cd21aec35d06c1171e2e3874c8efb22d443080e911e11da643681f912351d7603f89a906551d6e077886e846b007c11a46db81de220a1d7c3af0086)))) (q (q (q (ReplayFast.packedGroup 6 0xd4153409188f60f32044c0b90861017e03f875d069100f61a984cf069e2be427d403781d61f8a018c7fd0db6233a013c20b000b001402f8037004e00c401e8217064204241b1891d018228ec11b831f04ae287c2ad808903ca197427380c4811312ac04d403d806e017c0188005004e00f4263891d0242175412c8491018500f60138031042e017a01bc05f000a009c13a8321007a017c013827500620014518861501120244002891d046e042402b86910bd200dc34b409183ca08dc08487030a3e197405d8b2c811312ac26680d916e100f602f855100be009c13a8031000a04842558091011200f2048cb71144e1ad202fc00501220c8402f8031004e190451d82370212015c18f40918c82017c0488031000a009c52581730ab60cac0e040918122017c0188027000a190412a855b0b6e036c03f85f104b1036e256860909f605cc1934091800a00c402f864102120d8c0e085c080bf017c00282810336064c01381730c8202442db40d9899a12b4193844509f5022625684cf088a278a01ec979080d00c60028027006200f42a880d907aa1d3450f87530646022206cc005006200f409083d514d61d3435a809b8dae13ea01ec00500621d340138553021209d45768b290042007401e4091899a1822044c2511175017e2db8005050206cc3204005800a1a4401dc2870d2d0016084803b000a009c4eb823700ae2cd404485510061012602f82c106de016201dc005004e00ec45580270076001412c81730922123414681090b76293407c857514fe0124102869109f208741328447074902260798b4a80af19d434c82250cf900ee01d8091000a009c04d80a3004600740c2825a80930a345a180a28077024400280270c82026c01d840707be028c2e88048807715d404a864109560014013817b099e02241b784fb09f205dc01d836b089e036c02b8a4d01b20b1c10986990ace1a7206cc005046e042406c86ff06e221cc37e866e81b725f410d409b81361902048c027049619042558091099e12541858351080a026c2ba8a4d0749036634e851f0ace1a6204dc109000a154442b409182120014203855110ae028c526809a8113133c24a834309f5012609f825a802f0d3c32a40058092005c00283d5004e022450f840702421444255875306060e4c17385a48113012400b8511000a0f545608109004e094404480910c2a28cc11b877707ca06942f0851f0cba07942b881d50f5902ee2b881d481230484044c02704a2012400b8511000a0f54560810901b61ad425587130ea6125404885e115fa0bec18e840708fa13ec4eb8615168608dc58b81a50a3e14142e387c10132152c1e786c90e0e05ac36f404995be001200bc0050aa2005a017c1590435005e2db80050ad6009c126824f07aa0432002c1090a9a009c0028017049a04840848511136e1ddc2358754802f16dc002c027049a274c01884ab004e093c084802f15821ad4203840516fe0ce41ab801706860d441ca80890126024403380750c62094c16b80050b261a8c5538470805f009c1268031142212ac127810907ae0c345bf802f16861934584803d885e17ea017c027006212ac1eb8b7f099e0c3406f805f02121ddc296863110ba06bc09e4027804e00bc01e8049021209dc1908363123a030434b84e709c20314591836080930364013803d005e12ac05d86b5009102ee13b89fd0642014c0288b0f003e2acc2de800d024602ea06cc5b7004e00f413b802f02120c841b1864101ee0f9c1f684cd130e030e3ae813e809300cc19386ca807b009c13b8233005e04242dd8a4d01f200f42db80a314ee11b41b280490a221b3c0a18b5b0826240a024c109004e09dc01785b7046627f42dd80a3149a0124348403d807a12ac26f802704ee042401785bb1052293407c85750466144410280a30142030c0128023003a004c008800b056a04ac3488117082618e447d82dd01b21ad43a98495072605fc376805b036e039c1e3836481b327f4024c0f9022e104c2e887d507f60eba01ec02704ee0424017882907ce009c13b8109005e03642dd4027822a03a425b80490aea009c01e802f02121d4c2a985110bea0c9452682050146009408e8b5b032e0674396817508060e9416584d30dae03b42b4860481db03b43d0869e82eb0424017803d004e03a425b8553022a1d4c1928049149a08140518511023a2d6c0ce872d032e100418d857102e906764ad85fd0ece22d429a88c0832f009c0748115096e00f42a98753064a048408ec4b70d6a1b5c58a4115807a04240178049149a03e407484b7004e1d4c2888115040a028c05080250026004415a85e102d22b14198839309ea1bb4141811d01e614dc18d411d8a661adc34382450d5503c606e868e81d300bc01e802700921bd408483e7149a240445f862512b9012607884b7007a00bc08483630b76009c3a9851100920c9419180c1023a03a434b84e709c203141b0819709a611aa08ec4070242133c413811c81e300f40178027021216ec1b183e906460c9432085b701d31ad441385c8804f009c050800b01460074526803d005e03a402789fd033903a601380a3005e00f407489fd0212293407c869106e2045c1fd85d081d300bc01e8109004e036652680f90c820ff41b840bb82121a440fa8674804f00f4017810906c60f4c0d580bb033a) (ReplayFast.packedGroup 6 0x1194089405f80be05bc23283730a1604d4089802e826b106c02f816f08ce11941b984ad0609044e20b863680bf05bc285837300be14f4017c02f084d026e28589f1139200ba02fc16f08ce11a41b980670a1601f404d805f0a36278c25c84cd005208bc064821b043a1e0c08981350dd227ac3b9840a813701f449b817880bf05bc275807d08ce11a41b980670a16082c29e853f133a2ab401481e300be032441386d308c20c1c04d8b050dea130a0b7c373091605bc199850b145205d40bd820b133a01fc25684f709a212442b9817703c62bbc5c183c1043105de5148373091605bc199807f02ea077c4e4817682f705d45148373091605bc199807f095a0cb427b850d041605ec0ef89c90a8a03544ff417b96120ad40078ad082ef260c2a2417594520dcc0b78427077a0eec272848b066612b4196850d056a003c54a416f882e15140b780d501b905be20b8a2906e605bc0f0810701b905be51484ad09ee13440b7850b005d05be311842282d7084422a8ac282cb0b5c18a85db053d011e0f0804706ee1f14550415d81ba109a0acc3e106e6146c2888637151213f42658ad905e6003c237801f0099050e25589b107c2146c28884450c6d04a610f81ca80a304a40068050825f105c06e41158d1619bc33e86950d1a04bc34e40fd895e264a07bc27315e20d144de40f58856160a06fc4490f31037606e811501e9037607a80dd07c21a2206ec0f507c2037c07e80dd095604841fb83dd01ca19fc59986110bf21a3407b813b8a161a62090c4cd036625da06ec11507c21a2428982ff02420fe414986750d2e19fc345866f04c2126c06e84bd02de091a090c51307ee0e1c33a867d0cfe1a3413081ef0a521c5206fc0f501fa037a08ac3dd0d1d03f607a83e101fa1a2206fc69d07c20f74206867f0d1e1a2406e8b33070e184430b85130bf2166433a8a3504c2026422b82ad071e146429180de81fb154407e41018aca1a6207ec3e107ba1444080851301f9040658284b702e6085c0cf8629003e05743bc40fd8d2619a40c38674807f26d401f40f5883200ba074c61f0c8503060c2864c809707240e24049895a102c024830315fa133c4f185a5149e1d741738330809312b420582cd099e1d744f1402f805e01241ed868e805f1a6c025804907b603a401780e5107e0c4c20683f907ee0304346869901e61a2c33f851d07120c042d180dd057a142424c889d1192025c1b340c1907e0fe428680c081d303a40258049107e0f6c07283f707f21a2c44985a30c2215dc24c85f90cb61a5c266851b00be03d435780f70d3103d64e9850d052a077419740e9809601241fc83f701fa1a2c44986130c5a03d430a80e881eb03d434b8a4f0a2d03f630a868b1126184c31680e9036a1a5c07ac49901f2168a074c68d0cfa19bc5168694805f0a3c23a828f07ee0a4c51889b7137600bc387813a80971a6c34e804b01d1037e08080fd00d2181a062c83f0a1a0312025c04b07ea01241ed850d0416039c062c68f01831a4c1db868a8127024c1d24067895a149a025c0ed00920f6c205813d095a278c26785270eba0b3201ec4cf091a124c01e4049822a03b4062804b15ae012409e827305560fac1f7883f0536019c287827b0242037c2ab866f0cfe08e433a40678a1e0472024c0ed15ae031459c817300960aac206852b027a137c25782730a4e0fac08e83ef07a6039c4c984bb0242050c25f85b304b2143438c8283056e2a0c15c80c1042a152400784fd05a60cd43318661009222642fc83bf00ce03d437182eb028e2dbc22d863f0cf202641c84143853a096a090c6a90d8a1acc33d84a30a05031656b804b018a09f40a181210b75050e105811c818b03b4062813d8d3a048e34b85610d3504860288053001e135208ec0a10146004c08e403d807a0d6208ec0250561045e00a800d0621012e025811587e60faa078c0f10cfd03e610580e68097012c07640f787562d3404a80f481db1a74074c5f70d31012e02583ef07d5012e025869a8197190c3cb40c5841603b2025c04b07d60f4c07c820b01962bc437a80c50d5219c433b86810d420a2407440c5894612bc293850d0a9e195c2fc80f704f60a6c08a80c50cea19fc298868c81970fac1ea83f101f2082c28681bb04fe045c22780cb0cee19ac34081ff0d49045e2a284fd14ee2cc42dd411592ae0436157869281f30fac1ea850d041603b425781730a4e16cc12c828304ba03e43a2810d0ca2042c148873e821b18fc39e40f987d60f5410580ed02e614341e984af1326149c12c825d0b660a0c25d84a30a9e195c32885f9021603dc25f854881ef19ec35f86b301320abc1c840ed87d60f541408a7f01da175412c81ab091a04fc04782050a4e1182076c2811155032e345832f0d2619a417e86590bce129a062c67305121cba061c0790371012e07680c30096082c4c680a2809703b406183eb07e6012a060c0cb0b65012e06283eb07aa1a5c27081910182226402540c587d60f543a4836105d622640c8850d0d821a9c06286c2818703b41f583f3018503660ca84b28187113c287850d01ce1a7406c80c281e71a641d5868c81db0fac1f983d081d307bc23b40e78d3609bc33a40df8dea1e9206dc4e70d2d036634d80c58c42158435d40c38e8615843a040bb816a0412003c0b5000d02e60b281e88137)) (q (ReplayFast.packedGroup 6 0x2dc13185950b9600c4015822b028a053c39085cd006e0aca015c0030002082c0154031800600041058575002a023413185950b9602dc1068019029608ac015c537149a1b9200cc8d901d61f8200ac7bb01d62232001c77f0003000442b8003002a01dc0838b2f01ae00c400c804510ad006642b8077020e035c018810908421f441708983165614dc0008003002a103404681a2802b20ac07787ba8003215c03b810710ae042405888570192221c41d87cb0002022c02380a90b2e176406b803101aa2cac00c802b0029011e42b80d7006203244438025008b0e541cb86e109b500ae0a2814b02a622a4452843911a1006620680190765005605888570192221c41d87cb0002022c0548593081a035c01880d51656008c4c085390eda0b8416c88d10fea232c0aa84da8003025402080ef01560002001c077155d000604a804110ae00045708030800303bc04a804110ae000400180e9110e00ac1ca8014805703bc04a804110ae000400180e9110e022c06a80fb0eb6082431388a503d601844e18593147a234433381670fa2286c170852b081e068a00ac095008207ac00a83971596136c19c8a0d07161fd200ac0b301de025402088570002035407d875b0412189c45281eb00c2162c2c48591002a00c402387d105c22c9453e8149166d005604a804110ae03ec3ad80ef084a1f444c1808304762cdc2a1810d16d22342000c0ef008202545958857000600045578887041e22a40f58209165e2ba4083810901ae00c4015858b08420052015c0ef041e22a40308209008202542c88abb138615f405f40018082025459580bd10ae03ec3ad800303d600ac030820901de008400f8083010a01cc59b87d1081a043402a88a9000206b45228649072a162c022857f00620b5c1d084da80ab025402080ef01f61d6c0018209021a1f4405e81eb00c200542c585890afe055c0718b1105ae2344443803109b60e844c2401580821f440f5802b00c2015454c81a909b604e414e801510f9038e05e8061041203bc02080950b2215fc0ab89c305ae02fe08988d080e7010404a81148007025402081eb017e010404a828b041203ec3ad885701de0354083804110ae020c0428235166e1f440f98201035e22940a48183000601ca05fc041012a0a2c0f58857165602fc0418085166e1f4427381c2817f0254020885701de2cac1068aaf110d02ae42b807704122ba4083898301922cac443820f041a22a414581c70b69011604a804110ae2ba459780bf01de032407480ab137e2c9459580130fa22cdc0a7853901c623442c3838b0fea0ac421d8313008a229208ac10910ad044e26d83951309043642b814f02922cac53488a4808f02540208857010a270c2be839509b60d1c1748421008d03a6317801f1305038e05f82e10af5037e1058776819f07740b88a5e81970c2431d40c7826216b411640c38a26024a04dc08f1356028c05083a5004a2802049c50b000901fe09b846080cf273434e403d95fa0da4019803d0661017e01982cc807b0b9c01e404d883604ba024c4cb0285011e0238995156900e61a78038808f0d1c5064029876a00a42a280470842035459284fc808f0ed40ae83ef008e14341ad80490d1e18ec30985e7021a0c5a024c50b0d35011e0178688805300bc344850b07de012422f846708d214341fb83b5005e0fac1fa80470f7a0134213802909e213ac0418185164a1254064873480530974233846908be04fc014807700be12bc3a7405f87d618ec2bb865b0972117c227830d00be0a0c23a844b069606c202fc6130aee17cc32d86650b86032c14880de805300a410580c905020e9425782cb001e00540278784809b00bc3de83f508d214341bb84f509de13a410587af050205cc4c981a1022e049a023c3ef005e0fd4024850d008e20fc1e4869a808f0fbc01783eb0a1a119c15c83b500ce109c026800b00fe2644064820b0b0a011c39d404d876a0fd4233845f00be013203fc3b507ea119c22f800f05960e92033c02f06ee13bc27487af00ce05f457f825880cf0ed401783eb07ea119c22f805f009a1084414404d876a11a4213804d0106061412c405f936a038c1658092809b04fc12c4049805e143423382b908be0fdc1fa80490836142c4f9875f0eb21d1c3ab849f0a4210ac26282fd089e190c157861d03b2042c2ff857905221104221816905060cec09688231486073427880c280930ed40ae83f508ce117c227850d07ee0ed41ad850b13e601241d282bb13ee29ec0b4804d0f261e543c8878d0982128c243404d809a1e24074878a809b0bf4262833d0bd617bc31582a908821e3a024c41908d2193c05883b508ce0ddc27484ef09ea00bc28682b90a560e54206853f0746031c3d7806b0a0e2c840a780750df60b542c04033895a0c0c26789e30066209c54a402f80fe0dcc285802f0092044c0b7846706e6019c256807d08360fd402f832d13ee0134083405f93461614026c0c913d50126026837300be0f6c024405f895a0dcc03382d100be1b4c252405f86e601fc213804d08160c1c3b98373009a01fc0898067084e017c5778273022901fe29e816e809b0dcc0b784690226133428d807f0136133428d811300fe12b4019850b0836107c067820b009a11140c5832901ce130a089c11302de119431b83730a16106c017411382de) (ReplayFast.packedGroup 6 0x11fa005c00902ba0ddc06e800109da00bc1a488568003057406e800b160e0002005c00902ba0ddc1ba822f001605741bb8375045e00a4057400b81ba00bc2068335001625cc4488911110a0f8c082859b0b1e15f44b682a50f01002e06e800b02a205340a38913024a249a005c0dd066a057401780290a56103426f800b07c600340078b0d087e116417282df12cd003e06e8335081a0be42dc8506801b137c152800d085a0b6c22d400b866a243c476881705ca01942c08485054a2192004c0d113350016256805e8007003c25b8553001206640c9820b066e002c001850b03020c4c2888011109a205c47688d9012e026403281490026241c5bd8b77084e0012009c2af055a047a008c00f096e154c004800b04ea0c4c10585110b6201f4597804f057200d41ec80f1118a10f441d40098016003c25b855304ea142c189820b0a2200440728b49021e0adc00283f307e2004c5748b2f168a18a40048b2513820324590801503ba01fc1e185c706be1ac200acb210536086c02b400987e612dc2a982750a16082c0d083ef092205c4210841f12a613ec14d860f0f462c8410d84e700121cac39340138416003c25b80030aa609d400883130a222d2415b800b120e213415780990e0d0046288800b10ae0c4c59782b913ca1a4a005c0030a160c4c1058aad040a26ac3bb80a301420074005804f166a1a6429b890e8007142c189820b0206000c10289ab0eee028c050801d0016013c59a86990a6e1c8a001c00f096e154c13a850b0416004431980e5021e000c00a801307e60012009c1030536004a00ac24902c2033a009c0f700ce27ba001c011001e12dc288855304ea082c3198b4901ca040c285801304a610540388691084e0fc406683ef104221441e28ac9016a269c517865f00ea1bc40c786310e0216740014013802218cc081800f0a16082c0098005001e12dc28585111626063c2a981890626021c1a0820b04ea03941f983f107861c5c1f783d701b2135c05682210231004e10584b70aa609d4319810f01ca040c285851110ba004c0d08171047e005c002863107e606bc14d89ee802705840af818f12ea1bc2008c103001e12dc2a982750a160c4c1058193031a00440028427010211e4009834d06fa0bdc55886eb02062cb407087028023142c1058005001e12dc2a9818d0326082c19b810304ea142c189851100220484009874b09fa09cc00f802310a2056c563829b086e0e7c09486348027048408186eb08f21344033829b0c69004620e85110626003c25b8b770aa6064c13a850b0022039421b83ef07890046081831304161444596881b09ce1c2c2d784c8801f0c4c105800f0206004c58e8b0f0642027c00880db1035004e009820b0cd228ac33a40138626003c081820b0a22037c0518a77023a29340118b350256142c39185370e1a19b449186bc8023144428584ab0021003e00780430cd1003e189820b0026003c00a87db161e027c273890a802b14445238b2715d22cbc3f484e30ffe142c23940138a220c4c28584ab00221f6c57485110a1612ac009820b155a1edc09587e1020e035406b87ed0ffa14dc0fc870c8027008400f808501060ee2008cb0f1662014c4bb84fd0042007c0fb400f8626082c288800f0416144438586d502361dba007c00f148e2ba409587e0801f1f6c02888d8801b2a0c5bd84fc8013082432e400787ee009a001c0630175000619b80010efe000c000808f110e1f2c44f8829001e07cc1038203114a22dc0098009001a1c840c180071186071c02e82090caa232c0a58069016a089c1708014801b06f431e400980060004414800f040622dc10388a50296023c006800900290036001834f00260004414800f040622dc10388a5113e023c44380b50412083446181c7003200340088059003a027200cc0031196227c3e580a514121c8446882cf03060b8c292401380060004414800f040622dc10388a503e6023c00980159356233a009c8871152083c0a587cb113e01a405a80090026232c32a81a90282169c2e28559076208a2009c11102960b84063894d035218f445840098f96227c034888706720024009400f8002003c00580a0801f000400780a080270d54463400f800600040098ae3006e003c4628427004e266c2868af2801f000c57188cb113e00dc467841100021f2c034808f110e003c02d801d1336109c013400f86720d54463839702c9000e000800310521ca4000800f004e005401c8025133500560078003006e17ea007c003166a000400c8047000600ac41a8721029e01ac000808f002a02dc046807b0caa016c0d481c7001e00c4107841d0dca022402581a703a20e5421f80a90b5604ca00cc3f506aa000c0228b350002023c00a80b7069e22041fc83f106721034015804b05ae01541cb86e500c200640758071020a16742c681570e421ffc03c81bf0171006659a88290fb601b412f801b00320aca030c0d3091a12241788297096101560018001011e005405b808d00560a0c16b86b30d5a029c2c985dd159e0b0c15082a3140e0a42025c90901d61fda023c9ab084d011601580450096005a022c003084e00de4d580008033052c0a780190b9a1c82015c02b00021fcc075877f120900c601b88e08057000c000882900561ca459a402b800600041058575002a02344148223041a))) (q (q (ReplayFast.packedGroup 5 0x185437a4019800a1a2400bc0cb0ca1005633480030d3609c41e5800500061132009c00301d9001e34e80050d12000c34d800709fe1a342af8699005204f2003c51501cd000e0038691000a1a240268002800f082c2068092800b004c06180050d3a004c2504005800a0c1c00380130d22006434d83fd0d1a15bc34b84cd041603f433a866904da195c2fc8a48800b004c002801509ba005c00a868f112615dc32d80190d36082c28686750d26127450240198a1600560098026800b004c3488005007621dc34b40058026005434585d7000a117401e40158672100a003c0130d22001c34683a9070a005434b8019099a19fc00d850b0d3214740b6867d052615743378283003a007c2018369149e00f200fc9470a26144412e867508521a4a00ec68d0d2a00143458399061d006e0038019002a1a5c256867f00261a4434d856d13a614342f182830d2601bc24e8169048224aa003c01900261a44003869b0ada10041fe80c4800f142c00340198d3a004c34885630ace04ec34d401788021a2a00ac01301861daa009c0130d36005434e80170d1601341f983f7001a1a3c34682ab1126184430b85770bf2166432d80190cfe099c334801b04d21a5a00dc02f099a146c35c86990082064c5a6883f01e203940e780fe8033005c34580150d3a0fcc34788930c22182c1fb868d00321a5c0178373041615cc4eb869901e6015c227853a8033005c34580130d36005434e83f30d1e224c308838707ee1a342a384990b460dec12e8a330a1a19f434985290c1a24aa00bc01507f21a7200ac0150027142c1f086990a221a4c00c86970a5e18dc10580330cea006c34e8013002e1a3c240867f04ea012404d866902b2192c341401b899a050a00cc50b00321a741f9868f04160fe433a868b06020fdc07985008033142c08040178a22142c07980130d320f8434785650d2e18dc105867500661a2c180850080270fbc00a801307e21a2a00ac555024600bc07640138d1a0e14285869901e60dfc28586990a221a4c1cc80490d290006000854480230afc21582fd0946131429183850cb2195c32885e70bda18b412185f90c02042c57a8319067e0e6c0168391073a10cc036816a801b0fcc1fc83f70d1e1a2c34683871126184c30885770be617e432d838d072203cc006800f8a1a1a4a006c49d086a18fc0fd892a80171ce448b81fb12850026349869b0c421a22000c00100120ddc041853f09f900264c180018a7e05741bb83750462002400081630a1a002c0ae84f301ba00bc27682ef0a160034140873a801b05741bb84ed005e0d24279836d001a05cc060898b007d003606e850b04f6) (ReplayFast.packedGroup 3 0x1a7429180070d26001434480110996117c2ef83a700010046348804d001600a4346800d0d3a0ce40028689000e1a4c15780030d361a5400882bf0b86004c000820b077a0eec20e826b09ca13f2009ca8314de258a006c0050d12001c34982af0d22000c006869a8017001434480070d260abc34880030d36003409e40078a1a1a440098653000a1a24001869b0946151c1c382ff000e005400b80190b86097400d83f70d1a145433a86f5135a28cc33e81ed0a520fe4026863b0122120c30880f50bf21a5428682990d3208dc540800b1699006e0018007099a1a5c286837a802f001c001869b000a1a2428a80170b86)) (q (ReplayFast.packedGroup 2 0x3a005c0090002000c34d856308021a72004c00700020014344868b0012143434981fd0c321a3c1fe868c801300040018496800f0004001856c8003000c000800d01d9000600280070006000422780f90011000600286890d22001c349800b00221a2c00083a707e2191c34740118d22002c014868d001a) (ReplayFast.packedGroup 1 0x61a6c0008009000a1a3c1ff8540800b0004005868d0752001c00286890c8e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15612 : (runProg 6 (evenMask 217) (s15612,get4 s15612 0) p15612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h96 h106 h111 h122
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4069 u15 15) u32 32) u79 79) u96 96)
  have u66 := (R (R (R (R Z4070 u15 15) u32 32) u79 79) u96 96)
  have u3 := (R (R (R (R Z4071 u15 15) u32 32) u79 79) u96 96)
  have u67 := (R (R (R (R Z4072 u15 15) u32 32) u79 79) u96 96)
  have u14 := (R (R (R (R (R Z4738 u15 15) u32 32) u78 78) u79 79) u96 96)
  have u42 := (R (R (R (R (R Z4981 u15 15) u32 32) u79 79) u96 96) u106 106)
  have good : Claims4 f s15612 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6888,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1325,(R u111 Z2444 111),Z3719⟩,⟨⟨(R u68 Z373 68),Z7161,(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1552 u78 78) u96 96),(R u53 Z2731 53),(R (R Z4967 u15 15) u79 79)⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z7449 u46 46),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,(R u53 Z1885 53),(R u57 Z2920 57),(R (R Z5343 u32 32) u96 96)⟩,⟨Z1076,Z2081,Z3355,(R (R Z5650 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7005 u46 46),(R u68 Z170 68),(R u68 Z170 68)⟩,(R (R Z1393 u89 89) u123 123),(R u111 Z2489 111),Z3778⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z7305,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,(R u1 Z1672 1),(R u53 Z2760 53),(R (R Z4993 u15 15) u79 79)⟩,⟨⟨Z901,Z7537,Z901,Z901⟩,Z1957,(R u57 Z3010 57),(R (R Z5435 u32 32) u96 96)⟩,⟨Z1125,Z2224,Z3489,Z6719⟩⟩,⟨⟨⟨Z228,Z7069,Z228,Z228⟩,Z1469,Z2634,Z3837⟩,⟨⟨(R u4 Z563 4),Z7360,(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z1787 u3 3),(R u53 Z2818 53),(R (R Z5052 u15 15) u79 79)⟩,⟨⟨(R u4 Z973 4),Z7692,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2004,(R u122 Z3094 122),(R (R Z5594 u32 32) u96 96)⟩,⟨Z1164,(R Z2290 u106 106),Z3569,Z6767⟩⟩,⟨⟨⟨(R u4 Z335 4),Z7118,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u14 Z1506 14),Z2698,Z3882⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z7419 u46 46),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u4 Z1836 4),(R u64 Z2876 64),(R (R Z5209 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),Z7797,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2038,(R u64 Z3266 64),(R (R Z5632 u32 32) u96 96)⟩,⟨Z1224,Z2388,Z3651,(R Z6802 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6923,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1341,(R u111 (R Z2452 u79 79) 111),Z3729⟩,⟨⟨Z387,Z7191,Z387,Z387⟩,Z1568,(R u117 Z2737 117),(R (R (R (R Z4979 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z7470 u46 46),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,(R u117 Z1909 117),(R (R u57 Z2929 57) u58 58),(R (R Z5347 u32 32) u96 96)⟩,⟨Z1104,(R u57 Z2095 57),Z3382,Z5726⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z7048,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,Z1418,(R u57 (R u53 Z2512 53) 57),Z3786⟩,⟨⟨(R Z517 u3 3),(R Z7328 u46 46),(R Z517 u3 3),(R Z517 u3 3)⟩,(R u65 Z1698 65),(R u117 Z2780 117),(R (R Z5001 u15 15) u79 79)⟩,⟨⟨(R Z915 u66 66),Z7600,(R Z915 u66 66),(R Z915 u66 66)⟩,Z1969,(R u57 Z3015 57),(R (R Z5442 u32 32) u96 96)⟩,⟨Z1129,(R u42 Z2243 42),Z3501,Z6733⟩⟩,⟨⟨⟨Z264,Z7076,Z264,Z264⟩,Z1473,(R (R Z2660 u113 113) u123 123),Z3860⟩,⟨⟨(R u68 Z577 68),Z7383,(R u68 Z577 68),(R u68 Z577 68)⟩,(R Z1813 u67 67),(R u53 Z2822 53),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R u4 Z982 4),(R Z7701 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2009,(R u57 (R u53 Z3116 53) 57),(R (R Z5601 u32 32) u96 96)⟩,⟨Z1175,(R Z2294 u106 106),Z3585,Z6774⟩⟩,⟨⟨⟨(R u4 Z345 4),Z7128,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u14 Z1510 14),Z2710,(R (R (R (R Z4908 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u14 Z653 14),Z7428,(R u14 Z653 14),(R u14 Z653 14)⟩,(R u68 Z1851 68),Z2891,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z1023,(R Z7813 u46 46),Z1023,Z1023⟩,Z2059,(R u64 Z3272 64),(R (R Z5636 u32 32) u96 96)⟩,⟨(R Z1233 u96 96),(R Z2398 u78 78),Z3677,(R Z6825 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1358,Z2472,Z3737⟩,⟨⟨(R u65 Z418 65),(R Z7288 u46 46),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1594,(R u117 Z2745 117),(R (R (R (R Z4984 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z7484 u46 46),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1919,(R u122 (R u121 Z2977 121) 122),(R (R Z5351 u32 32) u96 96)⟩,⟨Z1114,(R (R (R u42 Z2161 42) u46 46) u58 58),Z3425,Z5827⟩⟩,⟨⟨⟨(R u65 Z206 65),Z7056,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1435,(R Z2581 u58 58),Z3801⟩,⟨⟨Z546,(R Z7339 u46 46),Z546,Z546⟩,(R (R Z1760 u66 66) u106 106),(R u117 Z2785 117),(R (R Z5027 u15 15) u79 79)⟩,⟨⟨(R Z938 u3 3),(R Z7656 u46 46),(R Z938 u3 3),(R Z938 u3 3)⟩,Z1973,Z3062,(R (R Z5517 u32 32) u96 96)⟩,⟨Z1146,(R u42 Z2256 42),Z3531,Z6738⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z7089,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,Z1487,Z2667,Z3873⟩,⟨⟨(R u68 Z586 68),(R Z7393 u46 46),(R u68 Z586 68),(R u68 Z586 68)⟩,(R Z1817 u67 67),(R u117 Z2836 117),(R (R Z5120 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),(R Z7719 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u111 Z2014 111),(R u122 Z3203 122),(R (R Z5621 u32 32) u96 96)⟩,⟨Z1180,(R Z2320 u46 46),Z3593,Z6781⟩⟩,⟨⟨⟨(R u4 Z352 4),Z7135,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u14 Z1520 14),Z2717,(R (R Z4925 u15 15) u79 79)⟩,⟨⟨(R u14 Z658 14),Z7434,(R u14 Z658 14),(R u14 Z658 14)⟩,(R u68 Z1859 68),Z2898,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),(R Z7838 u46 46),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2068,(R u64 Z3281 64),(R (R Z5641 u32 32) u96 96)⟩,⟨(R u57 Z1248 57),(R u111 Z2429 111),Z3691,(R Z6844 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6966,(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R Z1389 u89 89) u123 123),(R u111 Z2482 111),Z3756⟩,⟨⟨(R u42 (R u14 Z459 14) 42),Z7297,(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,(R (R Z1602 u79 79) u96 96),(R u53 Z2755 53),(R (R (R (R Z4988 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z864,Z7525,Z864,Z864⟩,(R Z1949 u46 46),(R u57 Z3000 57),Z5393⟩,⟨Z1119,(R Z2210 u47 47),Z3458,Z5862⟩⟩,⟨⟨⟨(R u65 Z213 65),Z7063,(R u65 Z213 65),(R u65 Z213 65)⟩,(R Z1443 u96 96),(R u122 Z2601 122),Z3809⟩,⟨⟨(R u4 Z555 4),Z7353,(R u4 Z555 4),(R u4 Z555 4)⟩,(R (R Z1764 u66 66) u106 106),(R u117 Z2789 117),(R (R Z5034 u15 15) u79 79)⟩,⟨⟨(R Z964 u67 67),Z7680,(R Z964 u67 67),(R Z964 u67 67)⟩,Z1977,Z3072,(R (R Z5590 u32 32) u96 96)⟩,⟨Z1158,Z2278,Z3550,Z6746⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z7112,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,(R (R Z1498 u89 89) u125 125),Z2691,Z3877⟩,⟨⟨(R u68 Z592 68),(R Z7407 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u4 Z1827 4),(R u117 Z2846 117),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R Z7744 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2026,(R Z3237 u47 47),(R (R Z5627 u32 32) u96 96)⟩,⟨(R Z1207 u32 32),(R (R Z2346 u105 105) u125 125),Z3613,Z6788⟩⟩,⟨⟨⟨(R u68 Z366 68),(R Z7148 u46 46),(R u68 Z366 68),(R u68 Z366 68)⟩,(R Z1548 u96 96),(R u53 Z2726 53),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨(R u14 Z666 14),Z7444,(R u14 Z666 14),(R u14 Z666 14)⟩,(R u68 Z1864 68),(R Z2907 u128 128),(R (R Z5314 u32 32) u96 96)⟩,⟨(R u117 Z1065 117),Z2077,Z3341,(R (R Z5645 u32 32) u96 96)⟩,⟨Z1302,(R u111 Z2435 111),Z3710,Z6869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6892,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1326,(R u111 (R Z2449 u79 79) 111),Z3721⟩,⟨⟨(R u68 Z377 68),(R Z7163 u46 46),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1553,(R u53 Z2732 53),(R (R Z4972 u15 15) u79 79)⟩,⟨⟨Z758,Z7451,Z758,Z758⟩,(R u117 Z1900 117),(R u57 Z2926 57),(R (R Z5344 u32 32) u96 96)⟩,⟨Z1088,Z2082,Z3357,(R (R Z5651 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7012 u46 46),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1394,Z2493,Z3780⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z7315,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,(R u1 Z1674 1),(R u53 Z2761 53),(R (R Z4995 u15 15) u79 79)⟩,⟨⟨(R Z911 u66 66),(R Z7542 u46 46),(R Z911 u66 66),(R Z911 u66 66)⟩,Z1959,(R u57 Z3011 57),(R (R Z5436 u32 32) u96 96)⟩,⟨Z1126,(R u111 Z2233 111),Z3491,Z6725⟩⟩,⟨⟨⟨(R u14 Z248 14),Z7070,(R u14 Z248 14),(R u14 Z248 14)⟩,Z1470,Z2635,Z3839⟩,⟨⟨(R u4 Z564 4),(R Z7366 u46 46),(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z1790 u3 3),(R u53 Z2819 53),(R (R Z5053 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),(R Z7693 u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u111 Z2005 111),Z3098,(R (R Z5596 u32 32) u96 96)⟩,⟨Z1165,(R Z2291 u106 106),Z3577,Z6768⟩⟩,⟨⟨⟨(R u4 Z339 4),Z7122,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1507,Z2699,Z3883⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z7423,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,(R u4 Z1837 4),(R u64 Z2877 64),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R u68 Z1013 68),(R Z7799 u46 46),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2044,(R u64 Z3267 64),(R (R Z5633 u32 32) u96 96)⟩,⟨(R Z1229 u96 96),(R Z2395 u106 106),Z3671,(R Z6814 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6928 u46 46),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1344,(R u111 (R Z2453 u79 79) 111),Z3732⟩,⟨⟨(R u1 Z389 1),Z7197,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1571,(R u117 Z2740 117),(R (R (R (R Z4980 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z7475 u46 46),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,(R u117 Z1911 117),(R u122 (R u121 Z2973 121) 122),(R (R Z5348 u32 32) u96 96)⟩,⟨Z1105,(R u42 Z2151 42),Z3385,Z5727⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7049 u46 46),(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1419 u32 32),(R u57 (R u53 Z2518 53) 57),Z3787⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z7333,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,Z1712,(R u117 Z2781 117),(R (R Z5009 u15 15) u79 79)⟩,⟨⟨(R Z916 u66 66),(R Z7601 u46 46),(R Z916 u66 66),(R Z916 u66 66)⟩,Z1970,Z3052,(R (R Z5512 u32 32) u96 96)⟩,⟨Z1134,(R u42 Z2245 42),Z3503,Z6735⟩⟩,⟨⟨⟨Z270,Z7077,Z270,Z270⟩,Z1475,(R (R Z2661 u113 113) u123 123),Z3861⟩,⟨⟨(R u68 Z580 68),(R Z7384 u46 46),(R u68 Z580 68),(R u68 Z580 68)⟩,(R Z1814 u67 67),(R u117 Z2833 117),Z5080⟩,⟨⟨(R u4 Z984 4),Z7703,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2010,(R u57 (R u53 Z3122 53) 57),(R (R Z5604 u32 32) u96 96)⟩,⟨Z1176,Z2295,Z3586,(R Z6775 u46 46)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z7131,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u14 Z1517 14),Z2713,(R (R Z4909 u15 15) u79 79)⟩,⟨⟨(R u14 Z654 14),Z7429,(R u14 Z654 14),(R u14 Z654 14)⟩,(R u68 Z1853 68),Z2892,(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),(R Z7823 u46 46),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2062,(R u64 Z3275 64),(R (R Z5637 u32 32) u96 96)⟩,⟨(R Z1234 u96 96),(R (R Z2399 u78 78) u106 106),Z3683,Z6829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6940,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1363,(R u64 Z2473 64),Z3738⟩,⟨⟨(R u65 Z424 65),Z7294,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1597,(R u117 Z2751 117),(R (R (R (R Z4985 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u65 Z840 65),(R Z7508 u46 46),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1924,(R u122 (R u121 Z2979 121) 122),Z5355⟩,⟨Z1116,(R (R (R u42 Z2162 42) u46 46) u58 58),Z3427,Z5831⟩⟩,⟨⟨⟨(R u65 Z207 65),Z7057,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1436,(R Z2582 u58 58),Z3805⟩,⟨⟨(R u4 Z548 4),Z7341,(R u4 Z548 4),(R u4 Z548 4)⟩,(R Z1761 u66 66),(R u117 Z2786 117),(R (R Z5028 u15 15) u79 79)⟩,⟨⟨(R Z942 u3 3),(R Z7663 u46 46),(R Z942 u3 3),(R Z942 u3 3)⟩,Z1974,(R u64 Z3069 64),(R (R Z5518 u32 32) u96 96)⟩,⟨Z1151,Z2267,Z3540,Z6742⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R Z7091 u46 46),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,(R (R Z1495 u89 89) u125 125),Z2668,Z3874⟩,⟨⟨(R u68 Z587 68),Z7399,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1818,(R u117 Z2843 117),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),(R Z7723 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u111 Z2018 111),(R (R Z3208 u125 125) u128 128),(R (R Z5622 u32 32) u96 96)⟩,⟨Z1182,(R u111 Z2323 111),Z3594,Z6782⟩⟩,⟨⟨⟨(R u4 Z353 4),Z7140,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1531,Z2718,(R (R Z4932 u15 15) u79 79)⟩,⟨⟨(R u14 Z660 14),Z7438,(R u14 Z660 14),(R u14 Z660 14)⟩,(R u68 Z1860 68),Z2901,(R (R Z5244 u32 32) u96 96)⟩,⟨⟨(R u117 Z1058 117),(R Z7844 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2070,Z3331,(R (R Z5642 u32 32) u96 96)⟩,⟨Z1288,(R u111 Z2430 111),Z3692,(R Z6852 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z6967 u46 46),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,(R (R Z1390 u89 89) u123 123),(R u111 Z2484 111),Z3763⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z7301,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,(R (R Z1603 u79 79) u96 96),(R u53 Z2756 53),(R (R (R (R Z4989 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨Z882,Z7526,Z882,Z882⟩,(R Z1950 u46 46),(R u57 Z3001 57),(R (R Z5418 u32 32) u96 96)⟩,⟨Z1122,(R Z2212 u47 47),Z3469,(R Z6673 u46 46)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7064 u46 46),(R u65 Z214 65),(R u65 Z214 65)⟩,(R Z1445 u96 96),Z2602,Z3823⟩,⟨⟨(R u4 Z557 4),Z7356,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1765,Z2806,(R (R Z5043 u15 15) u79 79)⟩,⟨⟨(R Z966 u67 67),(R Z7683 u46 46),(R Z966 u67 67),(R Z966 u67 67)⟩,Z1984,(R Z3076 u58 58),(R (R Z5591 u32 32) u96 96)⟩,⟨Z1160,Z2285,Z3563,(R Z6760 u46 46)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z7113,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,(R (R Z1499 u89 89) u125 125),Z2692,Z3878⟩,⟨⟨Z599,Z7411,Z599,Z599⟩,(R u4 Z1828 4),(R u117 Z2847 117),Z5162⟩,⟨⟨(R u68 Z1006 68),Z7754,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2030,(R u111 Z3257 111),(R (R Z5628 u32 32) u96 96)⟩,⟨(R Z1208 u32 32),Z2376,Z3620,(R Z6789 u46 46)⟩⟩,⟨⟨⟨(R u68 Z367 68),(R Z7154 u46 46),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z1549 u78 78) u96 96),(R u53 Z2727 53),(R (R Z4951 u15 15) u79 79)⟩,⟨⟨(R u14 Z669 14),Z7445,(R u14 Z669 14),(R u14 Z669 14)⟩,Z1871,(R Z2909 u128 128),(R (R Z5327 u32 32) u96 96)⟩,⟨(R u117 Z1067 117),Z2078,Z3351,(R (R Z5647 u32 32) u96 96)⟩,⟨Z1305,(R u111 Z2438 111),Z3712,(R Z6870 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6897 u46 46),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u122 Z1330 122),(R u111 (R Z2450 u79 79) 111),Z3725⟩,⟨⟨(R u68 Z378 68),(R Z7168 u46 46),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1564,(R u53 Z2735 53),(R (R Z4975 u15 15) u79 79)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z7457 u46 46),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u117 Z1903 117),(R u57 Z2927 57),(R (R Z5345 u32 32) u96 96)⟩,⟨Z1100,(R u57 (R u42 Z2086 42) 57),Z3359,(R (R Z5652 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z7038,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1398,Z2498,Z3782⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z7316 u46 46),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,(R u65 Z1689 65),(R u53 Z2762 53),(R (R Z4996 u15 15) u79 79)⟩,⟨⟨(R Z913 u66 66),(R Z7562 u46 46),(R Z913 u66 66),(R Z913 u66 66)⟩,Z1965,(R u57 Z3013 57),(R (R Z5439 u32 32) u96 96)⟩,⟨Z1127,(R (R Z2239 u105 105) u123 123),Z3495,(R Z6727 u46 46)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z7071,(R Z251 u2 2),(R Z251 u2 2)⟩,Z1471,Z2639,Z3840⟩,⟨⟨(R u4 Z566 4),(R Z7373 u46 46),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1799,(R u53 Z2820 53),(R (R Z5056 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),Z7695,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2007,(R (R Z3103 u123 123) u128 128),(R (R Z5597 u32 32) u96 96)⟩,⟨Z1169,(R Z2292 u106 106),Z3581,Z6769⟩⟩,⟨⟨⟨(R u4 Z340 4),Z7123,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u14 Z1508 14),Z2703,Z3885⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z7424,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,(R u4 Z1838 4),Z2878,(R (R Z5235 u32 32) u96 96)⟩,⟨⟨(R u68 Z1015 68),(R Z7804 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2052,(R u64 Z3269 64),(R (R Z5634 u32 32) u96 96)⟩,⟨(R Z1230 u96 96),(R (R Z2396 u78 78) u106 106),Z3674,Z6819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6933,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1347,Z2454,Z3733⟩,⟨⟨(R u1 Z398 1),(R Z7198 u46 46),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1590,(R u117 Z2741 117),(R (R (R (R Z4982 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z7477,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R u117 Z1913 117),(R u122 (R u121 Z2974 121) 122),(R (R Z5349 u32 32) u96 96)⟩,⟨Z1110,(R (R (R u42 Z2157 42) u46 46) u58 58),Z3386,Z5731⟩⟩,⟨⟨⟨(R u1 Z187 1),Z7053,(R u1 Z187 1),(R u1 Z187 1)⟩,Z1429,Z2560,Z3789⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z7337,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,(R u42 Z1723 42),(R u117 Z2782 117),(R (R Z5021 u15 15) u79 79)⟩,⟨⟨Z917,Z7625,Z917,Z917⟩,Z1971,(R u64 Z3058 64),(R (R Z5514 u32 32) u96 96)⟩,⟨Z1135,Z2248,Z3505,Z6736⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R Z7078 u46 46),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,Z1476,(R (R Z2665 u113 113) u123 123),Z3866⟩,⟨⟨(R u68 Z581 68),Z7386,(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z1815 u67 67),(R u117 Z2834 117),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u4 Z986 4),(R Z7708 u46 46),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u111 Z2011 111),(R u57 (R u53 Z3123 53) 57),(R (R Z5605 u32 32) u96 96)⟩,⟨Z1177,(R (R Z2316 u46 46) u47 47),Z3589,Z6777⟩⟩,⟨⟨⟨(R u4 Z347 4),Z7132,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1518,Z2714,(R (R Z4918 u15 15) u79 79)⟩,⟨⟨(R u14 Z655 14),(R Z7430 u46 46),(R u14 Z655 14),(R u14 Z655 14)⟩,(R u68 Z1854 68),Z2895,(R (R Z5240 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),(R Z7828 u46 46),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2064,(R u64 Z3276 64),(R (R Z5638 u32 32) u96 96)⟩,⟨(R u57 Z1239 57),(R (R Z2400 u78 78) u106 106),Z3684,(R Z6835 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6941,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1372,(R u64 Z2474 64),Z3739⟩,⟨⟨Z440,Z7295,Z440,Z440⟩,(R (R Z1600 u79 79) u96 96),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R (R Z4986 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u65 Z843 65),Z7516,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1937,(R u122 (R u121 Z2981 121) 122),Z5357⟩,⟨Z1117,Z2189,Z3428,Z5837⟩⟩,⟨⟨⟨(R u65 Z208 65),Z7058,(R u65 Z208 65),(R u65 Z208 65)⟩,(R Z1441 u96 96),(R Z2585 u58 58),Z3806⟩,⟨⟨(R u4 Z551 4),Z7343,(R u4 Z551 4),(R u4 Z551 4)⟩,(R (R Z1762 u66 66) u106 106),(R u117 Z2787 117),(R (R Z5029 u15 15) u79 79)⟩,⟨⟨Z958,(R Z7674 u46 46),Z958,Z958⟩,Z1975,(R u64 Z3070 64),(R (R Z5519 u32 32) u96 96)⟩,⟨Z1156,Z2274,Z3545,Z6743⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z7098,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,(R (R Z1496 u89 89) u125 125),Z2671,Z3875⟩,⟨⟨(R u68 Z589 68),Z7400,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u4 Z1822 4),(R u117 Z2844 117),(R (R Z5123 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z7728 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u111 Z2021 111),Z3211,(R (R Z5623 u32 32) u96 96)⟩,⟨Z1186,(R u111 Z2325 111),Z3595,Z6783⟩⟩,⟨⟨⟨(R u68 Z361 68),(R Z7141 u46 46),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1535,(R u53 Z2722 53),(R (R (R (R Z4939 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u14 Z663 14),Z7439,(R u14 Z663 14),(R u14 Z663 14)⟩,(R u68 Z1862 68),Z2904,(R (R Z5245 u32 32) u96 96)⟩,⟨(R u117 Z1059 117),Z2073,Z3333,(R (R Z5643 u32 32) u96 96)⟩,⟨Z1299,(R u111 Z2432 111),Z3696,(R Z6859 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z6977,(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1391 u89 89) u123 123),(R u111 Z2485 111),Z3775⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z7302,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,(R (R Z1604 u79 79) u96 96),(R u53 Z2758 53),(R (R (R (R Z4990 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R Z885 u2 2),(R Z7527 u46 46),(R Z885 u2 2),(R Z885 u2 2)⟩,Z1952,(R u57 Z3002 57),(R (R Z5432 u32 32) u96 96)⟩,⟨Z1123,(R Z2215 u47 47),Z3471,(R Z6675 u46 46)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z7066,(R u65 Z218 65),(R u65 Z218 65)⟩,(R Z1446 u96 96),(R Z2609 u113 113),Z3830⟩,⟨⟨(R u4 Z560 4),Z7357,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1770,(R u53 Z2809 53),(R (R Z5044 u15 15) u79 79)⟩,⟨⟨(R Z967 u67 67),Z7688,(R Z967 u67 67),(R Z967 u67 67)⟩,(R Z1998 u47 47),(R u122 Z3092 122),(R (R Z5592 u32 32) u96 96)⟩,⟨Z1161,Z2287,Z3566,Z6764⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),(R Z7114 u46 46),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,Z1500,Z2693,Z3880⟩,⟨⟨(R u14 Z609 14),Z7414,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u4 Z1833 4),(R u117 Z2848 117),Z5168⟩,⟨⟨(R u68 Z1008 68),(R Z7759 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2032,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5629 u32 32) u96 96)⟩,⟨Z1212,Z2377,Z3645,Z6791⟩⟩,⟨⟨⟨(R u68 Z371 68),Z7158,(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R Z1550 u78 78) u96 96),(R u53 Z2728 53),(R (R (R (R Z4953 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z7447,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,(R u53 Z1874 53),(R Z2910 u128 128),(R (R Z5340 u32 32) u96 96)⟩,⟨(R u117 Z1069 117),Z2079,Z3352,(R (R Z5648 u32 32) u96 96)⟩,⟨(R Z1311 u58 58),(R u111 Z2439 111),Z3713,(R Z6874 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6919,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1331,(R u111 (R Z2451 u79 79) 111),Z3727⟩,⟨⟨(R u68 Z379 68),(R Z7184 u46 46),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1566,(R u53 Z2736 53),(R (R Z4976 u15 15) u79 79)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z7464 u46 46),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R u117 Z1905 117),(R u57 Z2928 57),(R (R Z5346 u32 32) u96 96)⟩,⟨Z1101,(R u57 (R u42 Z2089 42) 57),Z3373,Z5677⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7042,(R u68 Z173 68),(R u68 Z173 68)⟩,(R Z1415 u32 32),(R Z2506 u128 128),Z3784⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z7323,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R u65 Z1692 65),(R u53 Z2763 53),(R (R Z4998 u15 15) u79 79)⟩,⟨⟨(R Z914 u66 66),(R Z7574 u46 46),(R Z914 u66 66),(R Z914 u66 66)⟩,Z1966,(R u57 Z3014 57),(R (R Z5440 u32 32) u96 96)⟩,⟨Z1128,Z2242,Z3498,Z6732⟩⟩,⟨⟨⟨Z257,Z7072,Z257,Z257⟩,Z1472,Z2649,Z3854⟩,⟨⟨(R u68 Z574 68),(R Z7379 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1808,(R u53 Z2821 53),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨(R u4 Z980 4),Z7700,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u111 Z2008 111),(R u57 (R u53 Z3110 53) 57),(R (R Z5600 u32 32) u96 96)⟩,⟨Z1172,Z2293,Z3582,Z6773⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z7124 u46 46),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1509,Z2709,Z3886⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z7425,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,(R u68 Z1848 68),(R u64 Z2879 64),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),(R Z7808 u46 46),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2056,(R u64 Z3270 64),(R (R Z5635 u32 32) u96 96)⟩,⟨(R Z1232 u96 96),(R (R Z2397 u78 78) u106 106),Z3675,Z6824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6934,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1349,(R u64 Z2471 64),Z3735⟩,⟨⟨(R u65 Z415 65),(R Z7279 u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1592,(R u117 Z2744 117),(R (R (R (R Z4983 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z7479 u46 46),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u117 Z1914 117),(R u122 (R u121 Z2976 121) 122),(R (R Z5350 u32 32) u96 96)⟩,⟨Z1113,(R (R (R u42 Z2159 42) u46 46) u58 58),Z3422,Z5823⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7055,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1430,Z2576,Z3799⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z7338,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,(R u42 Z1729 42),(R u117 Z2783 117),(R (R Z5026 u15 15) u79 79)⟩,⟨⟨Z935,Z7655,Z935,Z935⟩,Z1972,(R u64 Z3059 64),(R (R Z5516 u32 32) u96 96)⟩,⟨Z1137,(R u42 Z2254 42),Z3530,Z6737⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z7080,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,Z1481,Z2666,Z3868⟩,⟨⟨(R u68 Z583 68),(R Z7388 u46 46),(R u68 Z583 68),(R u68 Z583 68)⟩,(R Z1816 u67 67),(R u117 Z2835 117),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R u4 Z987 4),Z7718,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u111 Z2012 111),(R (R Z3183 u46 46) u58 58),(R (R Z5617 u32 32) u96 96)⟩,⟨Z1179,(R (R Z2318 u46 46) u47 47),Z3591,Z6780⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z7133 u46 46),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u14 Z1519 14),Z2716,(R (R (R (R Z4924 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u14 Z657 14),Z7432,(R u14 Z657 14),(R u14 Z657 14)⟩,(R u68 Z1857 68),Z2897,(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),(R Z7833 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2066,(R u64 Z3278 64),(R (R Z5639 u32 32) u96 96)⟩,⟨(R u57 Z1242 57),(R u111 Z2428 111),Z3686,Z6843⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6942 u46 46),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1373,(R u111 Z2481 111),Z3741⟩,⟨⟨(R u42 (R u14 Z453 14) 42),Z7296,(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,(R Z1601 u96 96),(R u53 Z2754 53),(R (R (R (R Z4987 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z7518 u46 46),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1945 u46 46),(R u122 (R Z2998 u106 106) 122),Z5391⟩,⟨Z1118,Z2198,Z3430,Z5855⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7062,(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1442 u96 96),(R u122 Z2600 122),Z3808⟩,⟨⟨(R u4 Z554 4),(R Z7349 u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R Z1763 u66 66) u106 106),(R u117 Z2788 117),(R (R Z5033 u15 15) u79 79)⟩,⟨⟨Z961,(R Z7678 u46 46),Z961,Z961⟩,Z1976,(R u64 Z3071 64),(R (R Z5520 u32 32) u96 96)⟩,⟨Z1157,Z2276,Z3547,(R Z6744 u46 46)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z7108,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,(R Z1497 u125 125),Z2677,Z3876⟩,⟨⟨(R u68 Z590 68),Z7401,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1825 4),(R u117 Z2845 117),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),Z7733,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u111 Z2023 111),(R u64 Z3218 64),(R (R Z5626 u32 32) u96 96)⟩,⟨(R Z1203 u32 32),(R u111 Z2336 111),Z3596,Z6787⟩⟩,⟨⟨⟨(R u68 Z365 68),Z7143,(R u68 Z365 68),(R u68 Z365 68)⟩,(R (R Z1547 u78 78) u96 96),(R u53 Z2725 53),(R (R Z4940 u15 15) u79 79)⟩,⟨⟨(R u14 Z664 14),(R Z7440 u46 46),(R u14 Z664 14),(R u14 Z664 14)⟩,(R u68 Z1863 68),(R Z2906 u128 128),(R (R Z5246 u32 32) u96 96)⟩,⟨(R u117 Z1064 117),Z2076,Z3337,(R (R Z5644 u32 32) u96 96)⟩,⟨Z1300,(R u111 Z2433 111),Z3707,(R Z6865 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R Z6978 u46 46),(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1392 u123 123),(R u111 Z2487 111),Z3776⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R Z7303 u46 46),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,(R u1 Z1663 1),(R u53 Z2759 53),(R (R Z4991 u15 15) u79 79)⟩,⟨⟨(R Z890 u2 2),(R Z7535 u46 46),(R Z890 u2 2),(R Z890 u2 2)⟩,Z1954,(R u57 Z3003 57),(R (R Z5434 u32 32) u96 96)⟩,⟨Z1124,(R u111 Z2222 111),Z3472,Z6716⟩⟩,⟨⟨⟨(R u65 Z219 65),Z7068,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1447,Z2613,Z3833⟩,⟨⟨(R u4 Z561 4),(R Z7358 u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1782,(R u53 Z2817 53),(R (R Z5046 u15 15) u79 79)⟩,⟨⟨(R Z969 u67 67),Z7691,(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z2003 u47 47),(R u122 Z3093 122),(R (R Z5593 u32 32) u96 96)⟩,⟨Z1163,(R Z2289 u106 106),Z3568,Z6766⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),Z7116,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,Z1505,Z2697,Z3881⟩,⟨⟨Z645,Z7418,Z645,Z645⟩,(R u4 Z1834 4),Z2859,(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),(R Z7764 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2033,(R u64 Z3265 64),(R (R Z5631 u32 32) u96 96)⟩,⟨Z1221,Z2382,Z3647,Z6796⟩⟩,⟨⟨⟨(R u68 Z372 68),(R Z7159 u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1551 u78 78),(R u53 Z2729 53),(R (R (R (R Z4966 u15 15) u32 32) u79 79) u96 96)⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z7448,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,(R u53 Z1879 53),(R Z2911 u128 128),(R (R Z5341 u32 32) u96 96)⟩,⟨Z1070,Z2080,Z3353,(R (R Z5649 u32 32) u96 96)⟩,⟨(R Z1313 u58 58),(R u111 Z2441 111),Z3716,(R Z6879 u46 46)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15612 ok15612)
