import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s27984 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440961) (lf 140752387293276) (lf 90117)) (node (lf 1035923583015338118) (lf 131953073193006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140365) (lf 9372081014206750490710) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177957) (lf 7305586274501646270484) (lf 16175177957) (lf 16175177957))) (node (node (lf 1646737) (lf 3506545) (lf 1646737) (lf 1646737)) (node (lf 132503030849681) (lf 131956697071716) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728707) (lf 1044959918186889238) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 936831191234117654) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 95661135872005) (lf 5570256915) (lf 5570256915)) (node (lf 136351858458776) (lf 1116991671687888948) (lf 136351858458776) (lf 136351858458776)) (node (lf 1827035) (lf 1022421581634715708) (lf 1827035) (lf 1827035)) (node (lf 1024123) (lf 855785088431357984) (lf 1024123) (lf 1024123))) (node (node (lf 14698373275) (lf 1035940073541779532) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 1035947767908483126) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 855760901188861964) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293453) (lf 1153024870511509552) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 12482723894) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 9298240003512342544486) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 999880487445200916) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 7527082325669036064814) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 124807320944672) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566565) (lf 891795195497594902) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268876947) (lf 837768495797583924) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150619963546) (lf 9150512901047276126260) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2097374) (lf 1044959920871243838) (lf 2097374) (lf 2097374)) (node (lf 141304224719037) (lf 936853181466918944) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12819030159) (lf 1135020364117164039) (lf 12819030159) (lf 12819030159)) (node (lf 8412634141899923931268) (lf 9298077849736501100602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404873) (lf 6789077437138304417806) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293463) (lf 8560289146082511536176) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3293529) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 846753702403866636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510795824) (lf 8191147083631627206676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961593089371192508422) (lf 12080021509) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702591025317) (lf 9150422825756193669166) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 124805576327204) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147479) (lf 1153018271965249562) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 1144013270325116980) (lf 14429659287) (lf 14429659287)) (node (lf 8523341883) (lf 9150620987438333214772) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 6493893502061884063756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099734106334) (lf 17180622880) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11476983971) (lf 1117012563415990362) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8486484170782192386124) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 8560027918612425900046) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309861) (lf 891813887195267128) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598023) (lf 3359079) (lf 598023) (lf 598023)) (node (lf 105015105872015) (lf 136353267253326) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 140752723230734) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107209818288) (lf 8560181044298291658772) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5435957261) (lf 15301927012) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 8486529190285791756334) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825607806998102042) (lf 1044959919931719728) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466164312) (lf 846767993437601824) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393365) (lf 138546787041287) (lf 12416393365) (lf 12416393365)) (node (lf 4228325425) (lf 981896874993221686) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563297027211302) (lf 7010456379322219577356) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227907) (lf 6936804530807277813808) (lf 3227907) (lf 3227907))) (node (node (lf 1026913085091496068) (lf 1135039056553410672) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 9372026966613175435342) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 1153022669206519822) (lf 1958115) (lf 1958115)) (node (lf 3424565) (lf 8191210156016643063868) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 12080037940) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939107644646129676) (lf 9371981937213971415130) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 1153003977911222292) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379454317793767374980) (lf 3424627) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1080961229026295952) (lf 131956831289446) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 846761398985261082) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 6936768487716607623190) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 918829986595848197) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 7600896326860307644468) (lf 1531963) (lf 1531963)) (node (lf 17114587343) (lf 1022425979681292348) (lf 17114587343) (lf 17114587343)) (node (lf 2072827) (lf 999900278654697504) (lf 2072827) (lf 2072827))) (node (node (lf 12684796045) (lf 1117004866834595916) (lf 12684796045) (lf 12684796045)) (node (lf 1613893) (lf 1117018059967332406) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 8560181039900245147660) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260687) (lf 8191210149419573297200) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 14630469686) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465414) (lf 9372081023002843512934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 7674584206371291693076) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 8855247898978539700270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 15234433056) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 140747555438614) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147957909) (lf 963869285364187188) (lf 12147957909) (lf 12147957909)) (node (lf 4094124085) (lf 9150548929844295155764) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 1022431477910601798) (lf 827491) (lf 827491)) (node (lf 1153060609606910140) (lf 1044939574134423584) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 104463940632718) (lf 981902375571374166) (lf 104463940632718) (lf 104463940632718)) (node (lf 56630687948871) (lf 9371873833230728282170) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 6493947546356924235790) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277083) (lf 846777891189915704) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1613957) (lf 3490139) (lf 1613957) (lf 1613957)) (node (lf 34637904994319) (lf 139650460008506) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 124803965714444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363537) (lf 7674674278363839266836) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13892722831) (lf 12483354682) (lf 13892722831) (lf 13892722831)) (node (lf 9002857885867424759972) (lf 9150503890549486485550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882073) (lf 846767996055027750) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800631) (lf 8191183115727181119514) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910037) (lf 112155286749189) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148527) (lf 9372026952319524274228) (lf 34638576148527) (lf 34638576148527)) (node (lf 134705812644037) (lf 6051198665889813790732) (lf 134705812644037) (lf 134705812644037)) (node (lf 9408965512754617893054) (lf 1153029267752779812) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 1080989262411497477) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 9371981929517390020684) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 6789194530728616263694) (lf 893003) (lf 893003)) (node (lf 3309863) (lf 999900278654959672) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598033) (lf 3228009) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 125358687682646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948557) (lf 846758100450377748) (lf 16174948557) (lf 16174948557)) (node (lf 958563) (lf 81370035191828) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 16107233392) (lf 9731956877) (lf 9731956877)) (node (lf 3825655849) (lf 8855473078959908634670) (lf 3825655849) (lf 3825655849)) (node (lf 1126020317460381850) (lf 1130506872911527992) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 13872496542763149099064) (lf 1044926379994693664) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1270046982567772170) (lf 927843786880041018) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4094107681) (lf 1117004865827602486) (lf 4094107681) (lf 4094107681)) (node (lf 128108608413863) (lf 855760899175350284) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 828759094633889840) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1144050653854679160) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 9298140915524447191126) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 1153029266276384782) (lf 1859787) (lf 1859787)) (node (lf 3408183) (lf 8560181066288524214332) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 117659824472116) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323589) (lf 9372081016405773746266) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211047) (lf 1153006176934510612) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812062219) (lf 3408249) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 136355548954736) (lf 3959857203) (lf 3959857203)) (node (lf 16443285653) (lf 1044959918455324698) (lf 16443285653) (lf 16443285653)) (node (lf 1859795) (lf 7305739397988488773654) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 963865986829303854) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 8855274923874838855732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070927) (lf 138001326506044) (lf 14967070927) (lf 14967070927)) (node (lf 2072701) (lf 936852081955274784) (lf 2072701) (lf 2072701))) (node (node (lf 12617728140) (lf 963883579015348302) (lf 12617728140) (lf 12617728140)) (node (lf 11953940561512800755716) (lf 1117019159478976566) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807456308923179341512744) (lf 6493920524759159963662) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227925) (lf 8560181059691454447664) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 16643981366) (lf 3959775267) (lf 3959775267)) (node (lf 114912858300559) (lf 138001326563388) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 8560036929110215540756) (lf 16040911023) (lf 16040911023))) (node (node (lf 1207006482650996740) (lf 3473791) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 93091568025198314593222676) (lf 963865983540707374) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 127558583386144) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072821) (lf 936833390257373210) (lf 2072821) (lf 2072821))) (node (node (lf 1237015) (lf 1026919677798285317) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 9150566944242804670516) (lf 12685107381) (lf 12685107381)) (node (lf 1876195) (lf 140752723689542) (lf 1876195) (lf 1876195)) (node (lf 14093884496544902529086) (lf 108857557303328) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122058542596238) (lf 1117010364392734806) (lf 122058542596238) (lf 122058542596238)) (node (lf 118211393167559) (lf 9150566947541339553850) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899561) (lf 828740400520101902) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244321) (lf 7305766438277950718008) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169870) (lf 125358016593996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 1022407284896333838) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 7674692292762348781588) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600842263877932630150) (lf 13825064965) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424645268) (lf 9298086850338686091310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900403601495359512) (lf 124805710544934) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114800375) (lf 891797394520850458) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797333) (lf 119855827861558) (lf 2214797333) (lf 2214797333)) (node (lf 12819325103) (lf 918836583665713206) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229124) (lf 7674512144379207122956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249067257) (lf 6936768496512700645414) (lf 17249067257) (lf 17249067257))) (node (node (lf 10773348921001831055364) (lf 1135032459483644004) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047159881) (lf 9298122896727891165262) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 792711605917188110) (lf 909355) (lf 909355)) (node (lf 3408175) (lf 140749837140024) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 1022418280549646358) (lf 16174948497) (lf 16174948497)) (node (lf 974931) (lf 6493947550754970746902) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 16912449541) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136281) (lf 9372062977818008420398) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 1022431476971077688) (lf 1826911) (lf 1826911)) (node (lf 141303956283577) (lf 891809487940616224) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1794203) (lf 1116994971229945914) (lf 1794203) (lf 1794203)) (node (lf 1441185969646010400) (lf 1135020364117164086) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8781695141208057757862) (lf 140746883858444) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211529) (lf 7010609521500759752752) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 98967723868206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 9371972927815693402198) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023323630321834) (lf 1044913185855569934) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391803) (lf 1153035866433257532) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 131953475846196) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027697860) (lf 9372026978707803340900) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735143) (lf 855765297221861396) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 139654620758136) (lf 12148170899) (lf 12148170899)) (node (lf 134154513055892) (lf 138000520839200) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007157) (lf 1153022669743390742) (lf 2007157) (lf 2007157))) (node (node (lf 1243006692703223812) (lf 1135002771930857479) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105016045559963) (lf 9298077846437966217268) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114587351) (lf 140750105632828) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347516) (lf 1044938474622779424) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966546583) (lf 1080977167783411717) (lf 14966546583) (lf 14966546583)) (node (lf 13758963909) (lf 1135043453861691446) (lf 13758963909) (lf 13758963909)) (node (lf 136904835916005) (lf 8559955861018387841038) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162391) (lf 999895880608448560) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 113262180548666) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945487) (lf 124803965255692) (lf 122609573945487) (lf 122609573945487)) (node (lf 1974385) (lf 7305703368091958116372) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 117656804573189) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 1116988373153005614) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 846766896543399972) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007221) (lf 7010555466210603302938) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546404981246148614) (lf 1080962875676033076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 138551150198964) (lf 9150611980239078457396) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 127558583386200) (lf 1876069) (lf 1876069)) (node (lf 141304358953151) (lf 6174736416) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3422871587) (lf 1035947770123173978) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 9298185936127558189114) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063144) (lf 936826793187606542) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178789) (lf 8191210153817619808312) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 139651667968076) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716465226405969936) (lf 1022425976594284558) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419117745) (lf 1153029266679037972) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288473615) (lf 14630469637) (lf 3288473615) (lf 3288473615)) (node (lf 34638307581975) (lf 9150548926545760272430) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278171) (lf 1022418282294476848) (lf 51133398278171) (lf 51133398278171)) (node (lf 17114783959) (lf 891802890870751264) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972959257) (lf 136347495350277) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044462) (lf 1116994970222805046) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 675616912067182604) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 1153022670817132582) (lf 17249050865) (lf 17249050865))) (node (node (lf 99517145063587) (lf 1117019160485757030) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399365) (lf 9298140911126400680014) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 6936804512115580141582) (lf 1958125) (lf 1958125)) (node (lf 3260721) (lf 7305766440476973973564) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1646727) (lf 3408241) (lf 1646727) (lf 1646727)) (node (lf 7583703081) (lf 136354072559706) (lf 7583703081) (lf 7583703081)) (node (lf 5839151123) (lf 1022425977131155478) (lf 5839151123) (lf 5839151123)) (node (lf 111830139851395718072385586) (lf 828744798566613014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (node (lf 136901614280873) (lf 927840484519755828) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825364418639) (lf 1044959920468590648) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153058410315284664) (lf 999895880608120864) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 927853682484691020) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1035945568885194806) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 7010591487311040937996) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326217) (lf 846773492874969136) (lf 3326217) (lf 3326217))) (node (node (lf 783718705347707014) (lf 113261375242286) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8043708269824413548682) (lf 9371981935014948159574) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 5682272796012252938260) (lf 7584194637) (lf 7584194637)) (node (lf 3522875) (lf 140750239793214) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 1153049062854688862) (lf 155653)) (node (lf 1384489) (lf 136351119769646) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 8855464095949909688410) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517101) (lf 7674521155976508391444) (lf 16980517101) (lf 16980517101))) (node (node (lf 1384601) (lf 3539313) (lf 1384601) (lf 1384601)) (node (lf 97318457376912) (lf 136354743648356) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728659) (lf 124804904779802) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 82469277925398) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 95661135872007) (lf 10134659219) (lf 10134659219)) (node (lf 1116994424494424216) (lf 1135006070465806388) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14967038159) (lf 1130507972691607612) (lf 14967038159) (lf 14967038159)) (node (lf 1040507) (lf 891813885987192864) (lf 1040507) (lf 1040507))) (node (node (lf 10403094669) (lf 1080976068271767557) (lf 10403094669) (lf 10403094669)) (node (lf 13624729795) (lf 1117012562409111606) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 8191210129628363997196) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162383) (lf 7674701315354766327856) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 13690830902) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 9372026979807314968678) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 1044916484389994516) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 7600869301964008489006) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106587159) (lf 138001460477984) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566517) (lf 8560181045397803286550) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925139) (lf 918833289090400308) (lf 12147925139) (lf 12147925139)) (node (lf 9224218816401005428890) (lf 9298086853637220974644) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17181688016) (lf 140750239850558) (lf 17181688016) (lf 17181688016)) (node (lf 141304224653501) (lf 104459510726688) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14966513807) (lf 1135020364855738446) (lf 14966513807) (lf 14966513807)) (node (lf 1630279) (lf 8043708259921224646714) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 6936651389728249266190) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326231) (lf 7010609525898806263864) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155205) (lf 3342681) (lf 1155205) (lf 1155205)) (node (lf 26941189349391) (lf 131953878499386) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781587041621250719886) (lf 1022420478901846028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488242360368) (lf 8560081965106489327636) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81605370723237347941498886) (lf 12080701492) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915996881045) (lf 9297996778346138517550) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553853078) (lf 1044959919126413348) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 6936804518712649908250) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 1144013269854748679) (lf 14429642899) (lf 14429642899)) (node (lf 4228309039) (lf 9298194940028278063156) (lf 4228309039) (lf 4228309039)) (node (lf 107598382910851810972958756) (lf 1152999579327774732) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 9445881521099734106302) (lf 1153012775078117412) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013854883) (lf 1135026961925505114) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 8855419052257054507084) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 1153011674090078222) (lf 909421) (lf 909421)) (node (lf 3162407) (lf 8191246182614638837816) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335877) (lf 3408231) (lf 335877) (lf 335877)) (node (lf 131404458746023) (lf 138552290541646) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948559) (lf 140754333843470) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 1153030366190682132) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3288604689) (lf 15435874309) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 8855464071760653877294) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 140754334122032) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 13872496543863466164280) (lf 855775192826560544) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101165338640532) (lf 138547525812278) (lf 101165338640532) (lf 101165338640532)) (node (lf 4228325409) (lf 1026932871938015286) (lf 4228325409) (lf 4228325409)) (node (lf 131407277777095) (lf 792710503452639244) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260675) (lf 7010591507102250238000) (lf 3260675) (lf 3260675))) (node (node (lf 8412526037914533249156) (lf 1144046255204073477) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 9298276019115222040654) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 7010609502809062080526) (lf 2056431) (lf 2056431)) (node (lf 3473717) (lf 8560145037491505184828) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 102266661453876) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 9298239996915272777818) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 693635708623208468) (lf 16980484301) (lf 16980484301))) (node (node (lf 1138699) (lf 3539315) (lf 1138699) (lf 1138699)) (node (lf 131953274978448) (lf 136354877866086) (lf 131953274978448) (lf 131953274978448)) (node (lf 14698569923) (lf 1022420479841370138) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 7010555464011580047382) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 927837185984806917) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399003) (lf 7896044232040197341236) (lf 34638710399003) (lf 34638710399003)) (node (lf 1827023) (lf 936852083230507068) (lf 1827023) (lf 1827023)) (node (lf 2089211) (lf 1044936275599491104) (lf 2089211) (lf 2089211))) (node (node (lf 103364428988556) (lf 1135019265344110668) (lf 103364428988556) (lf 103364428988556)) (node (lf 55530505183301) (lf 1135032458745249846) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 1044912086343942156) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326223) (lf 8560145030894435418160) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 15301640246) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465358) (lf 9298276037806919712880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 8560027921910960783380) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206973497100812292) (lf 3383707) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93091568025198314593337364) (lf 9297969756748374245422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641470487) (lf 15234465824) (lf 52232641470487) (lf 52232641470487)) (node (lf 2040053) (lf 792718200034033690) (lf 2040053) (lf 2040053))) (node (node (lf 1253525) (lf 981883680853491717) (lf 1253525) (lf 1253525)) (node (lf 8389107771) (lf 9298122882434240004148) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 124807858028614) (lf 843875) (lf 843875)) (node (lf 1139548161054703804) (lf 140750239547424) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122056126677134) (lf 1026938369496236037) (lf 122056126677134) (lf 122056126677134)) (node (lf 98530627489893313900199942) (lf 8855401027962940342330) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 1153006176531857422) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293467) (lf 8191201146618365050936) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 113263388508236) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 1044959917515800588) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 8560117993903508357140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11745222795) (lf 13690830853) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 7896134300734210031662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549304248486510664) (lf 1022420480646676518) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 7986798679) (lf 8560117997202043240474) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 112159246352438) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 9298276004821570879540) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705812644005) (lf 6493920523659648335884) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304359002353) (lf 1153030367264423972) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 55528894275619) (lf 1080989263955099748) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286981) (lf 9372026965513663807564) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 6936768483318561112078) (lf 892971) (lf 892971)) (node (lf 3326247) (lf 1044936275599753272) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335897) (lf 3260777) (lf 335897) (lf 335897)) (node (lf 8781505959783715651726) (lf 131955757547606) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 124804502585364) (lf 14027432081) (lf 14027432081)) (node (lf 958547) (lf 1044916484390453268) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 16643981317) (lf 11879456911) (lf 11879456911)) (node (lf 3825655833) (lf 9150620984139798331438) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956382669815962) (lf 855785090914435128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956299961) (lf 828759092217905184) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1269907) (lf 963872583899070522) (lf 1269907) (lf 1269907)) (node (lf 4094042145) (lf 981897974504865846) (lf 4094042145) (lf 4094042145)) (node (lf 135805189808295) (lf 891789696731185164) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 8191183127821809025072) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 1144052852273938437) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698520779) (lf 9371927891819419615318) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 8560181040999756775438) (lf 1859755) (lf 1859755)) (node (lf 3424567) (lf 1153030368875036732) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 119858847760436) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 9298194966416557129828) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 738671705165398036) (lf 8523751535) (lf 8523751535))) (node (node (lf 2885902347) (lf 3424633) (lf 2885902347) (lf 2885902347)) (node (lf 3959873587) (lf 138554572243056) (lf 3959873587) (lf 3959873587)) (node (lf 16376283332) (lf 124805575901216) (lf 16376283332) (lf 16376283332)) (node (lf 1859763) (lf 7674674279463350894614) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 981880385338818606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 9297996781644673400884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587355) (lf 999902478013808700) (lf 17114587355) (lf 17114587355)) (node (lf 68727329235005) (lf 103359999082528) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12617678988) (lf 981897977524863054) (lf 12617678988) (lf 12617678988)) (node (lf 13758931139) (lf 1135033558256894006) (lf 13758931139) (lf 13758931139)) (node (lf 108807751456828358694338600) (lf 6789068429939049660430) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277077) (lf 1153030368069730352) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 16912449590) (lf 3959775243) (lf 3959775243)) (node (lf 122609573945543) (lf 1022395190134030348) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718415) (lf 6789194534027151147028) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731940491) (lf 3506559) (lf 9731940491) (lf 9731940491)) (node (lf 103916265447603) (lf 981880382318624814) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038389123694614) (lf 17181728800) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 1044919782924877850) (lf 16980549813) (lf 16980549813))) (node (node (lf 47832447000599) (lf 1026919680147488820) (lf 47832447000599) (lf 47832447000599)) (node (lf 139100906021045) (lf 9298140896832749518900) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 124808529117264) (lf 1892579) (lf 1892579)) (node (lf 14093884496544902398014) (lf 1044943972181000224) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581216882830) (lf 1135024762902249558) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 127008023044291) (lf 9298140900131284402234) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803273) (lf 846754799298019342) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277089) (lf 7674701319752812838968) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 91277957943850287122137102) (lf 131955086458956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396576851988690042896) (lf 1022418280012775438) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303419314385) (lf 8560136008302017871892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187857) (lf 13825064967) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 9371873826633658515502) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486395928) (lf 1044959919260631078) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16712130791) (lf 792723697592205344) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410069) (lf 125351036895237) (lf 3825410069) (lf 3825410069)) (node (lf 140200551866543) (lf 963872580610506806) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 666609716570521612) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249067249) (lf 8560081975002093977638) (lf 17249067249) (lf 17249067249))) (node (node (lf 88255274414891845003001860) (lf 1144039658134208517) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 8412697195586731589710) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 8191147080333092323342) (lf 811051) (lf 811051)) (node (lf 3457327) (lf 1153043562746331192) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 3288719401) (lf 125358956118106) (lf 3288719401) (lf 3288719401)) (node (lf 8855378520966094717072) (lf 846759199962005526) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974899) (lf 738672804677025814) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 16912449543) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 9372080992216517935150) (lf 8120639541) (lf 8120639541)) (node (lf 52232909938767) (lf 124806918504504) (lf 52232909938767) (lf 52232909938767)) (node (lf 141303956185273) (lf 936845484885409824) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 1135009369739460666) (lf 12550627475) (lf 12550627475)) (node (lf 1441185969645944864) (lf 1144027563506122806) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9076843046387410583718) (lf 6936768482219049484300) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227913) (lf 7231970450385677025328) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 11677384750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 8855473100950141190230) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 140747018534926) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 140750105542716) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 136351522422836) (lf 11879653543) (lf 11879653543)) (node (lf 936861435992506508) (lf 9298276031209849946212) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927759) (lf 891794094777696276) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 139654889193596) (lf 12550824099) (lf 12550824099)) (node (lf 134154513055892) (lf 124806918242336) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389599349) (lf 7010609507207108591638) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836929063844724740) (lf 1135002772669693998) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648923) (lf 9371864822732938641460) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114587343) (lf 140754334220348) (lf 17114587343) (lf 17114587343)) (node (lf 14020088513050675216444) (lf 140750105313312) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12819062927) (lf 1080977169192976462) (lf 12819062927) (lf 12819062927)) (node (lf 125907840344261) (lf 1144050653250650166) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659657) (lf 1153002877996924942) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211543) (lf 1044931877553242160) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3211609) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 117660227125306) (lf 11745452171) (lf 11745452171)) (node (lf 131406606491847) (lf 1022407284762116108) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129454063665) (lf 7674638249566820237332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 131950455947269) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 1135002771930923054) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951430) (lf 1022420480512458788) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 7674638252865355120666) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238889312262) (lf 1116991671687872519) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564735) (lf 9298185932829023305780) (lf 1564735) (lf 1564735)) (node (lf 64328477483045) (lf 140753059471464) (lf 64328477483045) (lf 64328477483045)) (node (lf 141304358887647) (lf 122052099637280) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11208532131) (lf 1080983764853276677) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 9372026955618059157562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 78071231414286) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195173) (lf 8560145035292481929272) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 105015240155279) (lf 119860592590926) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448525) (lf 1022431474152505358) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107210014928) (lf 7674737328758622568468) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5435957263) (lf 14630838362) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 9298122879135705120814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 846773493613166640) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 90165859352608) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155865) (lf 136347495350279) (lf 5973155865) (lf 5973155865)) (node (lf 4228358201) (lf 1135009369000722486) (lf 4228358201) (lf 4228358201)) (node (lf 57731273252903) (lf 6789077436038792790028) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249018097) (lf 7010609516003201613862) (lf 17249018097) (lf 17249018097))) (node (node (lf 125906229436579) (lf 1135033558995271782) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 9298185947122674466894) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 7010591488410552565774) (lf 1941731) (lf 1941731)) (node (lf 3309873) (lf 7674701321951836094524) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646725) (lf 3441009) (lf 1646725) (lf 1646725)) (node (lf 7583703057) (lf 138553095848026) (lf 7583703057) (lf 7583703057)) (node (lf 6107586579) (lf 1022431474689376278) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 846759197344530454) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 17046683655) (lf 1812111379) (lf 1812111379)) (node (lf 136901614280857) (lf 963869282075590708) (lf 136901614280857) (lf 136901614280857)) (node (lf 1576312102422495310) (lf 140749837197368) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 1121531563521933496) (lf 1044931877552914464) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698373275) (lf 963882476215304197) (lf 14698373275) (lf 14698373275)) (node (lf 4765294659) (lf 1080981565829988406) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1153022669072302092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195149) (lf 846773493143404592) (lf 3195149) (lf 3195149))) (node (node (lf 8486285992611741450374) (lf 117659421818926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 9150666042126304673878) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 675621310113693716) (lf 8389501029) (lf 8389501029)) (node (lf 3350935) (lf 936857580050448454) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 2751782949) (lf 138550143057966) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947140) (lf 9371972930014716657754) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177933) (lf 675621313871790100) (lf 16175177933) (lf 16175177933))) (node (node (lf 1646745) (lf 3359091) (lf 1646745) (lf 1646745)) (node (lf 131953275027624) (lf 138553766936676) (lf 131953275027624) (lf 131953275027624)) (node (lf 14698602707) (lf 1022407285701640218) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 1044917583901622294) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 95666571755566) (lf 10403094675) (lf 10403094675)) (node (lf 136351858360472) (lf 1144013269854765108) (lf 136351858360472) (lf 136351858360472)) (node (lf 17114587351) (lf 882808887701962812) (lf 17114587351) (lf 17114587351)) (node (lf 1007707) (lf 936849882931986464) (lf 1007707) (lf 1007707))) (node (node (lf 12684845205) (lf 1080976068271767559) (lf 12684845205) (lf 12684845205)) (node (lf 14161600707) (lf 1135026961187029046) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 1153029266142167052) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211535) (lf 855780692129726512) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3359055) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 13825065014) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784527) (lf 9298276032309361573990) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194343) (lf 140747420729364) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3473789) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 8043591159733843034158) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 124807857881120) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 1044917583902081046) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220755) (lf 927840488345157684) (lf 1220755) (lf 1220755)) (node (lf 9224227823600260169882) (lf 9371873829932193398836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2097360) (lf 140752723623998) (lf 2097360) (lf 2097360)) (node (lf 1153060609606975724) (lf 104459779162144) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14966841495) (lf 1144027563506122757) (lf 14966841495) (lf 14966841495)) (node (lf 47834058006599) (lf 8855364999165921312826) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 1153003977508569102) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162395) (lf 7674692312553558081592) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1220741) (lf 3359067) (lf 1220741) (lf 1220741)) (node (lf 34637904994343) (lf 136351925076026) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 1130507969470382092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312604388730732592) (lf 1153018271562596372) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961593105863934074886) (lf 442373) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 134702322458773) (lf 9371783754641110941742) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 140752723410980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800679) (lf 7010591495007622332442) (lf 8523800679) (lf 8523800679))) (node (node (lf 963853893275631750) (lf 1144013270459334708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341879) (lf 9371981916323250487348) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076771388835266596) (lf 5534689831825006821388) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9445881521099733975230) (lf 6936768495413189017636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013887651) (lf 1144034161180262490) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 8855464088253328293964) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 6936723447322287325198) (lf 893027) (lf 893027)) (node (lf 3211559) (lf 1153030368606601272) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598021) (lf 3424615) (lf 598021) (lf 598021)) (node (lf 7010555477762724118670) (lf 139651802185806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448465) (lf 124804502126612) (lf 14027448465) (lf 14027448465)) (node (lf 9445818463007429755056) (lf 936830092259754004) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5436088337) (lf 15436144742) (lf 5436088337) (lf 5436088337)) (node (lf 3825655861) (lf 9150611976940543574062) (lf 3825655861) (lf 3825655861)) (node (lf 1126021967331868826) (lf 846777891659677752) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872496543863466033208) (lf 891803990382395424) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269787) (lf 139647037456438) (lf 1269787) (lf 1269787)) (node (lf 4228259873) (lf 1035940071326974006) (lf 4228259873) (lf 4228259873)) (node (lf 135805324288199) (lf 828739301008474124) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293443) (lf 7674674293757002055728) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682161262724) (lf 1144046255808168048) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107553867) (lf 9372081009808703979598) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 1153024868229808142) (lf 1958091) (lf 1958091)) (node (lf 3522869) (lf 1153025970828460092) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 112162266251316) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 9372026973210245202010) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399366860) (lf 6493947549655459119124) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 138553901154406) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1022431474957811738) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 1153018271696814102) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 927837185984806919) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 8043618184630142189620) (lf 32439015923739) (lf 32439015923739)) (node (lf 2089183) (lf 103360737509436) (lf 2089183) (lf 2089183)) (node (lf 2056411) (lf 140749836845088) (lf 2056411) (lf 2056411))) (node (node (lf 10335977612) (lf 1144026463994478597) (lf 10335977612) (lf 10335977612)) (node (lf 11953832472922519257092) (lf 1144039658134208566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642313) (lf 5534689832924518449166) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 1153025970023153712) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 15435874358) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 9372081028500401651824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 1153011674492731412) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 3408255) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568007182266614972436) (lf 837765192095285294) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232641372183) (lf 124809468690464) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114357) (lf 828746997589868570) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147957909) (lf 981883680853491719) (lf 12147957909) (lf 12147957909)) (node (lf 68723570860085) (lf 9371909858729212428340) (lf 68723570860085) (lf 68723570860085)) (node (lf 811075) (lf 1022439174492110918) (lf 811075) (lf 811075)) (node (lf 2089087) (lf 140750642249760) (lf 2089087) (lf 2089087))) (node (node (lf 122058542629014) (lf 1035945571099918422) (lf 122058542629014) (lf 122058542629014)) (node (lf 98531217785703672605851654) (lf 9150548933142830039098) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 738668406630514702) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178785) (lf 8560136028093227171896) (lf 3178785) (lf 3178785)))) (node (node (node (lf 122887) (lf 3277149) (lf 122887) (lf 122887)) (node (lf 34637770711055) (lf 117661435084876) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434573) (lf 1022399588314824718) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856721) (lf 1153022669609173012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892706443) (lf 13690830855) (lf 13892706443) (lf 13892706443)) (node (lf 9002839869819446395028) (lf 8043708253324154880046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854838808) (lf 1022421580158320678) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 7986798647) (lf 1153022670011826202) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410071) (lf 113254932594693) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705583) (lf 9372062981116543303732) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 6789068428839538032652) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249067261) (lf 1153049058962374692) (lf 17249067261) (lf 17249067261))) (node (node (lf 55528894308389) (lf 1117018059967332359) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352521) (lf 9372081008709192351820) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 7010555459613533536270) (lf 909411) (lf 909411)) (node (lf 3260715) (lf 140749837107256) (lf 3260715) (lf 3260715)))) (node (node (node (lf 598041) (lf 3309929) (lf 598041) (lf 598041)) (node (lf 8781505959783715618958) (lf 136353804124246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 124804636344342) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 140747421188116) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 16643981319) (lf 14026940559) (lf 14026940559)) (node (lf 8120639543) (lf 9298194936729743179822) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605901) (lf 1022421581366280248) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775456441) (lf 846773490995822624) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269899) (lf 981886982408585274) (lf 1269899) (lf 1269899)) (node (lf 3825606689) (lf 1080977167783411766) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394310) (lf 76971719786508) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3383707) (lf 8560118009296671146032) (lf 3383707) (lf 3383707))) (node (node (lf 56628540203047) (lf 1144052852273938439) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 8486529212276024311894) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 1153030365788028942) (lf 2056363) (lf 2056363)) (node (lf 3473719) (lf 936852082492309564) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 125356405981236) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 9371981942711529554020) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 792714901499150356) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 139654083887216) (lf 12550840499) (lf 12550840499)) (node (lf 14094467220) (lf 124805710135328) (lf 14094467220) (lf 14094467220)) (node (lf 1728691) (lf 828744800714293270) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 1116988374160179246) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 9371783757939645825076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699579599) (lf 1044938474623098940) (lf 140202699579599) (lf 140202699579599)) (node (lf 68726792364093) (lf 103360267517984) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10403111055) (lf 1026933973798649934) (lf 10403111055) (lf 10403111055)) (node (lf 125907840311491) (lf 1144040757645852726) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205487591464) (lf 666610816082149390) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293461) (lf 1153035865627951152) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 10994520702000933650442) (lf 17046683702) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405666967751) (lf 1022399588180606988) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718383) (lf 6936768486617095995412) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740197) (lf 1035923578652377134) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1022408385884373028) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007269) (lf 6789194537325686030362) (lf 2007269) (lf 2007269))) (node (node (lf 10256632912558071889926) (lf 1035926879402246196) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16980091067) (lf 8486529193584326639668) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 1044959922079203408) (lf 1859779) (lf 1859779)) (node (lf 14093884496544365527102) (lf 114355115524128) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 158331889188880) (lf 1144031961552699397) (lf 158331889188880) (lf 158331889188880)) (node (lf 127008023109831) (lf 9371927876426256826426) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 855761998686978062) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293473) (lf 855785090176237624) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 136353133035596) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 846754801915494414) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419314353) (lf 1153024868632461332) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1140973581) (lf 13825531982) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930775) (lf 8043744282121173909550) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 140752723427366) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 846766893925957664) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893717) (lf 125353386082358) (lf 5972893717) (lf 5972893717)) (node (lf 17114325179) (lf 981886979388424246) (lf 17114325179) (lf 17114325179)) (node (lf 9003056068993060733092) (lf 8559955859918876213260) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304224751857) (lf 1153018272770555942) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10773348927598900822020) (lf 1144039658738401380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027399367) (lf 8486484171881704013902) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 8560081961807954444302) (lf 614443) (lf 614443)) (node (lf 3211569) (lf 1153049060304551992) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1253511) (lf 3285391) (lf 1253511) (lf 1253511)) (node (lf 3288719377) (lf 126458467762266) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 1022420479572934678) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 747680004065984534) (lf 811059) (lf 811059))) (node (node (lf 936845489248256140) (lf 16912539772) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8120639529) (lf 837768490630168628) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 124806918537272) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153058410315284712) (lf 96762929217568) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 1144016568994218042) (lf 14698111123) (lf 14698111123)) (node (lf 1441185969377509408) (lf 981902372551442486) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9076870067985174806694) (lf 7010555458514021908492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260681) (lf 7305757426680649449520) (lf 3260681) (lf 3260681))) (node (node (lf 127005338443943) (lf 102266258800686) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504387) (lf 9150621006130030886998) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 140747018567694) (lf 7584194661) (lf 7584194661)) (node (lf 3473723) (lf 140750105575484) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 138550545711156) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697804) (lf 9372063007504822370404) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449927727) (lf 936830091722489876) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 810743594062610478) (lf 12550824083) (lf 12550824083)) (node (lf 16376168596) (lf 103360737280032) (lf 16376168596) (lf 16376168596)) (node (lf 8121131109) (lf 7674692293861860409366) (lf 8121131109) (lf 8121131109))) (node (node (lf 1243022085866012676) (lf 1144009971924451374) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9224227824150620029098) (lf 8043708256622689763380) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248805073) (lf 1022425979815510078) (lf 17248805073) (lf 17248805073)) (node (lf 14020088513050138345532) (lf 882809985133166624) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14966546575) (lf 1080977169327194190) (lf 14966546575) (lf 14966546575)) (node (lf 15369576645) (lf 1144052852273938486) (lf 15369576645) (lf 15369576645)) (node (lf 128108608659625) (lf 675618011578810382) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227927) (lf 140749300236336) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3227993) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 119859250413626) (lf 12550758563) (lf 12550758563)) (node (lf 122609439662223) (lf 1022413881831981068) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992464) (lf 792714904183635988) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43433863553039) (lf 138547525812229) (lf 43433863553039) (lf 43433863553039)) (node (lf 103916265447573) (lf 1144009971319881774) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917328870719638) (lf 1022425978070679588) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523817079) (lf 792718202718519322) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893331) (lf 1135006071204577332) (lf 10268893331) (lf 10268893331)) (node (lf 4228341815) (lf 9371972909123995729972) (lf 4228341815) (lf 4228341815)) (node (lf 57731139018789) (lf 5460875833932270125068) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358887615) (lf 127550328864800) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11476967587) (lf 1080983764853276679) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 9298276008120105762874) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150634525732254580904) (lf 1044913185855111182) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227941) (lf 1153025970560024632) (lf 3227941) (lf 3227941)))) (node (node (node (lf 139271) (lf 3457381) (lf 139271) (lf 139271)) (node (lf 131403519221903) (lf 125358150811726) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595533) (lf 124804099932174) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107210014896) (lf 891794095985967124) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731789) (lf 15301640197) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 9150566940944269787182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 1022420481317765168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 1044925280483049504) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 136348502523958) (lf 10268893333) (lf 10268893333)) (node (lf 4228358193) (lf 1144016568389681206) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563847118798918) (lf 7305586270103599759372) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 1157564759124410608) (lf 8560181054193896308774) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 125906229469349) (lf 1144040758115811430) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638077641) (lf 9298194954321929224270) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 7674674275065304383502) (lf 1941707) (lf 1941707)) (node (lf 3375413) (lf 855787289199493180) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253521) (lf 3457393) (lf 1253521) (lf 1253521)) (node (lf 11216124826914795094032) (lf 139652607492186) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761491) (lf 124804636803094) (lf 1761491) (lf 1761491)) (node (lf 2056437) (lf 855766396733489174) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 17046757502) (lf 1812127763) (lf 1812127763)) (node (lf 101716906541208) (lf 981883680853508148) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967070935) (lf 140752723574840) (lf 14967070935) (lf 14967070935)) (node (lf 1153058410315186360) (lf 140749299908640) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627475) (lf 981896878013235276) (lf 12550627475) (lf 12550627475)) (node (lf 5570601027) (lf 1117010363385823286) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642343) (lf 7010609501709550452748) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 8191201142220318539824) (lf 3244301) (lf 3244301))) (node (node (lf 1035920284480454790) (lf 119858445107246) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132727140421) (lf 9298239994716249522262) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693645) (lf 6051207677487115059220) (lf 7315693645) (lf 7315693645)) (node (lf 3375425) (lf 140750776664134) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 139649654702126) (lf 3288670247) (lf 3288670247)) (node (lf 100344827885064449117683724) (lf 9298194960918998990938) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484325) (lf 8559964871516177481748) (lf 16980484325) (lf 16980484325))) (node (node (lf 1646761) (lf 3391859) (lf 1646761) (lf 1646761)) (node (lf 131953275027600) (lf 139653278580836) (lf 131953275027600) (lf 131953275027600)) (node (lf 14430134467) (lf 1022418280818081818) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 7305658333195195957270) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 837765197262700590) (lf 12013707411) (lf 12013707411)) (node (lf 1116994424494424216) (lf 7527109350565335220276) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1827031) (lf 891816086956720188) (lf 1827031) (lf 1827031)) (node (lf 1007675) (lf 101160975794208) (lf 1007675) (lf 1007675))) (node (node (lf 12684845197) (lf 1080976069815566412) (lf 12684845197) (lf 12684845197)) (node (lf 8338874188302428700867) (lf 1144034160575987766) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 891789697939456012) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244303) (lf 855780692398161968) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 14362001462) (lf 12416589993) (lf 12416589993)) (node (lf 52232104501263) (lf 9372063008604333998182) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114734831) (lf 6493992585651732906004) (lf 17114734831) (lf 17114734831))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 8412526041208705155118) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 124808529051680) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980582645) (lf 140747555405846) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147925139) (lf 963869282075574277) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 8855401024664405458996) (lf 1548349) (lf 1548349)) (node (lf 1859683) (lf 140752723673156) (lf 1859683) (lf 1859683)) (node (lf 1153060609606975676) (lf 999903577189629984) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14966841487) (lf 1144027564110495822) (lf 14966841487) (lf 14966841487)) (node (lf 56630151028807) (lf 9298086856935755857978) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835915945) (lf 693632410088325134) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195163) (lf 846777890921480248) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1351813) (lf 3391835) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 138550948364346) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 1022425976460066828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 7010591491709087449108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239183) (lf 1105974) (lf 11745239183) (lf 11745239183)) (node (lf 6936804533563976614036) (lf 8855355985369596788782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882121) (lf 1022418281623388198) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800663) (lf 7674674281662374150170) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 102263641554998) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 9150666023434607001652) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132933) (lf 666609712812425228) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881521099197104318) (lf 7010609514903689986084) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8338730055520019054755) (lf 1035953267681312868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 8855473095452583051340) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 1153012773601722382) (lf 1007725) (lf 1007725)) (node (lf 3227943) (lf 1153035866164822072) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335889) (lf 3457383) (lf 335889) (lf 335889)) (node (lf 8781505959783715651750) (lf 119861129461846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 1022407285298987028) (lf 14027432137) (lf 14027432137)) (node (lf 974965) (lf 8560226080294565445652) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 16107044869) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136309) (lf 9298185929530488422446) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331803290) (lf 1022420481854636088) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 13872496543862660726840) (lf 91265370996768) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 50031738707987) (lf 918836587625283642) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094107697) (lf 1080976068271767606) (lf 4094107697) (lf 4094107697)) (node (lf 135805324288167) (lf 846753699786391564) (lf 135805324288167) (lf 135805324288167)) (node (lf 3416479) (lf 828759094365454384) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682362613892) (lf 1135043454599921784) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893214411) (lf 8855419057754612645974) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 1153025967741452302) (lf 1958059) (lf 1958059)) (node (lf 3359031) (lf 1153029269363392572) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3260741) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 113261777895476) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 9298276025712291807322) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 8559982885914686996500) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 3375481) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 139653412798566) (lf 3691421747) (lf 3691421747)) (node (lf 14161584277) (lf 124804905238554) (lf 14161584277) (lf 14161584277)) (node (lf 2056403) (lf 6936804516513626652694) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 927837189810274350) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 8412553066105004310580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612367) (lf 124807186939964) (lf 140202699612367) (lf 140202699612367)) (node (lf 2056379) (lf 855787287454646304) (lf 2056379) (lf 2056379))) (node (node (lf 12617728148) (lf 1144026464598868044) (lf 12617728148) (lf 12617728148)) (node (lf 11953940559313576148996) (lf 1080990361923141686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 6051198666989325418510) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195157) (lf 1153029268558086192) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 16107044918) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300615) (lf 9372081032898448162936) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 6494001592850987663380) (lf 16040911055) (lf 16040911055))) (node (node (lf 1207006482449645572) (lf 3441023) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93091568025196665124454420) (lf 918829986595913774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 138003608223776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 855768595756744730) (lf 16980549861) (lf 16980549861))) (node (node (lf 1482901) (lf 981883683873701940) (lf 1482901) (lf 1482901)) (node (lf 8389107765) (lf 8855419039062914973748) (lf 8389107765) (lf 8389107765)) (node (lf 811043) (lf 1044959921408114758) (lf 811043) (lf 811043)) (node (lf 14093884496544902529118) (lf 936857579513495584) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122058542629006) (lf 1080981567373705302) (lf 122058542629006) (lf 122058542629006)) (node (lf 98531217821732469624815622) (lf 9298122885732774887482) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 792711602964267022) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211553) (lf 1153024871048380472) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3342685) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 119860458373196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 124804099473422) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347153) (lf 7010609506107596963860) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892968591) (lf 13691314252) (lf 13892968591) (lf 13892968591)) (node (lf 9002857884217955877012) (lf 8486430111093989425198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549304248486510616) (lf 1022425978204897318) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 7986667575) (lf 1153024869035114522) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893719) (lf 113258757996598) (lf 5972893719) (lf 5972893719)) (node (lf 69823216672815) (lf 9372080995515052818484) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307497435301) (lf 7305577262904345001996) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304358969585) (lf 6789194543922755797030) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10773132748219717271556) (lf 1117018060974129252) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047094345) (lf 8855401038958056620110) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 7674638246268285353998) (lf 909387) (lf 909387)) (node (lf 3309867) (lf 999900278654992440) (lf 3309867) (lf 3309867)))) (node (node (node (lf 598057) (lf 3359083) (lf 598057) (lf 598057)) (node (lf 8781505959233624260750) (lf 138552827412566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948553) (lf 1022408384944848918) (lf 16174948553) (lf 16174948553)) (node (lf 974947) (lf 1044916484390486036) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 66524279136297) (lf 9298276001523035996206) (lf 66524279136297) (lf 66524279136297)) (node (lf 191323345494092) (lf 1022425979412856888) (lf 191323345494092) (lf 191323345494092)) (node (lf 141303956283625) (lf 855780690384781344) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1532059) (lf 1080966174210916410) (lf 1532059) (lf 1532059)) (node (lf 1441185969646010416) (lf 1117005965339246646) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870068535266394278) (lf 1044912086343483404) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178761) (lf 1153022671488221232) (lf 3178761) (lf 3178761))) (node (node (lf 88858040197222780681601030) (lf 1144052852877934716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 9150611998930776129622) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 1153035863346249742) (lf 1663147) (lf 1663147)) (node (lf 3359035) (lf 8560226102284798001212) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 126455917625396) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 9298240002412830916708) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 828743699054985236) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 3473785) (lf 10403029131) (lf 10403029131)) (node (lf 12148170915) (lf 138555109113976) (lf 12148170915) (lf 12148170915)) (node (lf 16376283284) (lf 124806381305888) (lf 16376283284) (lf 16376283284)) (node (lf 9224480056518695862450) (lf 8560117995003019984918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836929063844724740) (lf 1135002771930857477) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105016045559987) (lf 8855355988668131672116) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967038159) (lf 1044959920737026108) (lf 14967038159) (lf 14967038159)) (node (lf 14020088513050675347548) (lf 999902477677985824) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12819062935) (lf 1035941173053407310) (lf 12819062935) (lf 12819062935)) (node (lf 15369543875) (lf 1144046255204073526) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404901) (lf 8191020979543525720078) (lf 132506789404901) (lf 132506789404901)) (node (lf 3326229) (lf 96763197980720) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 112162668904506) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 1022401787203895308) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 7010555462912068419604) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758505101) (lf 112159246352389) (lf 13758505101) (lf 13758505101)) (node (lf 101716973740181) (lf 1080959575597170734) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 1022418281489170468) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 6936768489915630878746) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777027746147745798) (lf 1080962874132037637) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091061) (lf 8855464075059188760628) (lf 16980091061) (lf 16980091061)) (node (lf 1859747) (lf 124809468690520) (lf 1859747) (lf 1859747)) (node (lf 115457101795695841518534718) (lf 1044949469739221024) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 1144031962157006934) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 8855464078357723643962) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 891790796242812942) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326241) (lf 855785090444673080) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 138552156323916) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226540187664) (lf 1022420479036063758) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132506789224625) (lf 7305766418486741418004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731791) (lf 14362402902) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 8855401021365870575662) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189211) (lf 828759095103651888) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783975) (lf 855774093314916384) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825475609) (lf 131950455947318) (lf 3825475609) (lf 3825475609)) (node (lf 17114325167) (lf 1080966172666970166) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 1153002877862707212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249050873) (lf 8560118003799113007142) (lf 17249050873) (lf 17249050873))) (node (node (lf 10773348927599102173188) (lf 1080990363466727526) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15638012103) (lf 8855419053356566134862) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1153018271159943182) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244337) (lf 7231979464182001549372) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384583) (lf 3375473) (lf 1384583) (lf 1384583)) (node (lf 7583703087) (lf 131956025983066) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 1022421579084578838) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 792716001010778134) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 17046683653) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 918833285130797108) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451407) (lf 999900278990553144) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445854497302812360888) (lf 96763197653024) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 927853678659469317) (lf 12550627467) (lf 12550627467)) (node (lf 1441184869865881632) (lf 1026938369496236086) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1908841) (lf 1153018271025725452) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 7674692308155511570480) (lf 3293449) (lf 3293449))) (node (node (lf 127005338427555) (lf 112161863598126) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698504331) (lf 9298194958719975735382) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 1153049057485979662) (lf 8389533805) (lf 8389533805)) (node (lf 3506491) (lf 1153043563014766652) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 139650057355316) (lf 15637749927) (lf 15637749927)) (node (lf 1062963875027648652) (lf 9372081021903331885156) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735119) (lf 81369766297620) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 837768498751226002) (lf 6862999539014284247086) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761367) (lf 124807186710560) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 1153024868766679062) (lf 8121131061) (lf 8121131061))) (node (node (lf 1243022086067363844) (lf 98965106638900) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 9224227824150620029082) (lf 8855364995867386429492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1818832) (lf 138001460723774) (lf 1818832) (lf 1818832)) (node (lf 114852565098911132447113276) (lf 891817184522125344) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14966841499) (lf 1117005966346223694) (lf 14966841499) (lf 14966841499)) (node (lf 15369609413) (lf 8855355991966666555450) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803303) (lf 6493929531958414721038) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277079) (lf 140749300269104) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3277145) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 125356808634426) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 1022418279878557708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992432) (lf 792714904452071444) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961448974183116652550) (lf 11678048302) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973625493) (lf 7896044228741662457902) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1022431475628900388) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147495) (lf 8560081968405024210970) (lf 8121147495) (lf 8121147495))) (node (node (lf 118207768879251) (lf 1144013269854748677) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341807) (lf 8855473082258443518004) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 639588115048153100) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358756543) (lf 17180590112) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12013838499) (lf 1080983766396960858) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 9372080998813587701818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579047833768) (lf 140747018076174) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260709) (lf 1153029269094957112) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204807) (lf 3506533) (lf 204807) (lf 204807)) (node (lf 96218744414351) (lf 131955220676686) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858316945) (lf 1044959917650018318) (lf 114912858316945) (lf 114912858316945)) (node (lf 8892402629997261095088) (lf 8191246162823429537812) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288473613) (lf 15301910628) (lf 3288473613) (lf 3288473613)) (node (lf 93696104703966975552176150) (lf 9298140893534214635566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584816600607743361050) (lf 1130506872374657072) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66527500640313) (lf 792724797103849504) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393367) (lf 138546787041285) (lf 12416393367) (lf 12416393367)) (node (lf 4228358177) (lf 927853678659469366) (lf 4228358177) (lf 4228358177)) (node (lf 108203214782563847118798886) (lf 8559964867118130970636) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162371) (lf 1044926379995103270) (lf 3162371) (lf 3162371))) (node (node (lf 810740302977712260) (lf 1144040758250029158) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 9298239990318203011150) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 8560117990604973473806) (lf 1941675) (lf 1941675)) (node (lf 3391797) (lf 855787289467928636) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1384593) (lf 3482023) (lf 1384593) (lf 1384593)) (node (lf 132503030849705) (lf 126459138850916) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794259) (lf 1022439171270885398) (lf 1794259) (lf 1794259)) (node (lf 2007267) (lf 891795194289324054) (lf 2007267) (lf 2007267))) (node (node (lf 5570224147) (lf 810743599498428462) (lf 5570224147) (lf 5570224147)) (node (lf 136351858458792) (lf 1080962874132054068) (lf 136351858458792) (lf 136351858458792)) (node (lf 14967070927) (lf 855787289937690684) (lf 14967070927) (lf 14967070927)) (node (lf 1153058410180968632) (lf 846777889042399264) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550627467) (lf 1026932871938015237) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 1135024762163740726) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243913) (lf 1153024868095590412) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260685) (lf 8560136023695180660784) (lf 3260685) (lf 3260685))) (node (node (lf 1035923583082487942) (lf 125356003328046) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388872717) (lf 9372026971011221946454) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 6493929535256949604372) (lf 8389501005) (lf 8389501005)) (node (lf 3408193) (lf 17180622936) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p27984 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c6483e87ee905321fc414516189ea1cba8afc8a70ed60dba85bc701216e1c628aec2910551456e14f8696a2b301140248494a2af0a3c17282daa2ab1f4c3fa4cd3840a334a898c071226202c28a9c6250add454681f87fc90cb18a4231865a8aa314c42a8482790ca225441345518d5216a42a8485d90fe21723c1c04d11321e0c060514f8c3215723b9c88d0ee601c28a6c835036a1fec3db514b88ae44268848070a22b01c488a81cea2931a842fd8529059a0b2c0e483270a821c648a3c85b112a228a8a2c08d009a03048a1c783113245063d681b4a27f057c04441fb84ae07ea89ec8390f3322643cc48879142221c33c513b884612a44c847758eea01c2808c1b520221e7289cd135023244de41d878f91361e3a89ac3cb09a544ce03880ab226344643b8506f81f204da3bdd06f0ef544be2388088a237446c5df83471585446e1a0911aa25b0cf45ce512b85220a4c581512985ba22bc3f5c8950fd5449e3528889912a222433c47df91421f7a41ec88d107944960268091036a02fc3d6912391321e0a890c4d3036a447e41e9011911a1ec25f4d11f20222fa288fc4f509f22f6288ec341068a2d6a88dc33f15e520be417911991361dea88bc07103a244563dd8770a227219c3f1467d8d1e19f424b47758eea046443a8792a2230f1c887c4d320ef01c483b883ea21344243b9510d879a05642698459221720f4884c88d1061441e02a826e8f7b22343de5105a02e0dba808c4f717a112763849010892b1254340849ca2070e141bf8492a2030a7414d83e8a1631c2c31a90b0a1ff1c1c1a590baa1071c248414837912a20da87ec47f09c51fe640387f8a1f71fb4433c87f10cd421e383834b210d22a61da856c8fdf22a43f787318e061cc4339830ea1f340fc44e50f78e0e0cf4843482591562092844c52b211143d636286190e5d43ce2f4869109d143c61d4855ca1df1a0c14d849321db0e4c01c50eb844e0c1a874c45d0885439e1ed8088a0170fac80550a78e1e4024191900d05360a7485350e582d21eb43d2c8990f49438e3d990e1a0ee01c2804c70f0bde08f411f9008896311dc25850df8e1e0d4c3a350dd8ad216f286dc6050cb521ce309872e8baf21cc2eb50d98c4e1d0286bc62b04cd435636c8740a14b1c043638732913f1c3c34a829b053a429427547678ece227a869c44d0c81434611c85f0a19f1c3c11c83530c6a1d243458324a19b033c22250cb873e1062864c7110eb9431e225851ea18b1a0c34a8496908b22ac42247358e061cd2861c6b10e4d430630f8734a0671c3c81950bf8c4e1d1a85ec89f11421ffa85dc6c90e65130e240848300710a1e38783550e910a16143807f050912f62618689097942e631087030d920d3c39843ef87e60fbc01c50b7a11a42d638186c50c321cc22b0c52b0ac142ce299862f076a1b6c2ba50b186a61d0a437c21f0432154a424c5330a6e07ea3b6c76d10de175a3b4c769109142be2ff84ed215b13dc38190ab0e2e22743b68845115240ba855c4f707ca187c38186670cd61cbc81d84daa153228442350a787ee42961fa803887d30fb41f48038a1471cbc81dd03b108d428684588aea13f14d429b8038a13b1b1c27c872e904321fc410509b8896111284cc89f114221e284bd01510ed425623e84c0a127184c848c7030e61423e067823906a209aa846d07d1151422e44a886486030c042eb508987521582843c293061d1cbe381872ea10b112c31e50838d621c92840c409115222ac40e507f908a41f6455889ca0f71c0c39b907b04a51f4e43f87d2a0f71f4c43f88b0a0f307e431881fca0ef21d43ba507586fe0ee2168c047043206ec0f142c7858e1a0c168507380b2086c12b81f8a0e31e3c837c89b0f5d41b624284e4821304240838696a0d70a5418e506987aa10d42395067a0ce3cf41e78f34a0cf0f441e68f36a0cb01140b08088a0c715a41eb9054a0c306ec0f0505f8d720b2a82ec05b07060f9c1db505b840e0854774505580b24152769c21504223b4a82cc0130002073a82bc059043a022282ac1fd006e0eea829c05b07ae0222828c30505fa1ab4167504f87ba1bcc32985be8f77226c3dd402380b2008a826c21900b206ec0fe402383fa008c04448139132204a825c467011141262868520a08f0f740445045913a1db43f78885061e174c33c50438b8a172c33c830f111222543f9502b88fe1c3427f902aa08318dc224503f91561fba81ec70305261b2418a90270e6140ee3b388aca00f401c27543ff9fae35f41ff8fdaa0730b941b85037852a0b3a395c7090e5540d62988550a0670c7c19086830bbe1caa818c12f031d40be381861f07ca1cbc33884da900b22d41b9876b8ed62012816c71d0b960c3a815c3f109c540a6298839f0aad408e38190288fe31c0c811876d113a407c3f88767115a40a639987350cce170c38c501f862219b480f5027915a409645087f0a0471c0c3f788a9062219cc399502185220c3a80fc3130b961c6280ec3db0b7d21c63818845108e1db43b3889d115a1c5c2e1872e8603228443842ff8602020c17f501b8d3617fc38c50198d3e0bcc37250178ffa405645588a8a02704bc16550118d621caa807c7691165403627486950645402e23f84e8a01313a4803c48b091a00e2802c07d01060a2a2dcc22f140516de2db80870b71) (q (ReplayFast.packedGroup 6 0x130a8f3c12f0929479636d83b508fa12ea8e8c6d323a1478e1f590fca043166481047418dae18b43a0487190e2136c2e485cf0e2e42343974807900e20c28f0c5c30e5d477e80a84db0b9e1cba8eec85d0a7d476e2bb83a30ad947462cc91d0a3b33f142548e98a3a315b42b985d90c6221bc8e881f88b231f6c2c851d7a11a1c628eac6310ad9474e0df81dea3a306ec2a951cf86fe0eda876c12f052e43b424d51cd8e3243e418851cb8c5a1b5c2ba856d043e17028e4c47d0925471e23e8696a38b087c0fc51c382c20bf28e0c3a1092546fe85484daa37b0e344088070a3771a7429f51b990b6223a1cdc609073640d28dbc887115946d611c826ea3671d9c44851b18d4e41ba8d7c22b0b7546b634e857b0dc546ae1988322a353089c17e51a784d609b411b81fca34b08e418e51a385220c42810c60920413b9e773855b1e79468683f871ea33f11fc1cf8492a33b1e643b1519b873e11f435a8492a333116c8cbc3e72197182486551958bba1c928a7c6350da21d028a4c3eb09c544c631a90d4a21b17fc38b502d8c1240b2878c60b210543be3039082a1771a6c83dc5ff09da416483f8716a0df182c392505988ee13b41f184daa08718cc2848740a07b08a42dd502f87ca136a816c6b520430e7c81a44af906e12ba220c5e50881407e1bf83baa01f0a74877500d807644c2803c701229122ae380902c9143188483d489b8e1a401a2e3c5c720852266380901e912b039488648938d9643c2446c70f2019222e27b902e910b0d2c81e487f8a56403a43ec707204121d6027906e90db14ac8a741fb80b207ea26ec70309b921ae38190ba90d3083482c486181de0a2a189c707062514fe294853e8abb14ac2ae41d5807e07520e8c03f03a1074e01f81d2839f00fc0e7438d80820e321c7c041071d02be01d80ae815700ec05540ad807602b2058c03b016104e60278138826f013c09b413b809e04ea09ac04f0269046e01e811a817f013405f40c3809a030a060c04d0181031602680c483e301440f841f380a207ca0f7c05103dd047e01e811e872301041c841d7807e075a08ec03d0239046601e8118875b014c1d643af80a60eba1d5c05307551cce38187328abf14ac2af4859914221623bcc8ab0ef1216e45588608fcf22ac3f3423590ea08d200ec8750039203e43a880e8f7f21d43df477f90ea1dfa42ac87510d51f6643a87d88f1321d43c4483390ea20ca40cc87510311d864468760902f2234434480d911a20323e3c88d0f8d1e76446879c8f2322343c84807911a205a3f2c8070fc9208e42a88228baf21fc2eb485390fe21f2427c89511251f8644a87e09087225442d47fb8ff6213a408c7fb102120d63fd884290371fec41a480b8ff6206a3bbc8530eed1f6e429886c8f9f214c3ed47c990a61f223e0c8530f811f3644d880a8f4f226c3d3475f91321d7a3e1c8990f8519e644586788ef3221433c42358f9a08d23bbc7cf046901c63bc80708ee31ddc038476f8ee201c23b1c76f00e100763b1801c8ecb1d9400e47618ec20072423c8ad1142211c27050c18e064302187c707061d0c56383831486231c1c18847178e021c5a38fc7010e3d1c76380871ca0371c0480d47378e061cda270c70509c1136e38284da89bf1c1426f45418a5215022a1c5290a8515162948544a307016c8c151538a66454a85fc70b217d436638590d8a1bf18d486f50d58e16435283cc05920f1430e38490c290df14c4437507580b641d2847c637211d427630f909ca0db1c34836506b8e1e41aa830c21920c1418e10f9062a09f08ac82741f980b207e20fec05903f9080602c82008777016c1dd43bf80b60efa1dcc05b07710ede02d83b6877b016c1de47458e161d123a1c70b0e851d1e38587468e831c2c3a047498e161d220ffc05903fd078602381e089cf1c3427344e58e1a1392192c70f064913ae38684ea89c71c3427144e98e1a13a287ec70d21f91c9e3848726838f14dc0e343878a6a0e1a068c05501a115d62998574828b015c0a240b9808602e22a9c5310aa5155629885548ae714cc2b945718a6615c22b7c5330add15b6299856c83bf011c0ef41e7808e079a0f1c04703c5079602381e4874301241d0431d8e1e0c7218fc70f063d0c86387832086471c3c19145578a62155a394c7090e511c963848724a2fb1c048be51798e0245e2805c70d201545be023916e8aa318042a850f38e1a43ca424c05910911d7e3af801ca327038c0738f04a32302842f8411780e2045c3c78770a31f2a4c13b8a04870b0eec29a83850d2d46362f5823f047a1a5c243c487091200e28c5c5eb231544e60aa80412271462e2f480a7213d46267a88f6105ae3a228c3cf1b1f5e0db47c051858326063c04b80b8a01f18642af482b8e06187c2158737201e20aa8c1c42f07060ee28c0c67f0d0e1bd28bfc05500b209a28bec7050e0e2eca8bdc6a90b521bd28bcc7050e063042454c6d50c5214cc2cf88a8a2ef016c25e51758a5214ac60951738d8a1b1c5fb51718d561be237fc6ab09311bf637e867b0dfd45be03b802903c545b678f8db508463c828b5c6ab0de945a6295861d0d9a07b42af47ef8e021fba8b3c6a10bf61c663808718a2cb18a42318446a02f405c1b85163845e43da38dc7010e3540861179020a0fb18a4231866089bb11dc27a84dc8fdf) (ReplayFast.packedGroup 6 0xc8a964c3c306f60464953838ca58f156c0f852c5805e02e2961c0e525831ec40da480b801202b2181c15f043a0c0a3e5c80b0f954afe3cc8134a57b151c20883a0a577177c2f7841c888f0dec1c644418882111a5aec62d0e911f3e3b887cf04f91ee61a3833f06862d722bfc051007e06dc2bf81f10f861ee43b1858903a148f6041923ca573089c14452b788fe05c427252b587ae0ef2959c67b0d12125a956c63506ae1d1a801c57d20054aa62ec85e508394a9e4088796a54305542ce52998af22fd288bc7fd06e115fe01f857f0af2445a94ac0910f0542f60438288a07340e485e92858bee1a8c1978718a5031acc3955241881a10542f84eaf829203e408c8eaf01813c9621b80d09e3b00c405c4ee381d24a0209dc13b1e453abe3c887869b6b03e408c42c581f221d2084c2250066042416288518a96078a3e2c54d0b811e06036806900de073c3e087950f0207ce08d80110155005e03680690026005c0f947a18f7e074227dc77d015507ce0559241023104ee036806900de0f041e883cd078e0f2c7948f211e3e3c741bf84fb1cfa04ec07680f11b6a35a404681f30742214429c854d084210cc76b8f27094e03043c3879d0f7a04dc00b81d083e70f34790813b01e235a40768db5011a03cc77784fb1cfa0f2c78e83c71e3e0dfc1e88f2900da01a41e083fb08be0edc1dc849f0ab215a477192ad015a005c942877c827713ec73e83cb1e3a0f1c78f837f00b60f3479083d11e524aa4036806f0782439c10f8225045608a47718ed71e023bbc0db82d71d5e0fec2098d690f8a36d421b83b70772127c2ac81f30f921e8409d47c580d201bc123808d0f8a07ba757c37f07424a9c2198437036113ee27d8f2490a30f4479483cb1e3a0f1c78f837f07820e842a68ed70a720f34790806f07724a9c2ac856901e63b8c77781b7048e4a822cec0fb023113ee1e38f1f00b60f2c78e83cd1e420f4479492a900d20f042ce9075084210dc6da84fb07f6104c22f8d6921ce023410f82291dc63bbc1239295253113ee1e68f21078e3c7c1e58f1d0782167483a84371b6a10d4210901f097212d424f918306fe4aac793804900b60f4479480691942328c1d086b50a8e125c34b85f10206071401c808b01463abc26b84fb01821e24428459d87820f3479083c71e3e0f2c78e837f2556016c1e88f29255201bc2ac85630ad23b8c29086530b3a4acc23580ed01e60e846da8eef0a7215341238ed7036e4a860f892a103a14ace1e083c71e3e0f2c78e837f076e012402d83cd1e420f4479492a91942328c8738473044a08a41fd84130816104476b8eef1ad217c40db92ad1b6a027c0688237028600e2956c06900de091c04681f10f8b02b488c87c48b3b116c23283a10b3a439a955c433096e0eda954cf2307963c741e38f1f06fe0f3479083d11e5201d4041806d0782328c0958e1925524aac219845b074214e42a68ed7255a1a54344847d070a15a477181b72566057c78092a3854a4a8a959cf271cfa03e4253887590ea4ac63cd92af8f1e0462956cf23079a3c841e38f1f07820f4479483cb1e3a04ac04192a9092d4aae1bf91ff076d4aa61bf85490d560e8423485c0a54f0ee42cb8472a54b004405652a380da01bc0e9929f023d4a863e187b8a53f1f043ca529d85ae06dc0f95297811a4a5a94dd1190f09493e08d924f026d4a6604680c2a52f030494ac785223202b2398c7070cde175c3fa88b10e6119be337867525274244948d027061d4a3e11081e2a51b1ae409782cb059e4a2e11181e0a5130a3c17282a8a50f052c93780fd0f0e4a163ce8136a1cf01248734019a1c201c43cf880b027200641d5514b879a03948a552838652291a940c095017149fe0678358a4fb213c37151ef89ea47ba93dc5c3212149e636186c116fd49de3bc888ea4eb451c29f46738ce60c3a939c0d901ae3bca938c161057a0c1a937c091018149b607280db1b5d49ae1e68d3488ab081422a52699a5633442ad8d38a4cf1f043b8526582be0c12931ca9724c30cac522525f845e094292ec0850609407e1e9901ea4b71b1485a91ad24b3213c4575257836e073a92ac25b01d60a0a929c32b065e282a2e2c5c51111494608d924f8f1e1e6a926c62f0be1492e3f082aaa493177c191524784724862922c21121c10d4e1a9823921621a2c19252438d361c6a920c77f0f2548fe1488329062148f603e8288a477438491b52398d7a1cca91bc83f09a148d62ff871ca4670b94918c28f05b948be2f3832491330cac44c522d845a0c8a915c62f0db60ed42b65229851e2222913c5d5062948963108734a4471afc444522181ba02c290fc5ff14a548762fd8a80a4371b4437a5219866241aa90bc3312415463614a918d20d54856097905ea0730cbc81c521385da1b9218ec7450e8e1a2c18e51d18d524742908c6d30ae9483e3108ae8a34317fc8d050fb8d9a07b48b490fb05b5483629586cd1111482e14a831ea413213c37252078ef22272902c29306211f963f2867883ff08740ff431d8bce0c72901c5cd0e5d480635c812f092d47fe23e8496a3fb0e4c24951fb825e064a8fcc295059547de3c7876ea3eb05ec85351f38c6e17c2884c84f0fe511568848454a3e31da44598732a3df1af434d8870a3db22b43b38716a3d717ec3508716a0670cd481951e9847e))) (q (q (ReplayFast.packedGroup 6 0xb2e15081031c6a01bc035820301ee337466f82cb259e1adc35685bd07ae0f741ed8f751eee3dcc08d8793101e111c1fe8f7a8597040c08682030cf60b2c0af86ed06094e3e0878033259e0b04428538d83fa3d429c5c15501ee019c9a55385811e02b2958c1512709145636c851526d140460a59011026d2ce60a492b116714e2610e82fca70f023406a80c09d5f023406a8eaea70b03e49a5537fa2321f349bf538388fe13929c0c22b060d4dfe201838d002a02b29bec021004e022200fc01f004a0222160c2c1056a1a5a0f9d11903e54dee20180aca6f31b5436983baa6ef01bc00b81d10f7a1efc3be87930156004408c5375856a078a2cec37f203e0edc317856e813705442ce40998132026c2f853738a9a0e829b8c42501814dbe07280db1b614ca610c9328a6db108c0604775807a1dd29b5c03d02aa0f343ba48158f9a20529b4c6330e9121f6194833f10f94d9e34d8718a6cb1b241a282e5220a424212ec60110c9095612a825d0be14d8e3c68118a6c312a409b511f81e2103404d80b88f8b0f6c3e2454b836a447c26642d18a960b429afc03f029e013c1e89244a6bb052c07e901102694d6e07d935982aa4d5e08c9137a26e13329aac03101a14d4e21e83b6a6a308140db81d2a69f08ac1118552a69b052416248199032438400383aaa69706d48388118a6930f4c21e91cea08f03cc823534780820f2c8705345812202fa94cc4a91901336666c8cdd06da339a66cc36906d63362943c4a901ae4a1a947c057021605b484f4c5b81ae316a669c63b194d2ce607c8134966b14c42998b35167215f459b4cb5996a334c6614c6b82b205446354bfb8a6214dc9474bef8a6214cc5fd929917dd2d1e5a38b40996b08441058cb4a22b06dc88a5341a6821dba9a1c7730ede1df40f9c78f03e54d063c7811ea67f0afc696533d812a034299dc657235d2fd603f807d060d2fce0428087060d2fb6298853317da2fd42c38bf2a5ab17d496a513d826e44f42664b478af22d1a99cc0d521c14cde06e808f266b02ac3bdc77b036934b629885371a594cbe0a58136a657014c0278c78a0e71a1c34885330a6a130425f8433077141562988537044a078a69bc3d90741318e0228c62862322b4812831099c333e41b68ce09a5b088c0f14c7f9a5a34dc2548c7e9bcf08ac17e4c63820a025c84f4c61875234ba0bcc6af0e5505d60bc81750071273630986bd212124ee1eb907280c3013c0308da4897341dc26643038bb2177c13541c3903220fa030c05300a237b46e381c30ad215ac25c86f500c201446e383031bc2014c6f681c30ad237dc6f986df11d912e60298ded00a2371c0e185691bee018435586b506060b446f08dc3127637ca0e1c0511b8e014c6f68c6318c212e40fe80330386273425a9055028927360298ded00a2371c25c8df3209a370c03086ab0d6a0c0c6f0893b1bee0f5c2de493b8d6a1aac4e686df1bd224ec24882a51b3512e66f980511b8e08746f0821f1bee018436f86fd12760b944ad406198c2318c0298ded0d72018425a8de71b7d01860288dc700a637b403084b902be41546f08df30ad21b7c6fb40618542002c02f84b9025a01846cd932f107512e699586b900a2371c0298ded18c6318425c406180be01842698df2a65704bc0298ded07a6021435c849924cb11f486ec483028941ce10f90dc939b1b7c29e89cc8973051401a92cf0ad60eea25ac4b509721a5a6f3c0511b8e4cd40298ded038607f49958de724ca37826f3c36d06c6375c8398de6a66b086c10e93339bae0db46f053318f5e4cbe3c7811aa0ab02140419054a65b08740fe532b8ad215ac37a53298376077a126c24d1ea12a9e35186a1154d47162ba91c50ad94bb62ab82252069194634e92ec8c97194432585f08367015c02a81b2913f1a5444f489b8bde08f411f889aa64f11dc2705209868a21ac1769209115d4c963649090a5bf4b7c447532389c21da4459909ca343416427691a08ccb475c39746638cca176433153218c0a11a432d48938a56224a83fd07f09bd4c7e319851b050d4c7638b91b30dc115fe108857e9de73bcc79083611e094c6e42d889ca6332294429863c913f13ac1fb889ea62f0ed436d84baa2c31b1c8b053158ece1c62989c3890a7d41b63fc88b5212140a635a902889fb13f48365311868a42428a4c4fd22911f5610a80df015609f488c87d4a61f42442e8830ea61b1b8c427887aa2bb0bcc8ae530b8db615b286ac62721a94c2692c90908fcb4a2414787e4a60f0a3c3bc53058d12120437a930387b60e82398c61306821cc2980c5990df54bfe1d4909d09f24bf64588829085145468a8836ea5f715dc138863ea5f30e7c2a852f78aee40b297ac22b06094b5630986bd0b0e4b5484851e98d2a4b2c8f48322a5c74b8c45852f385861252978c54d0931216642c8878a4fb49f445752ef8b0e1504975d2eb0dc54bb62c3853ea5d7216444851dda3ba225a974d01521214b9e14c812305954b9623f9200a5c7214c31f52e18d121bea96fd0150e5d4b76351832d0e314b6e84b872ea5b305ec80552d7873e126a8c6c70f23194b5684b863ca5a716d4926d159011141761dd83b720ba4932968c145259f043c0868696a57f4afc3b152cd81f2046a20fc5bb2422170220dc41f0bba106a8a6c0e5229a114a965c29b047a) (ReplayFast.packedGroup 6 0x132e44387e905b501b6265806d099d46261e680e70ec52136305872a877b0f5421983bc90331164419884c8f3f123c24886968387070c266401980a612a400c881900061e7c09c5137809e053c3b950518d52154a823c54d03c5203610b815b0ee51ade0ad86b6871b01044068773001e0e323c0c5e70bde112200bc0170f0140a6152811e9eef091c9a24f758c7211ca7b9c06d00d24dda75bc7d90f6538d607680d0814b08a482340a3814a028c2f845638d6a00b221ac563086a0ee210cc0f1043136d614b80388a9f10442a783a099bf026405c4cdd8c520f9c30285f0880b17fc1f184ed08092ce63a790d88e8718d41ab874282ef05dc0b9909e92770f842024885a13219023b6c2770c7d1bbe34086890df11bb629a85330d221a1c25d854987aa0ee2136c6032105099613685e704c911b630b8250888f14ac308876c82f3181c0bc443ba0d61acc1c5c5df0e5504fe45a8734822322b48129204821308bc442406b81f22ce2010c1491b69006e7bc802102223a241c5801b1eea12947be810900a6040c71a80f700d61bbc3ba401b827e006c08481111d12040c71a806b01ee04643ba879700a220d47a884d3043a087c7b086df1efd04fe09f80350036021c1c5849f076e10dc376438b9ef2008408481111d12040c71a80f726ad00b63008552804300847bf83d11ef1008601a81111d1200847bb80690212040c71a810b1d6e006c03f80f7005a087c112822b1ea23d147b082a51ef2046c3c9877f0f7e4d441c59385079635cc7b98219882602e2084c1111d12040c08441118a923de4236849f0036021c01a84a9094e3dd47be83b708760eec10c8eb702220414223821d044608ac2b7867b26f20b3c17f4875880215ae046856a888f3d8423684a71efa12a47ba80350036021c24f83b708663ddc1e6806b009e111c10c8eb7020a38d401e90e10f3e03dc09a82d5033e3dc210cc46d094e3df42548f75006a006c043849f076e10cc7bb83cd26a6372c2108447009e04c403580f724de1e1c3ce8773026a00fc7a282230432462240ac609205115ae06a80ac88db11b42a4c14f1ef111b623681251c6911b607b887485831dec056401b824a006a09ec09126d900861e68f78803738d4776801b05823dda00dc5490216062c71a854908da006c7bf8f7907a2042403580f7004e0084078877500a63dd41ea813d011111b62b58f7501a6152400d8f7f1ef20f440848e3501ee009c010846d0112057c7b08eed0dbe035c89b8dcb094a068c7be446d827e15ac7ba801b1efe3de41e881091c6a03dc01983d91ee60dec9b18813102a11b41d748159ef215242b58f75094a3df4377c1a30ddb372c06b8eec8ad715240a1856a8d6f1b7c269456b9c6a00d477682c101ae3ddc6e5856587aa10dc1db454980363dfc7bc83d1021238d403580f7006a3a2402787750a92127c25384a91efa3dd4223c44707aa04fe09f8f768a9304643cb883507a21332236c5590ab64e32223c3b708664d4c7bb80db1b950e46870810f8f6606d2084c56b1c69006e71a856b1ef2043c08485651c6a01ac07b81190f1a1e4c3e1880f0a921adc1fd846d1ee60f2c9a3844707220e347ba853900360f5c49d85bd1ea215640f882411dda035c0728dcb1eee10dc99e46b7821238d42b28549005a02e22a4c06b01ee034c078936b1eed11b607b856500d6104c7bb936b027f0394776410f9ef203dc71a81190f2e20d436e8109006a04fc7b983db09a6133c1e383cd093e3dd47bb810f082616641d0413f9c6a03dc08c8797106a1b7489a41098d6e04243778f80821338d42b28d730d6e3de40aa810901ee04643c9806b006a04fc236877526d64d1c1e38f771ee63dd42a483b70b8211741d0446d81ba3bb2084c06b01ee0f041ee81090ee904fe24f80f71c6a1adc7bc815502321e343cc846d26fa04fc09b8e8888db03dc0aa81190f261594035803501a64dac9a38f771ee615242e0846d07411ade0168027004200cc261849687170fec1e0853907160e847b9456b82aa3de22b2c03300a601447ba83fd1ea10b06072815101ee4d2a086c7af036904260708f7680d701ac7b082171efe083c7a282091ea2080c0198cdd19be043440a8108821b01ac086829920bd04360138021006600b4261806b1ec2085c7bf820f1e8a080c957406b840601ac17e810d02c238d2086ceed27163de2035c203006615947bf820b1ea207f41088f45004e008401684c300d603dc66e8cdf0542049c1608e350ad6046c7ba8797106a3de40868e8900de01ac8284565804e0084019802d0986080c66e8cdf024a38d435b8f7507ae0ff47a882051e8a4abc35c82c10aca1bb497885bca55f078c42892f08d6f043474486b705423de42548f7900de01ac07b82ff0dba44de26892af1075414625484cc8d6f043474486b71ef120562b381fc8d6f12a4037806b226e4b32356c3af102a0e3a1fec56903f90b4699881b485970f5421983b6821f0f5c1dd410d8406043c7b0815f021a0bf2087c2030066337466f8209041e085c7a88f451efe07f42b392cf0d720b42086c15f0596043c1018cdd19be04347a8820507fa3d12086c15f0d5a3dfc1658103021a080c66e8cdf0ace4e3c82846ad8596043c1018cdd19be084410b8f451ec2057c1fec2c10da60c12165c20300660b2c7bf820b2719)) (q (ReplayFast.packedGroup 6 0x42f604090bca8370bcc8af500982f6402228cc0b70505105e28983550302105a246c675110d0a1e36c8519050d122e245848d283617c29fcc60508ba4fe2a11c0f90292508aa25d44b144d513e1ab9368a38b0ecc8e2544d950215ec544544ba87627ca983c6c3260d512638382930d8649dc90953e584ee4f92a1dc6d90c6a50eaa23c357288b146c5ae544384ee510a9bec2f326f950ee28c943aa887185c320544186aa485aa1fc6d9097550f631a943b86ae1d22909c6c32425488e2959222803b00743c954398f2220c290bc16f242d41161958701067a0a4c36785c7208a1c62a1bd03f0ce94fa622d851ea5f7142c9f446758ba619d41874f6983ee4bea77bcef71ed150d61e78390905f20bc05652e18d024b828d5c295235550ce2bb838920694fa622d93e8a8630d44190542f852a4ec2a16c6d30ad94ede1a893b684a7014402682528c47188c2eb541185ca0aaa8c4c05900b615d20dcc1b9282246229f7c61127dd50ae13d90108f4f1e9c0b44ef79dee3e1a417c82f08a550a6308857d0d7e157aa13c33123e950968d992848583023c06e82c0a847494409a42d181f605441685421a0e206d2a0fc57d0d7e1b8aa0ec5770df5501629594048ecb1f243b2515b87e213fc2734035806a00dc8ad541b847608dc01c493b889a24eaa0cc3f121993bde1b18ef686270cfc117831285870b0c0c65417867a4812a0ac1710a0213921cac037072a4ed2a04c6152811504e31b83f10be14576194915ca8231f0c0f7540f8c164a02a06c36706da3c6221fc637087d502e072935ca813113431e5407a00a4f9a9cdc329273550163658888a80704c42625151845e09dc8a8830ea6d314249b44c2b87ce30aaa00c23703ee071a9ffc1e90add4ff622283df0bad4fee22d93f987ce1072923c351248d48a63619228a7ef1b6c8a953f5810601f414150d38c2a434a9f9c2ed277f07b49df53f180fe01f418253ef8afa18fa9ded3bd16960b945cc53bd85da4ef2615c45b0889309611c8320982f30ac60b857b184113ae2c38c24882f0c942f385ef0e921a24275440f881e105c2f853ed8daa12fa977c5f525dd4fae7d18f6306d63c0242cc5f50b0e194442c863ea7d30f9c86653e7844e0c121c5c38b06454f9630b863ea7c722449f0c7df05554f7e2cc93dd8da615ba9edc19301de46129d6c35127594f462bb81c90aa52e6e9e58a94969b4f445a682e517350ece02d83b300714f662f284eaa7af216c43b53d59baa109c7c84fc984520a2a7b3cf6706c20d8c77a4fc19f923a542568fc0a7a715f460a4f679ece0d9478353d185e60bb458253cf80ae01540d853cd81e60a2a9e5c277140d4f265f08c0d278f13cc5ff53c58b7e154a9e1d3b5010e0f6c0ef8552a78305bc1904f799ef20d7c77a53bf8d7e18442be855f23721b8a9dec2f316054eee4378553203a155a9dcc3631c29226e0c085011136227c19253b78a16033c0d753b58aae4bb40ef50cd8c6e43329d9c34526494ec611c8351064946fe8b0847709ea46fc45651098d3a4e9c8849204a75f08bc14981ed0fdb0b6c12787d30fd94bee318826725f615ba9d6c23920d54b8e13b92e2a263141489853ab8d92405481f90910ba243da9d4c5fb0d4215029d3c58726d54e9645a876b115e1fac175837102960b721fac50107e94e8e35e869b0ffe1ff43b3901524f61c623b6c13103550fde30b876c87eb0fd40ba84e509ce12341fb803887eb122c1fa84e2a6d71b0c9b5504b88d6412a9d0c123031d4e7e2c3927da4fa27329cec22b0b814b8e30985f5139a161c971539b85ca0cf47d15399865608bc8b390f921ed4e5e1958719113a40fc1a086c921ee17448eb5353913a17449a9539587ae0eda8a4c6a50b0e4e4a242c485229120163108277100a1cd2986d30d0c7d475e8eb9090a25f11bc897539385ce1b0c37152d38b664b4a807c695201d47b62fb91eca6ef17dc9bb4019878e00622a5c1590a95482635e9208a69705449a5514b82b2452a1c2c05b070941b6364906ca6af0ca49ab480d87a220323b6c5f70ed9404607e9010a6ff03749bf52ff829606d2337c61f25fd17362e6866ea64b184c99246b787a21ada814c153205104f606d813ca6db036c9b6537181b64dc22cec3d30b394d860a79360a66f052c99b411982a2046294bc0d5252d4b1e10592c69e77147479d51ad8d7e46b290dc75124354abe07792aea08f089482352bd87ba4af221ac3d70869153e1ec854ea5030cdc940443b866610ea428c22510a14dd611193748f8b08943e2537387b64dca1fec21f07f9495e10292568ca317d432848938c36224a955c3d525554e4611081e0a4e7036c939526d81ce49b290fc5f7243d40863549020a43b17dc90e519f8d6a467a43fc6c510fd21b6362886c83f7086c0fd538f844e21828d8c75723614e363ac826c80c30134030533d81d24cf25aec6d716b94e2e305849ca39f0f4c8e7518387aa460a83ac3d320e941860239060a70b18dc067826ea0db0d2c8369086a6fb0ca413b9356a2bf0cbc13b915f250947b68f693249b6b0a646da537987d244040b98322a6ef475c992536b85da1b8a8aec69f22b94d8e1e89358a6af0cfc8a8887c96731b4459c5353a07e0c3a9a3c5c30b964a4a998c69b0dc54bc631885709e3b3c741d052af84420a2a267c22103bd) (ReplayFast.packedGroup 6 0x29c2a50c17109cb1404272548582122962a2fc1f529194fd623493210cc618ac9fa524f88d219828f2c50d2909435604290d48d670cdc35950ff819e410287ec5dd0e55435603e8472963f184431e49438ea62c7a16fc6c300a2013c4a182e705bd434e28193e897fb05c40d54b1f8a0a4352426c0f9249d1f66117830e855b17e48694109909a0ab408490ff09e20d2c4e6938d0fb213d458f91e514d52c7e08482ad271a0d2c4e690b515111f663ec834b0212273453b484d855a0d2c3618109271a2c7a3ecc2ad021243fc27887d921fa177424e44e383d2421a156c2ad09c62ff408490ff09e22134605c4630a3d2ff61a58109139a2ff460553db87a212e2271c34b0d86042484885d109c60ab4084834b0d86424430f8a6291bf1fac2e9484d855a0d2c36181092122187c87f829317d2517c3fb87eb16460ca42e94109915e1fac1a582930d860bb416d81e902121f6439686dd061252d442681790e5617642ef94a10d3a1a7c50a88df025e064c8c293db1dc64fc49f5826906b15286a5a81090fb21cac2ec87270eb205e445787eb06960a4c36182ed05b607a416e88ad204a489c45a876b109e1f84383936b242615dc1e8820b029e5284a5b812f29524acc540856f283e29faa5bca19274e2852a5ac6b1021152ce30187590e515286194923f06de0dc433c82ab0202038c3ba42a986520aa2084c109055b0caca504109855a52d445687d906960a4c0848a6f08ee13d4610816520614e4e1bf83a0984340948548c20821322bc42787eb06961b0c14982ed05ba0424a598a1c821352d4156810916550ab624f94b502121fdc50e4109915e213c3f587e106961b0c14982e70d3e4e4c16e82db0dca0f44105814f099a210441c883b0f321e3c01082ad126e04240b38136a96b4e9453d54b386961b0c149869f0652484c2518678a963184c31e54af8bf2295aa48c7e129220ab2a54c529115e2224989c475240149ee2bb9312a27b22444478767202a49ea4d5c14f227924c649887f7135550ce50a87f714d1489e028804f05c1481631e9433080d465635c8493092e0e649024c21a44e13825fec34b0d8643fc85a919509ea3084a558bfc8bfb14a42fe94a8a95b0e242a254ab8a0e4792a54c7070c4208bc2eb46b38d661c9aa53c69f2725527e0f4948d14d5526632883890925524e42785d28a47118c2858522a74b05c4a4a5205825a0222843c637293124de0db94928fb34814a4f902b210e0c9ca5089370fee1f6453784f521fd481649b83090671421e19394a1126e29ea3ecc327115a409484382310696481445a876b05261b0c2e9884f21161faca509293126e29ec17693a502ce0b7416d836f06e2038c3ec545f86961b0c149909121fe42d430f84f117d20bb45ee847d28bd529617682dca93f0c9c1a582930d86174c427908b0fd65284949893714c60bb49d5861f05ba0b6c3fe906d21220dbc1b88231115a4e94071949e8fef11f490045cf8ff222d43fb876908ee13d439b85cf09c1528e25f86db20e9007600e8020a9431b0c34d91f0926f0cdc49b549d8afa224a58fc9cd2122187c52f4937a71a24dc34f832706960a4c36185d3109e422c3f59293163e0bb49d582dd05b61ff41b783710296038ca4e85d104624244456949fa04a527c902549da10e41b43fc86130c3222d4a4e90fe963f4e3449b869f064e0d2c14986c30ba6213c84587eb25262c7c45688b5204a1dac902908704620bb49d2836f06e20b7416d80e3293f03f43ecc1b5040e1eb43d987990f861f640f8827d0afa21b49b086e6a93b13c459f84e3165e13d48f28b26a93711f4a3e5499819e09a2271c47f07e2138a49bc32706960a4c36185d30fc219e423a86b1126e0b9ca4bd491055524de19b834b05264e34176832727561ff41b7837101c61b0c2e987eb05b6213c90982dd029e19e4251804f26d6082c1e89293099a12e44208005126e1f24a0f81f0a92b14049c154938f921f040f891ad03a1524608a8496a32b2734848861f17bd2c7e4e690910c3e2c7a273c61f09ee1cda272c4e509ce1a048ca548f8c3e13e439b51f185260d2c8f8548d8db6522e318856ea91311a433154878c4a15c2a42c4690a45517e36d945e82131884084548382da032c0d75481816a05b40c8547f816a0fb420e547d8db612faa3dc15d028948c61739230a8f34d1c8eb530b8c624c2a9bbc61326ed4ffe31686d727fd51de2fb8716a8eb089c832546fa496228a271c34b0526138c27484f102ca51bc399547383da1fcc3f582daa3b70f8431e91db08513da611b8f68a8e3057c0a251ed8c2647b29e0c335278151be8138314a8db07b4a14546b8afa1572a34c6bd10e540ee81d9160a8cf184c8b05293869a188411792928c470f9431144af895e22ba974c62125d140d63009034a4f749ec38b530fa02a40fc98745618c3215829e2c291240e4b729e1c1df27864f127bbc0d91eed51960b884fc8fe30d043f84f2d86d63cb2a31cf671f6951860238045059d216630b8858a8bf0b7409884bea8bb0d1ca2b545b819e099233cc7030cf147c69a39396891b1c1c812848c89bb13d48f884dca8b3448c06254578c424242245d0f3091613a2a2ac6130bee475a2e9c7f30ba519e62e6867911121fe42e9c8af261d17362e985cca8a7032c05350d18c564342a28c21b0505)))) (q (q (q (ReplayFast.packedGroup 6 0x782a6cc29b047a0c92a42c3352965422630d908890e311dc27a86c710e1457e1a1915ea8f3025c01c53538cee19c4335832b25cf0d04945d34728f24d4c38c40478d72011c02282cca35705bc8d550378d724b9c091928b206d43660ed8761a0c215d4a42856e82371d4c86c405f8f221d8402f811aa22b014488a53d9a7b21d22971c32b25c5535e2bd8892a9ab1434a1e54d38cee13821ebc3d70771421684290cca9a32ecc0848b84a99f187c195834123ad2b3656a84f91599533630986bd114a228c44e8853109e405431f86e306c22732a65d0152171532627691eca863214ca184ba386562e8aa63cba702122dc28efc84523bd531635e94c48bfb0f842fe54c58656459c44e901506821ccaa61c34510d553061a08672a11b423439a46738e6a1ccc2e88672a97f09c413554bd845e188aa5cc4690a4952de3a9850d21b152d60728390a4a303e40a49250a953142c220540389ee4302170c2e10746500aa48c6130e69523e0798472963f15e458f548b8d9247c2a42c3d7044a1702a29c32b0e35512602980510ac150c61b3863ea1a31814868531d85da4e8c1b8531b8d7e17dc2be931c8e2f17dca14931b0e2d50ae30f84f70e5d4bae1f292ea8e8b0d542868744a833425c84854138c721d729f1c8a510a60fda60dc57d0af2306a9f0c27705594f4636a86faa73304ac24a53758a4a4c4e209849488371ad41cf841b25da412a988c46908354bce179869f0dc54bbe3ab90eea5d7187c8df50418c2646fa3aac6030eaa4672402c34710090eee06790cd208211841dd52bf89ea41ea95cc75b22f5493e35e872ea3f31ad42a9445d8c020f9c1cf845ca3e71b249885115840a44528eec08d017d46763538724a29346b42bd91dca2131a7c3f0884f25124f44a5350db86ca3ef2817c23928a540260b793b09ec71814234865e99f7086c137493787ce117622e8418911b402444647e5847205bca1847df8c0a4ec4349910121a10b3e35c82ce8faf0cc43bac12f0b8f1ae48fc459188ba18a486d457f847247ca265c47709e640ba1bec815073e4bca16fc9ab000612e20e2c605249d00760e2869b003a042414986c3067a0bb4195847925c61fa43ff8891244e0b7416d837106de4dac0a580e3040e0f445cd863911ee281c3b8939928e616420e5c0f90ee90716176833d061200741ac81090dba072c0e2938d26e907160e2828517363d8c7b8833705fd072e084832903962a6c0838a1e83970ca4193810926264bac50f41c595e61d746168fbd04ee4fc495c8f8c803b071434d801d0c72090408482930d860cf4176832b25c6072c23c87e90ffe224416e82db06de4dac10383d105be0dc40a580e304fa1f3c3eb8003127e1e741be84a3026d11e619592be86fb0cac19e869b05261c1c36185c70e32228c44e94372451072e34d810925ca1fdc0e5429f87c6175a0e2c10915364e3400e4107866e52ca00ec107003a0a7c38886dd0eba0424176832b05fe33ec34d82930e0e1b0c19e92e3038a17dc38c91cd1146229c3f5884f11121dac16f82dd26d604041b8836f0946053c2c6858f265e09ec4da919c838b1a6c08493a503890a7e00e869b020e042497281cb94e2024c53e41c597fe3034049c477208900769f08109003a1a7c50f401d820e4f8400e937526260c9c358833d02120bb412082930d86071447d8a71143e23dc0e584750d12123404987e9112214ac16d86e3151e07a42bb948a8397042447b8a7111f609040e58477282a29f20e5c33d05261b0c24680930fd21ffc448867505ba0b6c1b786e50dc61fcc0a7827b0afe524200ec2ed05261c1c36185290d3a071414f858700821b8c448888706fa0a4c084869d0d86161c371888f0fce0b7c38385291122221ca54801d143d024e19e869f06520a4c38386c3110e51243f284cb0ffe224426384c9040a24dc1b7827b0ee1007623c9149111e1f9c44887df204a1b0c34e92ef03960a4c19e832922120c3c15582dd012600729f0d2eb26ea0cdc989537582122a6a989c109153605e454352eba6261a74294810905261c1c361888711224e9c54a410786121b7408387110eba1fdc17f82ed06560ce47d752e38d36484c44892bfa04a1d9c87b85cb0e31041e083869f02121fdc50f50d18e1e43421cac6090729486e3869412a1fb0d1c97150ed8d8e523a2b0c6c50ac114462889418979b1aac90d41bf837e4dd2446c33502f60c8c34190fd11192f2602892be96371a0c87646518a0e1482083c109020e194454d4801a0220dc2328c1090dba1944358847d2106430c8778603066e0bb417f8801053e2a1a400cfd10712100c24d81891af519463ac847d0d62127c08487f7092e045454a810905da1b0c1498a1f067a0ca415587dd0fc21f9c81f880105ba505c1b8942b06dd0a7e17686c3038a161c9758650838b042454a4107820e521408490f11535041e58d810914b2042454d940f0c161c2436d86310a660c2423e86b10d2e124c24b8107053e07142f8840b0a0e147a58dc10927c62f345e4810905260bb49c6847d0d622f2ca5b87f7283e2c6c24b8891022a4f829f1c10915361d6436e875d296a503ca5c810905da0a4c358847d092e045454a8a1f27c6507aa5dc57b183152e60848a8ea96f52d43fb8329163552d6193938aa8e70a4ca399162a55b143495654a98212) (ReplayFast.packedGroup 6 0x1bde5c680590bc217ac1a891071719044e33081fb02260ce22d9cb3d0eb9044e08094fb038a309a080c1c50bc21a442f586930a6e14d447c917f0202250437b8b450b6609a40cd80cb034200e409281128b6707142d98ce0971b1a4c6624b3d838a53e237bc661038a15dca7c86f69283011c4a04b2d823e014c1e491f68def15dc37b41018cc22a6c33081c5020253e437bc6f70bc2176c3ae865f08de541a37bc1c50d0e17842ed867f0dee197429d410191f215dc5a28b2d03f60c9c172950f0aee1b743518701051e07ec19381c50a620c641728b3d190e33cc54385fb22ce2294451885d0fc2483429f82ab020244e2082c0450a6e14d404e810500712d162f085eb04ce16cc6904b2d8542198419c81fa91f30804503466183f60cdc33088f90eb253f247cc531150e14cc54781c5152a15e467c85b70eae33f23ded4f71f9119861728a1e8b6714cc29b821f03f907ee10085b31a02198447c8c75038a14cc29b81970342322c66c8c9f18ae02440fd80d7199602fc3c387bd165a2fec92b8cba965b1a4c29885370cfe4e4416448f98cc2071467386930a6619fc16b8ccb209a0b2450f4661838a0b9467345b38bb6198447c8945093a27bc19685b312e923e63308a1f065223e41eb8a488d1b31bc640855b18f119860e286930cfe404a100c5330a6e0904100866106b21a346664661965a198259ec533151d198634985eb0cc20c8c2998537048208040e28cc713bb0b941988a1e8cc314cc29b8241040207143308cc7199a0c6466583691929198612085330cc207b44ee8176965b14cc346c1ed151d149e63b82d719d907160e285e10a6214d437f8527230214ec990926b010a0e8229dcc1d1a75149e37f80490d0e178434886930d1a14c42ed85330a6e14d433f8d3105fe1d6c99f83a1092e058417e807721e6149c9fd90d3070a539404a81250071149e99f86870d2214cc29a83b90a4e141c25d4527838a14cc99f853507722cb499d85270a6245e429d8b95182a30a46048bf9051e1a94a8184770d9e481a29dc1c50a664cfc29a83b9165a14c437f933b19aa0e2429d8bff17e230042bc85f5250a1a9493a453b8a7634bc1d48a648a7714c459e85790a762f841d48cbc967b45e460c8b8d183e3014942828f0d46501229dd1790a7615e46168b97181a540c1479404965b14c42998b3d168a2d245928b2d0af2318299fc085010e0bf299dd33b2a2a0bfa99dc5db29d9349e6938ca4a4d717842ed918127ce197260ecc1d0a6214cc54894bb1845497692e83d1079e34ca92ed26b1a7141f61e483c71a7134c634892009a4f32542ad8cb099ab4cfca7a42bd82c20af2667c5330a6e4cb2662c17727611bfe348867f092519864b289df03da24722dec227279914f669d8d27198a3354698855b0a7a30522d9c5eb0d26543419141c58a6214cc2de86f3038a46bc1ee852487af17ac3499500838b071492e85bd0de614920e2c5bd0b661bcc2998537045607f42f086910a62176c29a8661038a41f423883a107ae4cec37f853300ae25944ef891d20e607b44db8cd118de12a4667533b8a6214d42de85b30de617840e283a10d2208ac2ed866108e217ac8bf86ffa0ca1bfa92ec5310a660f7499d45bd8a6608ac298925d0b7954661e68458aa2f08a4a6555058a6214cca828a86aa2b1a4c2988537066e4a32a89c76722cd543e298853315322a1c547950f22cd54466258c81266e3242a87d1b32359543647e88f902ed5016a0288a298af313c629836918ad542e663855b19dd542620983a0aa0f178434885310a6a19fc7b191c0aa0b2a642bd8a8eaa07459c1978a1ea1d71a4433f90eb02c2125aa80c177064553fe21e9074a1e714dc29a90f2a9fb176c33f8724a9ef14c4299808100fe16ea1ebc5330a6a0f5a60ec533183943ce0ba90f299c3338465853d3830a04940c4918a984f1a4c33f94f6983b30742c38579184d3076298853327a6307266cccd9193e326c1b38c96a9f714c429b939099a732c46698c96a9f31a1c33f86faa9ef04bc16654f58d2219fc24b401180220462a79c28f05b551862ef85e70cb9463635c9461231953c62fb90aca8df0d1c13b8f8c9e833e7c7fc83651e811c7ea37871ea9df0cac38e54ed8eae420a15ec2bd05f947be23b91eea9d717fc34d857d2632443298dc45b0881308634d931a87e30fc461050e98c52016c02a83e721d153a61f0866ea49f187c92754cd8c5a1b5c8c454318d3617dc30986bd299a50c41ad835d261950c6a66869b0bee184c35e89cd24fa50c445854cd8bee1a6ca669366a7b3167ca16499b8d920d148ab4561933a266c01c42e18d8a07b485c834f116222bc43387eb05c21582834c17b22b5105e0c084170d161a549ec4fe586d60d947f2442f87aa41a4239842f0be1539e147940588ee5012a72c3e708b6110a127c61d049d538e31087ee8b9f1b1c2e754e189da4432a6fc331206130863198448862b13d423b85cf18420c5445687378ba21cdaa6ec7e10ba552f62bb8892a1131b2c84454738d9a51ca1f9c3f3019a1122a1bc7070e32229444e94372979532e29985310b794e5ea65889ca5231a849cb47ef8fde53743369290a9bb424433387ee91670d2c992484b8bee1c623b4c7691166212c3fc94c0870715d42b783832729093e1a4916303da455412754db844a)) (q (ReplayFast.packedGroup 6 0x1a1c33f86fb0a6214cc0908b6917222c045c48b832a161a94089907b0eb24ef2090c22902421b7c67784a918e10486699940b18f9011e34386930d22130404380810cfe1bec92e85eb0a66096c19281210a3e011c5bc8afb16fa0bcca85404789e202ec02380cb0a4d198607b8bef17da0b9ca854527a17a2b6455f87530039011e1388241217a1d4c02386c9069e149c450425b84b60a0a274c0550dfe049426880850646068c343869109760512268c0490d2214c42ed85350cfe0e8424b947f024a427a191c05500921a1c34885310bb614cc29a867f20ea0f4c80f843d074212fc24b947f10c908a66478c910dbe321a090cd39192202bc64040f78a662cd426881130b0e2cfa057c0fd1355010e37f8cb30086313ca7a85310a6a02bc1ed83a100aa01242f485db0a6e32a41918ca7083a0f340748095007203dc0818121024e31b48739055029e080c115821f0452324c64d8c95192e00fc16b80e717910c8e29a8531015e32a41ed83a107f614cc5c68653167a413c0bb8c390b76329464d8c970406014c1e3815b174502be02a832307b203b405794f528ea2f4c65840af8d2219fc24b8b8d1872325c06f8bd5196214cc59e8ca50792014c298853507b20e841fd8cab01da324c10880490bd21a440828ca9015e320c2748c9b02c2403482b814f1a4e31b453a84d7034632b2191ccb117aa324c108803f00aa01242f085db0a6614dc65383cf29ea32a41918c9719a6197c5fc80e70cc244dc6368103213e2a2499685310bb614d469383d328fe0e82330c0e700aa01244188cab024a116484f8401012a30e2191d4f51952329c658805500921a1c29985370a6a19fc3308c950646038461c80950072040c636874f19361bec36f82d71722147ca7f8d268e9f53d402a866101d604142f586930a66089c83283d31a4e147c28681a7008e3284192834114810c8e5ea8c930cc2325407594f5195204146588ca7079e084401f8055009217ac34985370a6a1f2461c8095007203dc0818c6d029e2f2416c82d71942326c12d822702c20af49f3933d05120c8c3a7927e8f9332540288ca91962329c1e78c93042200fc5e090e1107e1f2435b8c9a8f9332c41e78c9304223254028803f17821dc43e481b7044e41941e98ca5258e09041414bc1992a06dc6548cb102b6326c113906507a6329469383991906023c05485e90d2214cc65584e908022f04056812f0322135c87587510efa0c9c3ad80470f8e2f1c40292c697f3326c65886870cfe1b7c37d8bf897ab335464d8cb117aa1a1c33f8ca90df61b7ca7d8bf98bc2176c669865f15212f5602a80490d2214c429a83d901da0e845e98223232a34b25e9c0af19352e8e06f900c815f14c429a83d907420fec5c68c390d2219fc6548497020a320c04780af0efa20f435b4b478456419259ec43720e913462998b471669010e37f84d10085250669a84231a5d21360a4884c89a314cc2109075194a108c65385310a6a0f641d083fb171a30e42b5877d0d2219fc24b883d171a30e406a803b07b201242988537025e32a41e3894118da12a489b814f040613440f186dd1926532c1088cb09283049405d8057251e462a021c6ff0a6214cc29a8043194a41d41e983a108b614c429a83d307420fec02d86910cfe329c65483cd1282125c6318bf9190525062f485db08391e2e3bf80aa80871bfc021878a905f1adc69941cb8292072a0bbc5310a6605da3c5c5310a6a329c1ec8b8d074230e41fd929682ef195c81e4043808632aa0bac1fd196905ae531832d1471010e1d183c50dfe1e2c641804301b630e40468401105d010e2f485e10176112c22180490bb619fc0c3872b02ea268c0b5804282eb2cf4636818318ca17a42f080bb0896110c06d85370a6a25040ba817709da0084a1c845282ef061c64f899302ee2e8a3c5c6910bd2059427480910746178405d844b08860f1406d80490a6214d433f8c0507f60e8403c83db092e4db43c5881b08ae2f4c27685310bb614cc33f93d30e562f6c6048bdc97a714c42998bd317aa30262bc8cb0980b0f1406d8453105a448c09e4bfb8bf61a8485b4bf981b614cc83a842108a64a544164bf1895226aa5c6c5310a6a0f64a844b4598fe12b625684a5094e31e2256cd2b095a31f259ec0570216010a4a0cca7195202ec2f085e900ae016c4a08c6d088644ec6524af1a53602aa4eec4a920212506343869111f3015c02d84c090cb040c84f47bd83461302082c0550209010e29b8535008651e2330c21b04b2212232dc78f004116ce1a28ab68a7b03940da453b802602aa08bc0f9022d08061a28aac83f71a943518a84838b33e466182a31a2d048e0298cb719e6314c678803f0422108c8a54045808a4f4a089c57b0af22a42080c63f2132212a03dc2d918e1011e03d8a490bd61a4c023833b2a1a0c9203dc047067a28d2023ca3511f207ec330807b0202044ca7d81c50d2619fc19c82cd030a062409180471a4a23f412d918a80f7044c0e2868722e20404089853b128253ec2f085310bb614cc29a807b0cb62194990846f07720e8429885330a7901ee089810104020714a8b807b19fa0bb437b8af08a77071429885330b6616dc29d45b38d0e19fc37c41138202198408985b3038a1d6c32a950519f1044e0fd89dd022516ce3de85b2928314cc29b821b03f9) (ReplayFast.packedGroup 6 0x13025f6c60725012f5636a84c097a705640ab86e4979302dc5a39374859b1ae41664bc782b206d24a0c3c912811d96028876503e12f0606b80c49747035c8924b8d81f24d825c5c5f50bee2e2a1bdc37b07860e3a5c4c14f0971209e23e86d5097513162ae88270851121e8ac80a50cae40121f9c0cf0c6e0d448da4143a2b218dc36d83b50aea43fc1f981f707de121c0a184c496ef1aac24b4b45807a00ec6a34b418c2a214c414844d23b52cd642787eb0d860b9ca5382db0aee4ffa580c6d522d52b6656c8f2b06c23c3256cc36d21b52afe0768f24928300fc92248a1829e04da44ac6a70aee15e437a86d31481219611c826690931d6ca44482f9e0a36c42118f028f9318042d490508ef7456402b913e8e9f229438e46ff8ea21d12376d3e325091a4e35194768d1b1b349d7465d8da21d44821424f845e093a313c6030c4e1972343c6a70eae1c9a33fc2912525198619685da8bd70cac2edc34d0bb517a63b3884a8bc318949ec45db845e538a2cfc1ed1335155e19791d68a6f0a3c0fe4535884e4a5a299c6a90aa914c6364832b23e1149e882873489d3184c31f44d18da6167c22a41cb809e072a256c32f22cd1156355875b0de90f5e30985f70cc90c8e27a91a085ab0f8c27691be84b70d14176836e845318042ab41fd8a52449a0f2c5f70e39078e06787812709071604680d515e247720bec05900aa17bc2f2826e82d703b40b5417787a64e4a0bac17d053a4ec20b5c3d5086e11ca09ec0ed07aa10dc9aa83b8824700ec0269338824310dc59e945f239d04162538136819b116c7714011a2321e3c00840c581f64d2a044c3c521c101261e490e08023004405640478456439a022c3cd08a6442c266404380861bfc02486910a6214cc29a867f008e0f6c1d08497240204ac1fd9055008a2e340c180b7038a1344a6585bb20a6015c02a804b00b21b7431c812103fa02246998cc11a56317466883c5007e108c22a4089912a323469489dd18f5011602386ff07b6176c2988535074217a420e86910cfe125c092812b0092031437f804707b614c429a83a10bb617a420e8045008605dc0b583fb02421dec05840458086011c37f83db0bb614c429a83a10bd210740bb816b0d22480482a82d50cfe125c0958533189230f461d8159041a01148398c35203e013c62383c700f5011637f83db02ee30f40218057011201141b58c428113010c37f83db02ee30f407690e704560db461f40478dfe0124348867f008e2e3424b812b024a0224062c5350a6e015c01c928f028a462c06681a30dd902260238691240214c429b808903ca010c06b85330dfe0f64839901f024604849958b8d05aa03146258c49186a311c61d84a9042212e2062c6ff171a0b5402180d70a6214d41ec83a107f614cc29b856b0efa1dcc1018174811314cc37f804707b241cc80f86910cfe125c092812b24022e3402185310a6e022408281e50189022602186ff171a0f64348867f092e14cc839901f0246078c0248531011203148b7918a8113010c06e803b0a661bfc1ec9073203e4cac024805501da0224101813c83c730cc6248c35188e041425480af186d05ae07180dd187904f60908390824741f469583d11a5d04860ac814b18f9031616a932b18be31746288c33189a31641e881590422037403dc4a90971011e02186ff24ba0714090822903fa03140238c5d18a2048c0ac803f04220e42023c0430a4a1bfc0e28229008e01242f085e90d2201ec0a3815918d6052c0f18d3318fa015c26883d3088634ac90093d30846343c1eb816b141d01ee02186ff038a048411481fd008e497409e807b199e32d203dc6ff038a048403d804d0722010a03dc03f00f60b540c18c84818b010c11481fd0dfe0714090925d18be34e4661804d02b200fc0da87ad0f62448c3b98cb504b6016412084d1018a0f4c4a042298dfe015426880470d22480499f41e38eae545418340f78d3a4522023c6ff038a048407b80470a490716043807709a1048634885310a6e48040f140f7808607f4090925d0dfe03dc62f8c5318a2085c01f83910247014c0258c5907a6134207bd4f5008607f4090925d009a04f409180f7191e32446428217007e438441f86b681ef4974021812103fa53d409e812301ee01340c28183038a0b5410b90e1107e0da435b8d0e824701346788cf519f2321c65b8211030600fc3b78c3f223221d2090c15902ae33ca07bc04d29ea010c0fe86870cfe1bec92e86ff0bc217a429885db0a6a04f41148185030634c420e83a107a6110c16a8121141e250407b82110c724384191883f0246108c41743239a120da46774121997e048465e42d5807e00ec61d413d809a010c37f8533224a06d412087ad0f66448c937842120ea096c870803f197e04f465e425b8406212465a4229809a32446438c85042e00fc1c841fd81ca316a090c423141d01ee01e803f18cd011ea7a81050dfe015426880870646012487980430d2214cc29b853524020e64092803909d207f404a80472a2217842ed865f0d0e1a44260867f0df614c403d812117de2fb42bd8b7680f71a1c33f86fb0d2213043308b45034e01ea023c087008e08a4090925500f508a669c92991a5d01ee343867f0df601ec176822880f7331c03d8cec845314cc11482e5168108a6934868d09520b5468e4121895a))) (q (q (ReplayFast.packedGroup 6 0xc9c34386f995060424515431d863a28fc1958329150a28543a686b2863b0c9c37c8a850e9a0c7237cc32f0df11d0e4ff916314551ca6543865d15061ca43a68753150a2a04176869b277e29fc36b931e8e53142431983550e8d1be6a208a1482f722b43b3869b02f629cc23b847b0cee22bc42787e1064e0cc450a82f325e640649b182aa82f723840bd92d909862944193901a8dc3085425c469780861a5a27dc4fb2401044608888b28a8301f417e44a18d82422c42792230aba128437042c98d3a210c42785410dc6072417182c885cf0b9c36186e48da31c9c3948683249116a61a286c906560a4c2c8cc39268e2274a77455b844a08ac166455187960e3a27dc33118c5017e14881fc801f0d048489027247d003630c8613241d002e007800d0016002402f84fa8a8b00ec06f90e08a870d1480b94c28a330cb4616410581fa041218ec50d06aa0c7226fc0d52286312a26dc1ad24fe06aa223c2210591106636986f484bb0cfc12e44098f4e1e121d5c3e329c213b483f429f8cda212a12ec32b286d046e2b3904c80cb1c1414f40038a8623ac00188d8800f1b5495c400589da48d2001c8e3000a001c001803f00ca15dc08d825d0d8a0eaca1588b103de21749d4897e87571d6c00181ef0a4625da12ec00303de263411ac6d1296d07be3ad94b8823700144734065800a239c4718005000e00fc3ad811b08d21814424932100ca16442f2862b2552106405b907528a23d347a5855b1e85046e001897f0bf6151442b9015179a2c044c6897b0c324582032c75b08d2212499092a9044218ac28c40078006001c4c188b70eb615443e485a922f6231437e839d2566088c83240078d520e7c816860925f24bb424a85af117604ac92680b70835001647180030bee001442b889d0a8a4a1446e88c1025e12541cf88ca800b238c31c8041007600f400380050ea22f3403191af07b639646c28c8503123e3c7968fe6800b4054308800522c223da002c00513a631ec197874e800b40549d980050af2254a003d0150006001c5e6902d131a4ecc4a4400790b6000c2bb85af000a001c3a88063023645a40f7806512f644c448441ef8da219743a888930e86242a08dc0630cba1d442d785770236224c4a6411b9292019601d8041073e466c6c288b91791001680a861127660012031c6ab0ea21b4437c4007931a466c8cc89b511262692002c85b202a001c002806500c61b14a15916128ba21fc43683ab0f9607ba001c7010bfe0f8c204881d0236184422385ff0812207480a84ed10422294a7794770cce0f8c422866b09be136c00184f1250a208c440825d0eee1d3a001c00500060004a2e8169046a1ea23bbc7510cba2f348a7857727ca18f4226890a8e9f26d43fb893e84bb0f8c27685ff081220744228821114a51dc33584df29de208c44080050006000416a81690f561ddc9f28577179a23da08dc5ff0812207c4218545103a2114276874f065e239c3ad825d0996416427884f5023509763ad8931118a15442d4917b073a2c0437e92b31172249c17c90648237046c4d289d304ba278a08dc65d0da2046c4cc4c8d87b2322e0788472990f0f6423948d9a74a2362640c22305f92316238852491570cac1a09091115a40943b3871b0cda22aa42fc33f22a11d3e2ff84ed0e9e10222a1c8e311e223ac3ab91b1271a43bc47388dd1196150c42b885f202a208c64088d10cba23dc9d988c4990b00ec01f80411e924abc6c2445588aa1a2490045438bea150a641c3452169320601d8041080f0f842fc844d080d31fe44990a121390d3e1d1882684bb16a412e426b869e09aa204c03b00820f8c27684088a8700fc02085790a8531f61cf849498f717ec8b391470a891d3e410874e8a8b00fc02086a10a8931e601b81bd081e0e8263bc2d728451bde8ac86f68837456420d47dfa2b21f7a446d159111931d68ac91c4891745642454c71a2b2509a1d9d1590765226e8ac889a98df456482543f5a2b20fd2636d15923e931ae8ac912e98cf45649bc4c65a2b236d2052d1590149318e8ac91e8913f456444f4b1ba2b22c6a630d1592309317e8ac9100988f456480744c3a2b2429a1f7d15907dd0fa68ac83e8876345642614281a2b2415a01cd159007109fe0a7807a84d707b4135426fa94e311c447426ba112428487640238c52118c2838143219a033c2f7826b04de459413f82810762008c0a081b098bb14a4352828f110d316e846884a808b053c25484230089017e01e805e8113014c044401181ba004262cc0dd25fd315e14a918c862b1b1c18a4c53807e4452628c033206d1a3636194a486930d24346494180a625020a1c517028515fe387857e989f17ec94843838bca0e0a0bfc17f205d1c5e34d8716989b0d24a394c3d8d3a30f23a5c1492599189e3a586268dff1b4437f450f81ae4d1220bc355082d0fc628783f0989703548ee42c98d720b22428c6b910a1312635c900685530a4415446238e0a188a623c69f260d310e34f9228987f1af493e4c3d8d7a4e7a61dc69d274d30e61a293aa8033053c00c4c378d024c1249dc5f9127530d63a991e49867450c9b8408981ca0222616c767204a0a4496e85cb061d309e9cb910c983b1b1c9734c15866a05e2606c47d16ed302602d80570daa4252602c5d90bba110a5fcc0f902924b225f7c67b0d02) (ReplayFast.packedGroup 6 0x3b2c28781a11bbd0086440889b04ee09ec097836d1c460d8479487d7054222cc75980210f1a448c1b683611e5222dc4548c771dd122de1ac89f300c60bb450148b380421e4c3bf81871ade02ac046819b1b7922a612082611b7a03649a2489b84ee09ec1b0836d1e523a140978e230542054c08f878d2246065c0d08eb3268a36f244ccba31b312206a068f0b06d63eb242dd21510931a5490048239c46072c742481f8c0a24da40ecbb5067a2e1a400c10328f51f2e081815d093e05123e4cf091df20d9c78b47ab80a6014477247a98f521eac10a82071ead1eae3d48f4f04163db23d4c209042e084c7a947a7a48202e23c2cda3031236323a7c6db09810bc617882dd029e1b923a1c08f011a369a3a0c14b029238521d2c3a5085115561c980388a770e5c2aa42c3832e0d54161833883ab1d2c3c9877f0f7e075c0ea80670a751ca6341869509251bfe0aa815902b6385a37cc03d268506fe2a681bf238d1bbe079865707ba11ca24cc54d20c10ede1db91cf09021262313c7012789171614883290d4630722dbc45b0a63142c28f44fd8cde18ec63f44fb85220a4c58244e78d921b143638b7883f70a440fd44c395ee0a4c58340e181c2354406f8e3a81c303840738d4a806b4c0c021803488ab0f9c3178442843f016410f924c889f184c3108a008693185c30a8611159d0c56232846124990c0e2ee85d900aa016c22442db819e0c0a0c5c1950315098e36482da84972c341478b5483f70a3c51041d183a228fc0b7806481ff1ae414a8333071501960fd8a85271a2a0407f81d1147e0d444ff8277050a0d245438a2b276622bc3f588b10c261b241318a7306760cd434394df03224e2c24e8a8305fe28547718a510be60bb46e48cd722ae092c03241fb8e22074451f88e103f628ac1a48a87062a13c407f833b10d622b43b388af0d92098c53981d1147e1c0c2838a6908ee537c50a832f051e10ee2e2871883f707ec27d8a14862b03fc0e88a3f06a227fc1a48a87145642e44568767115e1884364831514a2098c539833b0e0610ec534847729be2854351832f051e17148eb443b8fee147c50a8469250a2a0218ac349150e1c441318a7303a228fc07f84ed06a228ac4ff8621184e0b540fd943284c7074451f8349150e2384815900b2706130c27e8a5d14a213c41938a690c3e1b1c1318a850bfe19940fd8c711429098e31381d186922a1c3a78349150e1be451586ab06922a1c54293a514e60cac18480ff0676238414985a90a620d6427681fb14a228543fb92fb025e4804959849514d22974021868f0d2a120c24083150c3e0594836818f031a08b405a840f007218c41318a7f038e31fc15d941c836f1a8c196948a82f70a5c0f040ff945603fc540843b142a113c54281fb02f60d245438531147e10ec50a81b708aa29ca0dbc32f051e0b941a48a87068a1b2427388af0fc21fac1559289133648cc0db820503a24a7c01044e786922a1c39990b509ce13d453f8a5d115229a20bdc44f150a0d245438a2b01fe2a0421d8a1503f614c451f832f051e0b941a286c915060bfc7d18ceb08aa29cc0bd8733216a139c27a8a7f14ba52ac534417b86922a1c38188af02f6222222ac8e11135113e07f8a8114560d24543844f147e04243aa8a82889f03fca428a80887716dc1a48a87147e042454188e1061f1d6c22a88c524024b4c17d86ee81ff0d245438a2b068a1b2484988af115a20dc812876701fe2a149428a15242e28fc14985a926a60cac44c830f0fb2059411685d513fe525453984ed09ae294409787f724024bec021818d092a29a43478a5d239e103c3188a7f0cde0ea42278f1f09664ac472b40ff81fe2a0c1a48a8714561b241a290931162184c8d88a510bf246c45288349150e0d143ab8d2311c210ec51f889b14e6019411693c088770d243a78a8681ff03fc31c8a2b06922a1c0848a3f0dfe0bb436e86c9068a424c4568767150a1d7494293771f7a28541939407052a4694a3789fe81ff0d245438a2b0d920d1484988af109e042451f86ff26d6163490982ed0dba1fac45687030876285417f828f246633ac44380ff094626aa37fc69b0d3e2a1421d8a1486930d243a88a830dfe29fc3c28a2a8dff0c7436cc50d16b90c761a4874d150a1d44541869b0ea6487439c831d0e32227481f8355147e53543a14627947e238444645b7852a4864198823d2519105e34d94528693143420b8a3f14560cf437f82ed05261d0453f85b7217e0d5c4ff861d21f631341a48577065609c43138a848b6f105c51f8a2b067a1bfc17682930e8229fc540857d21f64ab44ff44179456437c4ff872d082e1ca452e44178dfe1b743a0874506aa105c36c90bf14e629a427985b68dff1d0453f8a831672453c54089ff063a1e9c37f8a3e8f4f09dc1278a2a8b6f2a0c53f8a810b6e400a3c2c74d0ea62a14540869b243a0c7417687192366507a3a7c785274a29cc1a086b10d8e13d423b938d1502184c8b088b1115a214c85490250e9e1e9c50a8291061e4d1c33c85d50d3e2a0c3ab85210a4a142c2258a5d0cde18f453f84198aee10623d3c337281e40c4528816507c613823c2ca2b14d211f41a086c902122a0c3aa92011502285430993b306520b949b2800f115e22d413d87eb0ed6200491945138a264ada3bbc29106520c3a3a7c32b150a)) (q (ReplayFast.packedGroup 6 0x399471488c11c06038c9af810e80cf061c04b8199077616740ff8067042a038c1b58fed11ce3a720ffce1d06d63942033ce811e5e419c79a80f909524d6202ec12f092a0024292851f25661fdc0108271054218e42a280670326063419b82bb0332067407a831d03fe07e42ce844900b907fe15083d3107e24c20fcc1f90501019e00485452402120c240812f092a147c95987f700420a840ff82bb2062025c1dd859d0332208c2c4803d00ce05443c9827906d63fbc0448fe88b130dac729456d85761a3c021807500fa0bec1d888810eba076c39d8c788777016447041ff8012151490084830d2a1a3c097849500861fdc31c82cf066e061c0ff8081010a021c1e9839d0732051430680b90776337c0179079089107fe9008695025e0b3c0c383370012151424184950a4a147c95987f7004218e40fc81ff028a167422483ba8a8b038c0738f3688930a8441f88228777399c7118e0f1c0e39ac73080e713b907fe31c812f004200243fb851f0a4a480434a82cf066e061c0fc848305420a0406980e9028a07fc41f831da0ce3b74106889a83ff388c7078d99118209dc5d141f985f614343ae41d7823e1d2c0aa8ea6818707442c385791515019e08f874b02aa3a9202ece071cd635547158e311cc2053c06f83c718a5005e06c80df1a7d0026004846108b61fdc010815305660aec09786b905424acc90084950902120c1d085390aa617642ee85df28e2030c0c681ff03f200f40ea801700ce017200bc8d9023e1e4c3df8017042a075c0e583d11ada3dcc76d41d783ae39ca0fcc1f9168a384c6fd8e1f1a8e388c10881d7009e0f440a780df24cd07fe2408055013a067421b83b10ada0eec0ff81c683f323040718421063a10cc0fc82150892013c2a28d951a7a365c1e8803b094e12e22a2c8c101c606d413b94590f5911264608e051a8a36340da83d10076013487141f981c635546cc88b715e24e1a061c0210fee002423284612402120ca38815305761ae4097849508b612041d085530bba176429c92b308420c9c150818701723b8c962808b0186075446c811f0f1a1e4c89187bf03f2085422480d903ae36b2224c421018236ec6ce935f1b5907e67598dbd01b249ba0eac0e3107d030e0618e251bf6382c70f8e230a3a03f41e889ab094e3882061c42101c623040ea859d043a07e412084490a8a043c3c480c31b2a4d7c6c745458f0a2e8c6fc44499132383a0eac42108921474454413981f204e200bcedd1d0a35bc1068017039500262c480090fee00840a982bb025e0a8431c9201092a12041ec91cf190e0e8406980f10a720c7441f88d9023e1e4c2a28edd1d0a07546b7454591b200f410a80491e62239c73f431d9262085445c831d0a8a14747048e6d1cc624dc7164545918222e410a8941009e25246a98545021d25260278949007609fc25c84a71cbd25066fe8e011282043a4a4cd491a9e351449bc03f04fd16263fb85890041242612481c48b13057c86e9200801300843fb8467025e24240c68927205a0fec35c815305760cdc19382a125660edc004827b007a24dc10a858911b2047c3c980491e6239fc9af8ed88b13085401e8151023e1e4c0e8877f0092162491081cb1ab924de4a48edd1d0a3ccc79e820d126d25260a8811f04f21e4c3bf92211b1636246af8937878e072a004c00901c6037c6a34009926222e410a846b07f60c7446089370012398c6ab8e091cda24fe01d827e801318e428e80090eb924de233846b0dba0be417d8c6f0502012c2b9800307210026004809d287a034218ecb451c3e37ec70d827f809e09fa004c2150c7206c4a1e81b5231e0c743d8893718f600243b949378f5e1ecc88c80ad1aa635249af8d449263388c7038e6b1aaa398471580e31182013c01d83c70952083425c492782be22ca484c12f26250176034805d11b9239e1e881ca91c3319401c81bb059d237646c811f0f2643842a280d91a7d23660aa81491d0523060a581591c0922e61e883c91cb922de6cc808d1aa9208e82d8f3d1e660f1c41148a99c2238247368e63250e366a44dcdbd01b2208a3c5c277117d07ce00f821882a704bc0c9818f012e086424a404980a60122010c1f3004218ec0a98f05232604bc724815105421e2a41fc1510f17508408f41f382a618e4010883f113604bc0c68215054209dc45488b703e63c1c0aa83d1023e1be43c980090f1507ce0a881f3021922de70b83651c8e066c0e28d929153226c6a68d6506ca4ac46bc81971ab5226e07180df1ac920fe41f812f0542061c2a78f0d1c9a3b3407182d08a9f0cdc09786b92566480434786950902153c166483f825e226c0c94153907e054c150811f0f2e20d41b680210c761adc79a883f02a60a8408f8797106a008435b87930efe0db409786391152480424a8d6d0d2a12041ec80df059a22dc1d081db0156022c04683b100aa36ea45bc0df07f602c2459c10b028922a609786b911360cdc900868f0d2a1a2424082cd1e7e153e0788043092a1bec209854f0eba321c3198cde913704bc35c9215031e1a5404b821909352206a0781791e3920fe1b68021025e1ae495986fb1c3e09ec10a815b07a21b7c35b883f11d623b48704021825e0a840108f0b1c96038c0a8811f0f1e1ebc13b83651f76220497f8e96910304bc72581510542047c3c69123032e) (ReplayFast.packedGroup 6 0x1540ce851f01da0f649264019825e002405184950c720a5c19b875d01c2151418e812f031a480423e86950d1e4acc24a86b9054214340b6851f07b249940d8873d060a0b341dd904d070a1ea400c84270aa6236408f8ef51b5e358c77d879307a2048a213ce411b22109c71c4019803236bc6b18e151d5e39da00cc0190aa7054408f90710c8900667178e3d1c66352c6ff8e3905ae037400c431d863a07ce1ec81f28a8b04bc95994d505090b0e7118e131c3e37ec70d821104fd038631c80a3052e0cdc3ae9201090204bc959849500121ae4150808500fa051c8028545031a0b0c15d815f01c20e842a985d90a1a147c3a48c8703361084348811f0f1a1e3c89187af0c8a36bc9c38d628d23390c7138e411c7a352c6ff8e15007e08441e884a701ba013c25c40e1825e18e43ae920108fa1ae400482a1076d011671e8e3b01c237fc6c880451c710ede1fd818d25665354286816d0a3e116c1db80d10692047c3c6878f0f321ebc29a8645836a183e06e80d71a8114d677a8e77171a3bc21a4ce411a96364429a8e38858704bc31c80a3052e15140c69005028e01d404283370eba480423e848309021a5424a800905420b340b182c30742076c0b6803885870c9c959849507f640b4830859d0ae6535428682c3032a147c98d844b0692183c08f87970ff63bdc27785f70c8221e43b3916726ce2a0a307ce33277238da2a2c639066e1d7405181870a8a057c3078ee30a1a06aa321ce3d11722fc471c460f8c721d74097849508260c722ddcdff1cee2f046cf456d9d56383475d8e7124da4ac22a7cefb1c8637545e08ebe8a8b153c18ec50d0a3d0a5e9008695025e12540c9818f059e025c14b837d01030c74040839918c10df6097802900e64a348168c60863b120492683b1016e076c1d04297825e063c0c9809724021a54167921502a61254042856d0a3d028e0518297045618e4150812f00121bcc17d849507b6148429285bd03e60c4e18984e6852f04bc9008695059a12542a694db00520f6c2ad86390b76418424093732566028c606831d050a0a5c9268c6f016e03d428f8313833a063214bc12f00fa18e405186b9181a1f5c24a92b32402120434a82cd26e6153483083db0ab616eca6d802f063a0a140318389052e0cdc193857700120d642db83b701a2107c189837d148e1514502833f1c6e3bbc5e08dcc8a8b3ae475583631d690c4e1938165030e4aa4225860f10f221dc812837d148e0c4c5798c3915750df62fb873b03a10c76318857525f6473a14bc12f0d720b1c90a8695052e126c2a694da8147190c2a2831d0c7204bc115849507b617041be80a28c8718e409785450c8608ac80e84948c870c7419b86390eba0c9c2a282e30aee0024286851f16ba112c19d836f1006214c307c6450b86190a18ec63906391516097863924021a542a282cc820317dc34d81008abf3dbc77e83631f19139e6eb8efd1c8a035c41f42679bae3bf47228bc11d8107fe13b89fc801300240ff90488133184ca5884e72831002600482670d2204bc24a83db25ca0bec11581ff0d6609c431c85210a4a07cc0c6819f0132463c3c58c6f04ee3d044fb84ed13f90266004826704561a4417d920103fe14842928153025e12541ed81f3031a142c0ce82bb064e120495e844b08fa1acc2bb809909e209c40cf91a704ca183c0f4855f153629bc5468c7f14c5157e2fb863d10f621e443b908b0ece405438c866710e6157c54741f381e207ca3c2c3db06fe05dc2cc83b88d2304bc24a80090c72099c1ed939d063a0df40ff80a281331a54a008098814704bc24a85210a4a4fc42858c8681331a44344868f0c62151c1d880990146063239dd1670d4249d239cc27714051c2e13b89f88c5b09dc4fb458994aa1134530445384e2114a2a3c6312311114e8c3836b06ce3c321ddc689299a43641d841ff825e18e400482670de60eec19b875d057607fc9729201092a4acc23a83db273a2054a6a918f031a059413b8a0313ee27f434d83aa877718e400483bb04cf0024097863904ce114c03185458f8a1252229c12f10920b32224c15111b10f4e11d919104d1099e42d83370fae00242bb8271025e18e43fb9201092a1a541ed82cd0ab6153483081e10b7606f41e9863104d2107c133927f239d0f4e31c918f189207420ffc0090c7207fc37983d3066e1d74385812f008608ac24a83db203a4e74316837d0a8e4fc466f43d3801207fc31c83ba81b303646dc43bb8de60c760979201092a1a543e282ce83ff216c19b818703fd088e2df94cd249907fe09780430012480424a868f0d2a156c16685770c7215341ed81e10b7631e4318918f189201920fcc41326e5075602d83d32499043e0979201092a39ac23e814f079a133422984a90842473c73040c98e16051439c92ce80cf088c167405d80b60f4c8e7924d019203d2010c03d042a038c0a88b2c801300240108271025e0a8431c87f72566147c2929201092a1204241805d0c760854087819900ce064c19b819d01ea0c740fc859d03fe00f40ea90670f5623720ffc8b903fd0c7610a827105420f041e981ff007a0754740804f11b907fe0708d511cca380c49f8e5a821f4804241812f092a147c3fb818f057651c410a810f03aa3a048338f351d62072c9ad80d9095236e49a48f2e83ab0a840ea410f9c3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ae095812f05f908ee2d685ab2499029e11d80a6926f518c7b38f2306da3e1232fc36b06d23daa1adc5df0bce197a163c35b1e1e0b1c77f49319fca3e041af8f8c90670ec48fe80388e7b20cca8c424b8e7a092a0adc14f02b5239e1c08d3682b7056c73c48e182ae052c74a48dd9ffe3aa42548ffc91b311dc1f2932291833b9c79848b98d12124a45bc3c91ff5025e0788096829b053474148b3801a1cd2454c69d1115226e34f888a9133177c134488b8d7a4b7c37148858d3a1b8a440c61320761382246c2910652123202fc70700bd21d62fd86648e830bec3a046f58d021a2437a485ba5a61bd241fc649107d0d6e42d835d06b63baa42dd3eb06ce3bba424c6ab23f9102607e8408907f193c411c0f119bd202e1a28b548f5319243d447fb868e405ca2e47ab8d7a0d04148949320311ea632785f08b771814a3f85ba8f1b303ca688c108f130bb41798af88e9330bc5df801d173904fe3fc813e8883015402d84408e8f1c0c36291b721e91d1619f87d88e830be4926471ba1561c6c44e8845202a222a2a1c2e50a851cf6149829115f91cee2fd81d08e3f17d4986470d8bee22140f2469181221a42374cd9d048e39d221fc3ef087d04de3d687af0f32446495281368dcf03f4997469181ca30ca347c61318b515b60a8856c89bf09c426f43838a1a0e0a322c5fb0e75190e3ab852080170374005410582b2041231ac2052539186e1988c508273052409c453b8d6a14ea307c5f9240917be0278b888bcb035c0da42df829e0b7a2ddc6951635131630d84c48b3b1a8c38f456d81ba45122b5c61129d5157e36d8c7489171c3424545558bde319a2a9ca410af22ee22a7cad90abd15166ba856b1b9914d61e483908a1f035c0718dd089d71ad496b44e79492007451a44df8bca17bc8bf878a870f0e1c7b58fb906ca3c22241d093212e13a2229c8010355112613b89fa884f0d640d7422181c6035c6e9417b844205ea1f6d2db0c81079e2fa81d082f705ec0f343bb825e0bfa056c0dd01590ede5078329174d0e0e1aa87450e8e1a2c917409d8bee22144254017802e02721b0d15524bd0c6e06b80dd1a8501ae7c68e8d1eaa01ac72242b3863603661598338802f038c00b4019803203621a4c2e526ad098635387268147114c051421f844a474a05cc5a72499025e04b80b8814f0fb4053410d902a043486540f5843e098407a410da6520e0a008c01102190b1e1b08eec82f705ec82f426787d215541a4417b82f60b1a10dc267043506c61aa81b087330b945b7438d8dce199c3744387870e0d841b68f26870f3e241b18ef8870b286c1768a0886fb09dc4f8434980720ec41c3426784ce3ecc1af8fa4863b0ce40c740839de6020c1b683651f65090e12181c486274f547d042cd8c720a12161c5f7295d0a5e2fb9319052d0aee60d84eb18250a5e351884a84cf0d8c1b48fda810302041b2836d1f75086e7908f0506b63c4200ac4030029076626b81fe83af038c9a54147809e051a00cc0e30031066e5ae8635234d036606c801882a7039406b8ddc81b3039c06c4015871a054c02087730efa100c9bd80152379054e3be880a828f014c0288e868247016410d924c823b01341c8410f83323b02064c03d268101160728044803f007c05c406b85b201aa051cefd1f020da47b7409d8c1e36bc06a8d6281073d941b18f8281033db41b18f8a80cf052c26f405d86ae06c2022c0d71bdd0066939926d1b9d002605180090c72006409792b30d721bec17c82fb01020aec198920108fa120c0a286f50dba12541508bcd00ce020c0c68123028a027402e80450aa6075c7698efa813b051428e809d0aa63bd473b8ef9094e213204ecdff0e821a42041c49503e6061c041805501d23b8c1cc924c8107153c28f850b035215b48e783590b76090407e8643023a1e343c791230f321ebc29a92ff0a1e054a033c2bb050a4f3414580eb271e01cc069812f031a147c900847d0d2a1254150816d0a160ec48e794010006019c41f906711b2047c3c987970efe20d42698f391b7635b443a8f3480cf04bc03390670585019e09788c1036a1ebc3d89119107a019c45c84d31cca39a46a988751b29019e3d988330f6220f40978e671c0e35547378401021d006609792010d2a00640708067092a002415080830a420c4c0c381468107480434a801900ce0cdc03f812f256618e43ae80c9031a020c04e94d503364da406840838c720024051801924021a5403383370eba032404140459c7e38ec6a584010089075e2a990671b5e39dc93981ca810704bc0c692010d2a0384041807f00ee021c23e92b3092a1ae4150850d02da147c1d881d9059a0874459859d038e1e0423983fb076e11241a440c9825e1254064850d012a086428f40c9a4021a540338187010611f435c80430191054e0728dce819314340d580c9035d038611082270599019e0978067242902069008695025e12540c9818f059e0df404b80808033038400c812f092a002415086390a4214940f9818d279a067427340e18032002409782a10c7203848028efd1c8a35dc06e883e81c304bc24a80090c7203840c39005028f149410c809504cd03860a392010d2a002409782a10c72054c90a82cf02be4abc77e8e451f2a075c3c892c2803304bc24a80a30c720a5c19b875d01c20c740c680190247) (ReplayFast.packedGroup 6 0x130638784e5149a18e42e9833514461b9445787eb109e22344c386d5068a1b24919813108fa2bac0bc84c10e51223652a8c15187607422e9c63914ae00245069285113a405437244e58ba6292c84e88ad0ece127c27245d3893e40ac2728a4f13ba2272272c1070012295c9428a0c820f2d44083833509ca174c3438c1516d22d8c61e8009070b0bcc1c245d3949a041c60a85d308ee233c4468a4e8ba7293436384e516a2424c45785d3130f002450645d3851e1c0c0fe81d089cb041c19a8b51149a52cc3638987111a2f0c27a83350e6622bc23b87030d0e30545488bc50a5203fc58b8c4316cd03fe0b780fe820f28dc2e984e5020e294a2e9ca37001213965068b51149a269427292ef03a113963aa82910652293436385d300be11dc5298a4f149a1b1c309800f02ca1d5c27249a58d8e1ac452a867985220ca42e987e10d3e0bcc4d2867896a30d141a0834716a20cd43f28aae968b1a6c35e94548ad70f442b54af982de537a14fd0250ece0a7c3a242f1865608bc87b903f0ffa1fcc42787eb05260cfc57c869b25c64dac178827504e64f6a575c6d50d5611f434b4abd8f722af2574cb11003a2bfa257c6c722c213d423b84ae95cb1a7c571c2f316891d862ec86070e461d841674645865e1912570c4f10a3d044e570811315d2161c5754ae195ca2b845714abd84022af2205c411081617c2162c14f05892f8e25484a71f85111631484448a4f18841a38526958b0cbc509448982de4eda21fc48903ee10fa55ecabd067a2b12405c34110152f7e2ff8a4e97af2ef45618b5b160a29025e4c6c3246129ce5398a3692930cac4a44bb997be09dc5684bb588fa50fa5d8c6cb09892e762bb809894a30f1c2a5404380862942411c04310451ea602187a8907f010c41f4b9580864b423d3c0430f4d0f4e02183d2837f010c0df4b8d8086337a2bfc0430afd2e2602190d0885f010c2174a698086486a3cfc0430f3d22060218cdc84ab010c12a464b8086192a25ac04309692156021905c8be3010c2f847178bee52c2372ca532766288a371c5ff14b108a635c81db04511b8642a92368d7f080485a8ab48ad71b8c37086e485eb1afc17a85850dc5132634680af24251286534888083731a6ca3b88a3109e229442985f70e0218442be8c210e2e15ac9f7941f0942132410481b885a71a6ca3b88a3109e1c04308857d05a61c5a5c3c613211a0792440c6bf11012cd65b5931717012206308946a8fb31af4371461d8c3a1f621a6c3290699110627a8880827f188409f443f888210fa2d3c6570b4d212624088488fe30cac3f847ab86521eaa470c6bd1669095e0ac88e083eb18c40fa410da32e043207ac25701e90bc636182f08bdf129c2f74b838d561bea13fc3c704fd106e304841a96fb08ac9384b7989f213d44c94b6fa4a64a0c50e48078a0e2002273c3d1226d115e2738a98881f0ec424b43c5878a0eb4403845682b743c435890ef238105360ad88e1029a3c1a126c043081d0926124824c968b1af498486e48093082c0244b358d862cd25a0d3cd010e523a06ac31b01aa35c259cc3cd079e3f2a20ec23b20590c9695d841d18be0c9259ac6bf1729092612282488f7b3d6c7b882471bc51ce60b093808d031ce454844bf8cf61a0425f42df809e0b7a3c4c7bd09751b360a082fc87331b343c4839882b705640ad4b3182ee12f2596c0b927b92ca61a286c9225247ca05cc5a5017113060bb84c0849309246e2420186820802570c57d0b0e2b82590c37d143109361268dca8fb32bec1768b288d9b1e24590454180fe1502207c40f0929187617282f316f907b6366861d03d90d3635e82f305220d049879116827f0d3409f87d8950f15dc54346a99762539c5ac42e78d3e0b9a2d7d32927750e6e35485af0735220623b888096372c6c27b84f5179d2c6e5eb84f917cd211e23b8846959b2b3427a84f7159516ce1a385b2960b15f4176834327e619b487d4af985da2be2580d51303a129fe53f8afd05da2cc22aec6c70ab92be61a1836e95e31fac4cd4ad5868e0d1455941ed83da0d0c14782e50fd92b3e5f58ad521722dd21dfd103077d2a1e81682ba94ff0bcc53f4a858c6250b22aec6c90ab92a0e2c381d09503184c0074a7f96620b945c14a7394aa042451146038c061d64392431189ee0c423a3c52b0e8d29a68dc941e86230f941884a5da23a44b22d3d23d01490aee15d8c1683eb07d42d393dc93a70cf44e94a5182be4b42100c3470401157635e8b7c83c718442be94290aba07a41d181e293a71a6c4e943118ed2534c1884a3f960604245a54a2ba98e2f8a50ac6bd28ad27fe3fa874493a70a4c4e992e293c718c40fb857493bb4054a3349d3a08a11e425187e90d1926d614982ed10bd26ae1478b3485a7507c16984a0931b18244c649a588ea525a3efc2e522bd1bde9eb863c82fb1bdc1a890d102fa1f7a4ccc48123f926361cf86b5276925fe7f98e9f094e3fda4a0c345128125ee2fc8b4092ef1134a7444c58752131246fc29311be098a4a9d16703a104062be810092770e2449d46278d46189a4a6c6d30d524c024a4c2ed1899211e1f28846850708e414148898d9e0a4c44449418d464dda188c34106221cd249fc31906b11f262d687c8838f08f414d81c68cbf30e417291168b5b197c7d5836d1ef9035618d80d51b7d)) (q (ReplayFast.packedGroup 6 0xd86319851b06020cac2fb83610c7e190405a83cf01ca055c1bd895912b60e421bdc2e513fd0d862e8861121ee2ae4a238b90863717dc1959367250a27fa180c32b0bee1c1c30b822f067e0c0438c86690cda0d843a280bb0fea214c2eb944307be426a180c22f0c2e1c1c452889d0fa6214c81f846d288619d405d844b27f90b5e195885f06de19b42f487fe85a743dc55a41e38cba0b5c0f182d303e640ac93c8009277a0aec55d8919122e2b6c56f8aab067a11dc194869f091a1ffc448837106de0bdc173827904f6131c1c842bb8a360aea169c51b15de0aeea2780cf00ba200495941e384ee07cc32e81e317320d240048b4a83c7197412081e305ae07cc93c937d05760b4c0048b0516850aee8cc902b0cba146c31994cd0dae4df419f8277045e185c120870705a6002428f829305da0bfc5998b1908961fb41f185f9288607a443c856f0602169c66b41e38cba2a5c81582d703ce07cc383851b0c6649e418d837b06ae51140f1917505762fdc5c98c0726d611dc149927686f70c6c93c870705a60024149851f08960dec59d937d15cd0dee2948c3b112e2244429888728862b7c23b8ada86371a7c34e800916750b5ea1d81f3231e19741698a9705da28149ab800914390b4e5cc8abb26fa002458142b98d020a1403541f380120a1c28d863305722c4c9d2865d22fa2ef40f9851f1742112c2fc82d314822f5c1ab943b24f2078a169c28716b6146c36b8b5d287a0cec56189ab10f6510a15cc2870a36197415c8a410dae2d74a1e833b05ae0c6c28d8b5d0676282c94289ab11450ae6143865d05a650ec28a833b05ae0ae418dca1b0fbe2b0215cc31b0afa0ae216bcb5915ea506c55642d38c22197428d82d316b22bd4197857d218e0a5a169c65d0a360b5c2be82d305721a24a1e831b960a2a7a16bc2d714361a243ef943d15810b5e3808bad1436505494286a30d52228a169c57d05722c2ca0a82d3161a07cc2768b0685735094a5341e383c6422c43d80cf05724fbc11694be857314ac308857d03c6218c845830110f60f7c84242878c660a1c1aa851b02de06b40d78801031a07cc77142a78c2a0f84226842a854724f41958920840b05bc1c141f38a124fa20f0c7f5116219ca0ebc4bd097e11f4a5191c882734e2c0bc83a0816b084c10b863e814f1af444640898d7a19e203dc0b5014d018694288a70ed6227481f832d052217dc19e82e5282e40e41b7859d02ce075a024c2b90f3d011633d88b8803f007c6f281391bc201dc02282bd1b35011609c8de100b637b402b8da500ea01dc17e82a10a72213200fcdbf008a007c6e180770052077a00fc0571b4a052c02d8ded00b2371c03a8077007e081400f8de9009201846cd82a70f2607cc0448dee80c3016c6f680571b4a060c5e28dab183a37ca024c0591b8e081401f80571b4a052c02d8ded00c20c6c5e2807b1be5007e02c8dc7040a015c6d2814b00b637b403083c3003e350c18d900d080637d200fc01f1b3604e46f080770b55007e02b8da500b637b403a807300ee01e400f83fb17f1011602d8ded00ae369403a807300ee01e40978d9b00920c6c02281f3003e0fec5fc8de880930a8402b8da5025e366c3a58793101e1e3c01e814b00b637b402c8dc7005201840248df70546370c16b876f040e01ac3df8de906f600a403b81e08f7f15349c842d780b62f146f642a38542015c6d2812f1b361d2c3c987bf00b2495c6e3413980b2015c6d282d7106a0a8c49881391b352f161e38df2926304bc151805900ae0b5c48f42a3805201dc15082a303be370a151c83500ae369415282a31b3637940c481851b7e0c6c8088daa906b015c6d2805b1bda14e62548df28273494409c437b8a720dea153c2a70e951e8e3d18799106a2f123e5c7cb0a951e9e252854a823303e408c469182be4e22162c1611901043e0d3854e81f705641e8839080d701ac746852101f6201c72240fb80d63a3477e8521181e4d2c07d810e84bf05443484095907a1332035cefd0a4214940358f9d1f1e141c2198c1b1f26391425482c480d7010477e814b009e3e7c7ce83cb00d6375c06b92b1036a152c1c88e450f5e1ec42548203182220f47c98d77226a016c1ea80f1030641947608f6f05de4d72035c5211f3a3bf40988ce3033a03b421c8ec1182e02bc6bb849f0952025499e8f93034e0ef4318893100d6097c3d34931831224c2610c37f0ac9306e60d8d7703063b042198f93078e307625480ae9837056406e8c17036a3b043d6819d2246375c9c38421239e3e4c1e384a90a95305e7cf815901ba06d43d78c111f1e1e3c3d68799254239144038e8d01fa40449b0849f1f2610ce21991ce98230f2c9bf4c0f81ae068c6eb4bf186fe4aaa5f1cbe31f811bde30b857d0dee51b25f5c74d20912f9e0048a90800f001c0f78be702ee141c4134be78d5647225e9c0e528692f163d684cd00d206d20b4c0fd012205a25e1c7af0bc92d8e07e82d902692d4602680dd00760e42527c6370c6241d2282c5050a410b5e6e382d71b4927fe0048a1a85e3274c17842f797a60bdc1b849dd884a15b24d2c05722ed0d8619f83610e89261e3648664919f40fc80a832b09ee530212ec32b045e0974334866d0c4627fa186c30d09c122361a086788dcb17e4a0445d382f20742272c0d701ca10aa080c6110201) (ReplayFast.packedGroup 6 0x564266884110761f043c79351023e152c00c815301ae0bd432a85be85eb366415f8dc084af01d402d805500ee0c14417404b804a147c013813505e20bd4041807500ee16142c1830500b6012c02a8057105e095c0a9839085eb22f43ac88ba85630bc409a851f004a009c04184f121ea22bc42788b110521864362807500b6012c02a8077056222f44d1893d0d3e0c1c17a82f325e60c0480c882f0b06053c1c8850109ca0f944e142b18ab200a403b875912720bcc8d682b113950bc628f8025004e020c27890f5115e213c36288ef0afa002497988c28563181c35793c2826b147c012802701061c443969413026a016c02a94a911a904d6012851f09e2009c87a88ad215222bc41b88b11052186436282f1215e0f941588c7f08ee0ea43379327096612bc21683cf01fa053c06d8459106220b43ce9123026a09ac9a242b1804e147c01282f1215e13c487a88ad01061d9c15889b113121fdc8cd8a1b095a273a158c51f004e0bc41f290af0a3e009401384f121ea22c442e82b107061fdc46b42b18a3e0094013808300ea01dc15083070d36147c0128027010613c487a88af109e1f8445888290c321b1402d804b00aa0bd419782f325e60c0480c882f0b06053c27284b9039600fc158438380b6015c494892317de47241cf8389126615ec2fd91ba85e3140446d40838eae1d6c47484f121ea22c4433808305e20e0c28589a28707224c18dcc0913650bc6178898b181226cc285897713450bc62bc92f713a1020e27890f5115a1d9c0048081a50a230a013c51f0a1a23f2012c51f09e2020401287590ea61d6c01389a713d227bc27f90e906360bc2013c75b0eb213c402d8059004e521c31285970aee15d433d86890106267c4d1894f0d36530c92c936a810700ac03c90e92381009e4cb89d913b613fc28190e90d3626e44d692bf13010096040851f09e200943a88757004e020c28589968107016c02c82bb0da615d42b9862f0aee26744d1890f068e0fdc84b9490804f016c02c89a713be18bc90840258102147c278805b00b2015403b80790106533401289a713d213fc28184550c5e27144db898f0ae2107c85d896513de305400e8974804b147c1c188ef004e0094014802b07be142c2b043df8d7a13c402d805900aa51a4457884f07be11544d1860b281e249497985770b0e15cc4ca894f0cf605e4193910887bf2354278805b00b20154281862f0ae2110c2bb83df020e262a1efd4691162214c2fc84df09d10e0ea6690c8810713c402d8055132e275c4ec8509180a277c35e9469115e213c04190c913b5020e041928125e624d2040c08111c9020e36e802900ee1d644eb8587138e181c3578bed2785020628f84f100b60164a66838311de02042bb80830eb218942cb85750d161a241e186bb07be27540229201071219144a243df8d36187c927888b115e22b417982ed0ece255448f91670bf60c9c16443c393de258c4e8861f05da22a2041c51f09e20e0c47780810aee533403a807300b6016402a807700f21d742e08bed182a0c1c14583c30aea020c35d826522fe0cec11688c325e622444479025202a1ddc92789748787147c039807709e20e0ca66875d11de020403c85c1051601d45f68307182a18c4041cabd06b2020c1e182f305da247a1e1c05b00aa0f0a040d4cd00ea01cc02d805900aa01dc97885730ae2521c18282890cf617643ae872b066a2af41ac8083126e45b404086df07873ec42118dda8707533402d80590eae1d6c15d86d30ae615dc2cc838313de279448e80090dda25121c1c383117e0d1c86088b110a60fdc474438393c227444b18345123617d4364827709050c6e4c790bb13890c0603a805b00aa015c03b82a105e60c1c7498e9108463682178c05b00ae277c4db847d0e9d088e03a807300ee1d4c03c87510446533402d8057132e26744cf857d134a00244c88925060e0bcc5f18e9685b70ea44ed42d380aa015c5fe42bb8da6151a143c6f325e907ce95991ff092a12ec35a817683c70a145cd806a83730bb41728a1a83370cdc50d410182022fac0304113a036288a080c7530a4501860cd806115260a1c0308a4300c204042898a2f022626f44dd81b882270cac8b187f9114e044c20b865d1521044e19591630ff2229c2768113130626140dcc65d05e22a42089d19912a5040650080618cba01840cd86330a3607cc0f18101205616dc0dc4061833618cc28d81f303c60404030832b0bee16dc15d847d295650fc28f81770896472434c884b114a2274429903f02250aee319851b020216dc19585f70012147c553844b08c2212c452889d10a640fc08991cb02ee10dc24a880103560594a0b923f1539044e089863d0ba21844169419b86ae0aea080c2770601018608082710a361ad40308357019e0b6c0cd886f28b5018632e810104ee078c0f9902b233206e418d836115922b74276806113fd0d86149832b0bee1a6c4e98479239a1fa4448936b0b1a132218dc10104ee27ca0dcc33b067a511428a8ab9156a24044818ab115662abc27681b88203078c0f9832b0a3618cc32e830106360cec19e944505762ae40808ab48577145415d431b83e6078c195865d0636229c3b5837306de227481f88a510a618cc28d830106c20bb417986b50706002454e43838a36513ca1d80cf00ba1a241bdc801092d))) (q (q (ReplayFast.packedGroup 6 0x641fa4081803231b203cc01918d501de00c855480eb006405240738032315a02ec01918c5016e00c889e80b30064623405780320fba02ac01907d1012e00c83b080730064832402d803200e2015c019249900a60988bc8804f184c1f6402582960564753401f8bea2c7a00cc05d0032007c2318027004a13d427c93a51325009601380250032007c2348463009600a44bc802b0a3a095c2768501132500ae9c1899309da42ec800875b133d00a601380250032007c231804b00ba112c03a805b00ee187c84e88b1105200a49c1802b07c242bc21482b10362178418289511fa60bb44e0402b809600a49c180270032007c234805d089601d402d807712fa0f94337898103621784182894b1fa60bb44c4402980ba009c84e88af109e1b1c0128019003e11a4225805b00b200ac280897d07ca19bc4c085e1290e252c01489888057017484e88af109e22c4414861f0d8e0064231844b00b601641f090af08524e9415885e1290e25444e080298aee0bb49984027804a006400f846908c601740138991149a42bc9d289a8804f141c4d240258032007c231802b00ba268c01380250d7a1b1c4f380071365009e27884f90705009600c801f08d200ac4c5846313460f8402e861f0e5a112c02d80590e5e22c44148429004a279c01387f713660b6ca4381350aee0f0a013c02b003e006423184691316268c1f0844b00ba187c39788b1105210a401289e7115e213c0148077127a0bcc97980830aee1ad40ef802c804b016c00385e105b626ca00fc01f005601741a0802513c20cac178893905221a8c2e2928b135e1aec013402580ba00ac00f83410612012c00c844b0c26002415180250bee1fbc5a285eb0baa015450d88ff18120aec49489350d8e19bc455892508b6456c49184ed125d015602e8b450bee016c02b86a3011242dc604847d0e9e2762012c05d0682020401287f9116a273484989e70d8e0c6a012c009127a017430983410032112c039805b00b2015403c887d0eee246c11685cb296219042bb827125e209a44ed86370af20094239408190ee30e44b1401f8056012c00f8c0911d223d4004805d0102235c363909310e60cec27881b2810322b43b38080811317dc02e86130032112c02d80590d460cbc04e91d7052e42dc13b86c70aee26b49788910803f0174396802b0eba012c0398077051601ac044801f001250bc4b7401f80e601dc145806b009601d418388c3003e06e4179895c803f015400f805900ae3b3474c8f59012205c2015c04b271a056c015804b00ba0a2409c82d30212231a09cc957021225ba015c6b1005601e419a838b02721ca2169c05d0032112c47792d511920cd42e9415b8eae056a144c05d06760d141a09033128d09b6362928a84471af49454109821223ba0b8c4091eed02263c588e88097017402d80570602012c25e85210eae022435e86c713610226180804b0a421d64111808902e1088e00c807300f2503c136928082e3059402e817102de26fc4978a8112d9022602583010a420064044845b04464f3a044c4d500960c0429087590eae006402d8057097a059402e807300f211cca078289066a1c849e7833b05a60c4c4d88929011225aa169c4f509ee2642144c079003201cc9c5847280970c04144804b0606059402e82d3134a264427b816f05e90b4e4d282d313510c0e00c845b07060e344d28302871b13b44d28a4c870726944d9404b82de0c04169805d0d8e059400c93cf06760e0c231845b009613d423b8733115a42a427083e313161fc44b3404b80ba25b44e189bf0b8a012a1c1cb7907050c060b2805d09e2142c0b8816f0a0e0c0417a8383871a0d043f889c30706268a1c6c96d11b225a2180c50702de05c428580190a3a13c40b2805d0d66235c180831391b6173c18989690707211c8764313a47e230a16dc2db13450bd64b587f113650a26144850111b60064144851d0a16067c0b7850700ba0bd402e83411ff10c0e81589a886030d141a0894685eb25a4975896a851305c40b293cf0676236c02e805b00ae12f446b824f8d8e1372111c01900ba1cb4039805b00b2015403b80790eb211cc14583030f021274843893e80bb017447e41b180b60164329948680bb0bd400c805500ae147402e82f5003214743a9807300b6015403c81b107e2478c23941b180e601dc17a81b10ea60a2400c805b00ae147425e87510e9a5334225807900c2088c239824f07062412127c24f12de29044a38b0512e1093e127827713c2275c4ab89491521093e03b80790b7e016c02a8313150e0cac18089d7049e255a180c5f704ba0c021c1c91b120e24544e98910860326e44a889130dee27020d8c2f50032015402b851d03610bd682488fc85e3002447442a385460bc4194897285e30cbc151426d860611ca09ac05b00b204d20adc05b00b200ac03b8079233a09b4877815b0bb2107c37a42b193720ea44c9425780b6015c46e41358b2e521a08fc3350d0d020e02d805913a222148d68577290e276a00cc0190a49012e004892e804f11f447c4025a05a274200cc51f004a009c041813505e20064548875913cd006628f850b026a0bc402582b100320bb44b1875912ad012e4d1875913390066012851f09e2009c87a88af109e46b415080831162219c2ac805500ee01e4025886d10fe224c1c683a704ae) (ReplayFast.packedGroup 6 0x1d46bf80cd1bc901d668d80e301ba035c7c08d7f1bca3b8c99e840d082a0952038c52100ea200478d80711caa06640628ece80eb3c6c038849f1fe612dc5288fea80e3035c0d18de480df158c69b4069857e470a026c3dd08be00aa024c5e71719011e10a80e3039500fe23e81f280230044639803f18d203e4686804d11421e6c0088c73007e196c634403f9a1a0134023803f1a0a004463983e1186214bc295852900d2310464e80dd0092152c0da8d0700de0f443d687af0f6204dc1bf8d1503161f0c3dd883d07f64dcc664806d197218d436e81d319ca0a8439c4069809a00446398183191201a464e404d893e0132034d01100d202ba024c3c703860122026c047007e34140088c73094e12a468984331a0d011e6868c9d1a1603940238c6900224ac463940479a16147c07283cd007e34140088c730a96127c2548d072692473c62a8421008e448c3d68bc6808f49bc9c3804719110126296852b09520eba01fcd0d0a5214b42a8803f0796343201fcd0d193a20443cb801118e600fc08c8c68808f060c620403f808220244088c9d007e322464e87cd0f5e0044639818318b2310201fc799002231cc02783e10a5e14b437380fd020a127c254875f1a26341c0458091011e3154620843d01d203440d38cff16c6332412c906319b63454071821500e1004601f8c89032a31540088d051a1a0f2c64e83e1071e1f345e1403f8022341468683cb193a00fc634838f254e026a01fc0111a0a34341e5852d0a5614a4400849f007e1ab4683403f9002327401f80e301ca336c68583d500e900fe400849f0022341468683cb01a500460088cdb007e065c023403f8022336c01f8d13034a011e05f8c9c807f322401f8d0b1a1a0f340088cdb01ce0f8464e80470342315412f8425012231a406088010f0e127c04a4047817e336a01fcd0d07b203ac01f803d007631a4620815d01e200aa01fc03f1a2a0f440088cdb042a03ac64e80e307b207c4683837f008e050401580ed18aa013407d404787c2159408e8c54807f32740088cdb186203bc0238cc90316341c01f81f1042608346728cb902be06ec428811b037e2e5201fcc310a5600f401f88e303aa31a465c8567006e012482341f180a6038c1f0852d0a561d8c40983af094a344c0d280be83ab00fc01d8cb903f231020c5c37f086a4af40c54047840e011a077c01119b6327407183e1186201bc1e38d0706fe10d495e818b199203bc3e1914083170ff42b481c1230617c2077c52f0a56062a075c01119b632740778d15045603aa0c5c1f1048a091c67f81a118a903be10183d1008e332410e80eb86da3392023c0e307c2011c62a81a1017f0d9467f404780a214bc295824703e21f0c3e387630f0e000405f4011993a343402380eb100231a41f080ef07f6104c62080dd002103be023817b19ca03ac4008c6903aa32e40798d190cb2321c21082090fb6085c68a80ef0f8a1b740c54209900231a41f087b50f2a17949508c55032a32220eac20f054a4a7c81440ef98d203bc672418b87c214b429584d3107220f440987b1075a17946838c2118a903ae023817b19ca03ac686417b844e0fb2075c04707b201d424f80eb03160f440bd8d1483170f84266417b85c631a4077c52f0a5203bc9518cb881df15340bd40eb808e21043ed821702b6345203ac49f01e60f840ae829700ea339468a8d0d0dbe0f443708216808f011c24f8c9d1a1634341e680e51a1a034e2a58c9c808f034c62a804d100231a401e8c9d1a1634341e680e5008e33941f092c107c220343b98d15041e082465c84991991034e64e804719ca06841f4404782be089c069804703aa34546838c9d1a1a089c3bd83c11a16039407587cb18d103ae68580e500a6089c3bd83c107c214b4295803d01d631040778c5508460eb41e288130c721d8c10892af197103be6868d0b01ca068c3d38d1281d7045468580a901d6062c62a40eb884615b2069cd0b07c203ac0778c9d18aa310468683cd16a201bc0778c4101d6315464e80d302be342c3e58c6913ba344c8d482a103320b4464443ef893e152a1f6c3d901e61dea152c52f0a520a940e942178a5614a436f821707a2164a1c7c52d0a520e3a1f4c36319fd0f8664e81591a190f7e333866d261e21da1e1c6130c2a2f92164c8430d72526434a82c8876343bc0e841818af2131202dc18100b50e9e1c88159029612c21c6c69f06820bcc61f438b8d8229c20bec16f02f90e0e281931686374cfc18d436787ce15fa199c333052a0b221a6c3d124750c960048b08863715042398524862b125c61b849486271a8c34d8be714350c3e05b802a860b0cbc347430388ee13d43a34301820e2f2a0e6c69d0d7a0d04194829105e60d343d5867f261e0aa40ac87fd111e07341b792f301c6162c3e7429f86560a7a17ac5f70d3652741d48863211612843b3887b10960d9c9f742a985220d0419494dd05510bc635185ff0aad0b6e369897a85a709dc03540198032103a15dc01916590ac600c83248173006405c42a38032107211dc01904750a5e00c94748517006441942898032216a133c0190e81095e00c85ba8367006413341b180320c520b8c019061d011e00c80468047006401141438032050a0adc019090d04e600c8b46826b006420d4109803231c2052c0190915022600c8c6e8107)) (q (ReplayFast.packedGroup 6 0x2941938613026e066c0f3d06d1461066e30985cb033621dc97b863e826f1d5c3ac80a7152203fc1938137033730e4518413794aa17e447688eb0682184c3fe887706e60dbc31f80c38c82055c05a8bd2814b04dc0cd87590eae029c54881e7068203fc39183270c2629e451886c920da30e40608483045a16e443b8165018629a432086310b120fac0524137814e1d5c0cd8759152229e40e8868101fe1c8c19386130e1228c4a3293b320da29b4458822d0baa29a453084f909fa2a2c31885f107d6295409b86892829066e1a080ff064e1d643ab80a71522066c13d81d114620a4c61c80c10fba059c19b8a1b03721a9432f934b0555066e05387590eae2a4407f8a31064e184c9b2819a83f71b1c27c802682f34e9453c40ff814e1d5c5188759014e1d5c54889ff0eb21d5c0538a91276622bc3f583450d924e2c0bc81d10e0614dc91984750262505453c847714da1ac48e485071661029e0fd87590406290c05380ff1431029e35e81fb0eb2029c101820914025174457884f068e113c0bc81d10d3a2b8c979944d0fd60d1c35e8703145e14dc5e484750262128c535850728f908260bc81d10a521af43818a2f05da0d1492d8a8904122864147820f0aee4bcc137888f202a1f9ca6190910d1a266c30f84ab03d2297c8598a6a841f0d14176925b15121af410788af298642449d2861f14ee297c27a922b14d5083e147834505da496c544869d0d7a1c0c3f5884f0a6e1a344cd92130946527a104d3ad1485080e3ac81fb0022007451741fb814e05e43ab8203068227340e8858703ce22bc35e82c903f5080e053817903a2079c101820f04122882107c2ed068a30f2104c58721fa1af419993ad115e4ecc4f94203814e05e40e890fd0eae07ec1a28a210fca27ca053c3370e42080c008801d014e2822101c75904060cd45214203866a1c8c39083271442282c9d988af068a0bcc61e910903a107ee1c28c3c83f3523498581f7076507ce0b6807b819601ea0f8c2f311350776095808883ab11dc62e41d3a20a1cca0e1ca77150629e20dfc0110eb906ee2098c8c827b187c18840118ea21d343a9801100c22a445498a2f06561a6c149833d05da1b0c4e992e308f21fa43ff889105ba0dc41b7936b01c608541e882de80c3004409e87530e9a1d440308a9700221d443a68753027a0184518833d052617dc931851300120c4c53c82ff067206e48e68fa909ae06fa030c1c30bee06ec0308a25274a28a412e944b13e60bd41ab86d91459072e0048a088387002451982ff16de0ce450e939b136a0d5c5024011827a1d4c3a687511486291452387010d3617dc289800916de0ce49b380111146288450581fb147a1f844278c4305da484c9b582ab08f611dc2c69358837f3eac39f8fa283770cf41b041a384921ef20ccc2e3064e0da4163413d82de1d341aa87530db2018428681af035a433c99e818d10022ed409e851e83170614959416b858e4fac1af83651ec105263799380828f1bcca1641378bfa25ec3188a02809b0134865408d83ba0234015412981e6149201ec149007903ce8d580f3026e51841ee812901464fc409c846918c104de234870f02de20fc0c8411d86ba3c4a079c29501e604741414129826e0bec09485c6826f01e417c8774823b089c22341178b0e1c7a01ec04f007a045a08cc2bf058900561e58014822304bc302839f205a13ac114865328fe012a082c5770c3e13dc44540e78eae1942055c78527a1019e2ec8898807305bc0c8402591ce125200bc75b0a4a005c082875b08e211bc32b82970dea2dda00bc1050dba134400186ab0eaa1d6c0f780070a4a1484238846f08c60ef41338111062a058409c803905120a045e69461008a0e8401880170c56435c0d38268802f20040a382030c72034408c8189030a005c01280ab023a039c7c88deb1d4636240338f5c823b362c7cd8df11d4a3d7c033c24700cd039e0ac911081573cf4799827f1d09009600b8025023a02ac6ac827f1ad902ae00b811d01ce1d0c05540e79cee09fc77a40ab802e0f243ea80ab01ce1df413f88171182165208ecd6b1de236dc7728743048e1f52012c147004a03ec6c38ea1266e3b42012c3c9004a0e4208cc2030432005c0c8816f16de2af41ac8fe31e1e3f647ee81590a690446355860122f64d3c01c92b2820b1d6c8b886fd256616d4082812b00f104163ad852481f30d2c14986c90b2103c6363847723be227438e85c30b9246fa077c27710b103ae19c8b6f008103a62ba93950add039e3748e7681a71c1c44440cd889229aa062c27705ad03061a58110817f0c2452e408f8d92023a057c29904ad023635a808c8093177c02440958cfa0932047c34b11bd02361ce823b206901d61cf90cb0c124bb404440718c7205aa020c0711d3e010472a814901f23fcc0468f1b00ea25fc3d1932e811b3c6c0388e9f00824ac472a407581ca035c7f88de5087201d2020c521008235fc7fa8f1b011e01c474f814b1fe61494046819d1d9e4044160849f0952100c7f584331fcd02360388e9f1e36052c6f2808d266901062928f1b011e01c474f804120220252020c5211fe603c40388e9f093e12a47f5843307aa3f9c02083cb012a3c6c04780711d3e052c0278bc707224d743d88203107a00e426982ef1f5d02560c18ece811f03947f880dd01ae) (ReplayFast.packedGroup 6 0x13b461a8a228247047c51384f909ea056c512411f803e047c519802328ca28a42768a230a0e075c290851f028211a42338089145e06fc0308849104e07d41dc411f803e28cc0119465145213b48698a228047007c5198137146a008c5178613023e070c512846508c2059c0308143145a1b144558a21211e0fcc802812282cf070c5128167026e28d40118a2f144e519c0ad411f804628bc08f806082cf22b43b38166823f007c5198137146a008c51785f7023e289ca328a29215a2894281851e82cf007c519802302ce28ba08fc01f146604dc51a8023145e047c51294f1213a28a445888ad10421d9ca3b91eb0d3207448cf847f144624ec249411f803e28cc0118a2f023e22b43b38166823f04dc51a8023145e519c0e64023803e04dc51a8a33023e066401186190c3e28b451284630396289c43881cd8a2228a20e5c38321660ed4281843e8047007c09b8a350046072c5134199803e28cc34d80171461056e8158a288047007c08f8137146a28cca328007145228c434d86bd02b6288c85794e1144a227480a90910676008a0adc01f026e28d40038a310d7a28cca328a29023e18144558a2106ce0664512411f803e04dc51a8a3313e618841a381c3144a07345138007295628c44708a15115622b4510876702b60c9c197811f1411073600f8137146a27cc31081cb838628940e58a29146647bc16a8a3103de288a0e5c01f026e28d45199465144e1b1c45590691441070e0cc819ba74a28a20ccc01f026e28d451992eb215a42bc513873b2336288a09bc01103324ab409b41998332144c5144199803e250c513816b144228cc11a8a31082e227442284cb020228920b5c0110409059e34981ca82b747ac921923503ca07445188a2325f228ba084c00901d501864f98639026e007c0b38a211466018451a815b1452519451386c728ba22b43b39285021228220adc01f068e28cc2fb800914121a8c0ad832f0dda42dc27b84f50aee28b4512922b144d059e00f8a330bee17ac0308a3482b71a8c1a38304826f28bc05389f2823f05bc818411d803e44743a441178d7204bc025849a81d7007c075410f8baa0c32083cf7906ca047207fc2c702d606641b1836d1ee103de0048a4281cf202c40e40cd8e0640549018778814b07342c3838c80cb47647e640259fa23f1c2008d7a803f2fac00f80a50a49007e35880a520de03dc00f8025092d007e052860320de007c07f852101ce019421c8b41021d019605285210c0641bc032850b1681019605280f701fe007c83786030e4a1c9c19a81850a42039c0c4832708961944083833b034a019454a8301152213c435e923900d622bc3f5884f022e2c8406682f3203247647e88433026d045e35e806703d22ba44cd867916ad019603281d100ce07a422b92d5146229140dc808e80cb078c15c92d500c9041e05280ff0c0641bc290801f0a9e039e5f98bf50a1611ca00fc0a50a4a02941d880e7003e029484185f30d4a041c08b86d3008a0e2408f88951482190c29f84f110ae405487a8a48822f02948d880f70d4e0c5407f917122d605846f34107803e1a9407380a5271a420c08b91b101ee1a9c18a81150be6430c19382910c8613c4083885d02b60af4285807e82b745c437e927b0089041e3f188b105560b8c172854f0676524451a40e7a71a2a5405283b1271a039c08f8a4281cf007c9c681070e0a0d0414880e714d611dc27a86c703fa1fcc45787370eed007e05290830be6430c07b86a7271a03fc08f86430a4a28642788327003e287a08bc15b0b7a1bf200fc44b0c260744505834103c2214c31e801f022d04de7df84031af5021e6bd8fd108063efa03fc08700fe11ca08bc419142d041e05294a114fa041c052833502de1b42083c0a5294203fc08b861301ee4e3409b8107165e300c4de89bb0399045e05286b3026e0d0407b938d020e1af484888af109e045c50986bd0dba070c9794107814a52840528a7904c20c9c8d880a50ca2041ca7685d90682190c29284f10a16112c53b8a6714b60784a7482db14e904de51e8117814a528207fc0a50d6503de05290ee814f0a1416940a5814a029a077c671108a1382052c0ff014a1d640088757066a305424e85f301de002414a87d723ce48040978c1905c60e2434480f70ec2308a077c3350d62174c50f82f30fca1a7454a8b9b140e03bc30b8389022e47241c540ff814a1d5c0088a98814f1d5c052801108ad029605280ff0eae029c19a8a44814b03fc19387590eae029c548861303ce059c3ac80a70eae04dc3408a9101fe1c8c384822d0baa29a453080a507d612142f88a6d0c6213f454540a5814e1d5c3ac81370d02059c07f8723045a29a454880a50b12295453085d504ee0d0439086130336424c45888211052214c30781c528ca0a9c27c8a6c82cf1d640538757026e1a04548827704f209c407f80a506821c8c39083270c261c2453c820314aa17e41f18731045a08cc118819b212622c445788211052214c3f58bed1436003c0b382090ab2083c2d79086841f29541f1861314c2162427b842b0486183a104c8eb151618c451885f1133607a43b283d3210e0de41fc4203814e1d643ab8a9101fe04dc34080a50e424bec53083e517da0e548cd839f205a26345368045272a13f44f18a8a83371b2451841378eae1d640538a9101fe)))) (q (q (q (ReplayFast.packedGroup 6 0x17452c803f09e2141c83d8a70807f00a454c80230dc64d9c45187e10d3602bc53887f700c200fc50f8115063d02be0148a9900461b8c9b3889d108a017452c84ed0996302c532405d80520d5c9d28a7c8053008c0148061068a0174094801714c242bca018a55115a02a4580405d8052005c0bc4029a74a00a40308105025201841a2805d00464e8c12d80e305da1a6c08b80af149627dc46588cd09ee187c139920901f6222a08bc061068a008c35e869b02fa27e4310811682fb01841a280230d7a1a6c30f8117822e475a082c023068a4e8c12d827106ae007417693a500521a6c31581bd02fa4bec7b18105147106f63158023068a4e8c12d8271025202bc5258a3709ee1c6c923835110ca0d9c08081e915e102be1a2805d00464e8c12d80e305da1af434d84ed064642bc89e88d111a60bdc909856b26d500a601180292486227480a812914b6187c8f980608053008c0578bdf26ce227480a802914ce42740948a5a8053228c3f585070fee302c030810103ae0d1401440af8d7a1a6c05780a9113a1cec80a945d13fa16dc0be8a5b299e28f208bc0a90e7503de1a18345140d02be011916703a202a45ef9367002e29e2054c39f26224e6405b82a28103229c45a902280ef48cc9a6831e80bb4c74011c081004603dc562402380460cbc07b8357143d008e057816f064e40c40308345022e02bc19392cb00460cbc50d8a0f01520174a018a0d116201dc302898d171211a439d81d113e251fc2948059245a188a08bc1170253118c2984117804606fc285852081530bb434d834501020cbc50c91ed286230f40808577205a074202ec69b215e13b461387e51545008e057816b010202bc193811700ba02a400487f729be008c53b8a9514d605941a2824e81531d6c094405d8d56045c04080af065e0c9c3f2816f00724b2c02e818f0152124c092838902e6284c5068a1f004627c41f185ff210242e20b9d4810515045e0578327022e21240b794812596063c0b8c1250059045e07b8081065e040650984ed141903de19380af020203dc8d5410182e64e8207bc0af047e08f401680f7072e045a07bc0af052a0c9c9464081815e0c9c04040af866a0cac07b81010656292419a832702e21c54389838d025e13b451b80170fee11a45228a3b015e13d490a82cf05c607240de8a390c3e493c44588b10aee2174816838303a106f60978469015e0b3c314919927f24a340de809482e304041958a49066a05c43fb8a45147647bc1c6d3a5147904061c6832b1486040461a8a3682030cac2898a3d06560e34521894314760e3c279810114710e3e19a90bb02e249821c6c009066906063658180871715dc38b43858a3222b4196867321f2408a1c1d4ad09290ae631c82b886ff004428243798372018215cc1bf05710cc6198812886d31a8c3508b0e86cf1af445188af23c24d9a1b1c62527ee454c2b891cf00890d86283949a86af0044824431f851e504214ed4d9184a0c8418f85e7047e0a742af426b80c208a40e5819904d6070a00fc01f07850d5600f8a2a86a7007c5dc434b803e1e3205fc01f017d0ce600f8a3e866f007c88d4335803e2dba199c01f0aa50c7600f83b681b3007c06c42b3803e0aca18ac01f06390b0e00f82c28627007c5c54311803e4ef2186c01f231d0c1600f91728603007c8bc42fb803e44aa17cc01f22390bd600f8be885df007c4d041bf803e06fa16fc01f13d90b7600f891685b7007c60f42d7803e27aa169c01f12310b4600f89608593007c4af42c7803e2e4a162c01f16b50a9600f8b848533007c5bf4297803e2b7a149c01f15d90a2600f8aaa850b007c56d4283803e2e9a140c01f17a109fe00f8b2284df007c54b4269803e2ef2130c01f175d097e00f8b1284bb007c5d94259803e301a12bc01f1575095600f8b70849b007c5cc4249803e2f72123c01f15a1091600f8af28487007c5fb423b803e300211ac01f177d08ce00f8c288457007c5f24229803e2a6a113c01f11e5086600f88f0842f007c5ec4213803e0ce2108c01f1605083e00f8b4e8413007c5954205803e2cca101c01f143907f600f8b4283df007c52b41e7803e28120e6c01f14f5072e00f8a6e8387007c531419b803e291a0ccc01f1519062e00f8a9282cf007c306415b803e2f6a09bc01f1825048e06f9132823f0a740164113879e0f4445b41118006238c2bd857d1391018600f811f144e28cc0888a2f00c20024504832f250a227480a8113146a1b1c30981230e5d044e004801101d601041a9818b2161044600f811f144e28cc00b8a310d8204dc51a812302b6059c51085c5065653141a08a0903a21ccc08888ad0ece044a0b3c137146a005c518811f144e1b043878167144611a4302947f0336289422e8367103e22044f98393047a517401681990c3628220cdc16714464b645148137146a048c00b8a31023e289c92783e5115a42a499381650332537c5044199803e22b43b388af109e28cc00b8a31023e289c36092f3065e15dc816895282cf007c0118a3309da066a0adc01f026e28d40918a33002e28c40ad902b144a493c456876702ce020496c83270225059e00f8137146a048c51980171462056c8158a25249e22b43b3847f144203ac195812f022613ac4a9415b803e28cc0118a2909da52e45114137803e28cc01185131452) (ReplayFast.packedGroup 6 0x2baa008c011007a1434328818b009e008c026805b1775013e0268074807b1484008c03d0022013654a805509ee187c0c580230316013c57c8a1900c21a8c4c3403d80aa062c03584f70c3e42bc03a803d173e008c02687f716ae2edc1b486c910e900f603581bf00aa00f41a09402807b01d428380550c3e13dc1f288b11052147c225803c810b02140c5407580aa062c8578075115a1d9c042ca53004601344a940758c3e01548b0940306822eaa039c18b065a1fdc5a4406b80222eec0c581bf0046001445187e100b630345cb81150fee2d24351831e80b7001444e88451146108402a84d503162ffc034847720b201ac29486a100b5001602a818b22ce0014035404f8316013c39d406b9796013460c405b81a62e5a02ad3a514ed014658b804d166d013e90f804d98fa013c1f38815205a0894095804c809f20548168225009e077c02d8115233615dc0e4806b010a166c09a818303124b2c0c5805100aa290a035c815205a08941cf85bf008a2054816822503ba0432034cb1b00d5016e8cd839b233e016c58d806900c64f22035d3c717c1016e02d8815205a013c10f9021233615dc5448a5f14d6224c845816b02de4ec44578a95002a22ca034d02d0272058405b813480b7013c0c580511486408408a804f233640b42bb8815039201560c58a191512297c53586a305220abc889889280a3290c1968a18809f0e7c24a881503b61ad4093812d00aa01d201ec34f085100ee13e8eb7036900de2cc91d127be473c99485328067083c19c825e805f084c0c8402d886e00dc01780330a9215940fc80d080370d440b793b10d161a5434194d902ea006c28381af290600b4881878880370d5c01481cb0452127c030834502de4ec414687e5064e491c1a882390076006c43584f100b6122417a403b802e06e200dc345115e22d43f5876b04c60dbc0f4827121ad005607b80608017064c04d801b002a002c07f81610076008c01e938900c20d1419e82292882066a01dc1191ace3bb473d8ed500c2083402082d90de63b8478c8107029e0f4402780df00761dbc3dd8161043a4e2403482a11daa21a4091403d86ba39dc76f82d900c1006e00580ff0036008c1ae806b007a0bfc0df80ff02be010c079906b050e0d6a021c357023900f601e810b002a002c00d835d1ac601ac01180ff02be1bac0218145032a01cc6d781c506860cfc1624043803600f40b78334807b0054005801b06ba3264035802301fe3aac185803d0dd61bc40cd920b0642010c612829d040608b40f3819903da018201ec01b00160d7400a8eab0616008c07f82ff2416066a00dc00b002a3bb46b38191121206546d94015a3f6002c1af83651ae6037401d801b008203fc00a815f0d2205247a88f7f00a2082c17f81450dba127c0838159069900568fd800b06be0d9402080ff1d1200f400a8f7e807b1bcc17f40158296002c1af83651ae603748fd81b50f661ec401d810709ce4d7c1058f4526523d42009c159036a1cf43d9400b807a004c1b580150082038c00580ff032605840a48fe3005206fc36e8fdd02b20f448904015807a004c1b58041001603fc0c9816102923f8c7ee82151fbe35f401d80e302b20f4400a8fd70922123c0588fdb0a3a3f842f78e9b07de0dea058c63b0802206427740139ee2002c01c83348017004c005803d1f0a3e0c28f8f871aea10040ac853d05821ebc75c9119033a1512009c00b1ee201ac7c2802301fe1fdc28e8191124e3e2474584a70395002e01e80ff06d601040058e9b020a052c027836b008235f468180e30d720a8400982bf056a03247278215040e1d2c7f18f5b0f261bcc08d877f037e1a5c058865307f60ffc1c09372802735f47a3820d0025002e01e836b008235f468180e30d7203fc07d81050016393c08182b71fba056400980531fb212d4a38400b81c60a840a8800b0025041608b81051fb5045e1e68fdc81f7057c10a80fa820b045c0df86f30209045e32981059fc60f447ee40fb850e3f8a064c36b01c60a8415f8e4f02a20322009c03b0542048c3b886f900261f0472781cf057e3d1a01ec0ff194604ec6b48eef1e1e00ec06f802301363cac36e86eb0de61bc47948f23042a089c07d803d1cfa010c24f923b02aa04bc70c403d8542037c01d813b029e00f409187711dae1f04434403d82760a8415f803d1c3103ee79586f31e52085479186f10dd61b7406f813b1946008c113833501f639f402187e5000e0c3207dc03b029e443a04dc193077603fa04ad399061e04d202ec29105e6468c1b8809b055500fe014802306ae2a5401f81bf274a002453e8a1f0d464a14451809500ba04546068a7100c2024c3ef8a492012281a02ec7e100b902560148357152a002450f928511461f843518023218a045402ec31f00c100fe0148357152a17dc47b88fb0046078c01f816f248e0d4424493b100c2287c53286950d460b949428615114a228c42987e1109e0c7c08a8b7715320bfc361921325e62b6478686ff0b1e1634a5a8640807f0d5c0148109152900a600b8357007e11a428f802300522a6434d803f0152254c44e8845114a219c0e885290c0a11a4a3f805d0e0213c4285850714ca29c41f294d70d8211dc9938a8f0ef2059431280af143e1ae40978999031a02549598019038203a2057c28f00c100fe0148a990d36)) (q (ReplayFast.packedGroup 6 0x4cf401c40d78a1600e49f48ee281a7008c11440ad8fca0cd2046c093022d01be037808d1a6d027e0d581ad018e0d6204bc72f21ea1b24163408b84120ea40fe4071807e08a2036c0e10ab601da033c125003100b633b824b07560582005c00908fa148406e93ed181a147c355849302f6209c88183d502061b74143837f28ca127c17e85412712025c00581a1167a04840168071157e0aec1fd8413082205cc045809f0bc604ec06c803d002a019c0568d611b0636040ec8d7480cf1df441e806d04ee3e12005c51f08fa148406e93ed0d56124c0bd88272206303408c810306fe06bc03384270e1e071c575800b062e05ca033c3d500ce523452791f9077230ac69b4097832e05bc0c18185032a099455e81511bc635f40d181c48017148406e86ab104e11f4249837f28ca1b740af87f7235232049c4933f0a820a1c28f844b1eea01c40bb842120a2019c06981970566025c00540d38586127c0d78427067600f430b80d314fa07fc3208877202a4c9485a8b3481a7034c06b837d279618b406f86a32992018206bcf991f2e135c75e40d382b201b441e87b1036a09dc11080d70a1e135c6d440d181a603440154161946e0a44261402f9dc600ba086c0a11c6a027c0864155842631820a8c2670669028605084311c69053e002803c8293184c40187fd10a6405432091f3062504ee575885482731b5441386ab170604e48e491030a3e434c0d885b11a6d04e636a8aeb104e2e0c39490750f0a02e4235851e8187184c9a3837306de030c241413581ba0422096c2910d46008c1a082228253002400b41018012084a031c03f00460de4355806305c6184c080812d26a60d042e6813515f61b1c16a946728aa2bdc45886a10b6e219c09441358bee0e1428c862709e221e435d851f0df6112c1c5412d80462d4c57a86c709ea1a8c1eb410185ca282c1a2802326ee018c99288ad0ece079445787eb0d9219b491388b110a60ba417586130bee0de435586dd05c6030426b810108961c5c320857706da09ec37e86fb1e761b4c35b83d1000641da080c06300460d1499293770d4222c443382e506f21354171851f0a160404094c1d1129a40b450b8a11297a283a080c34500464c94456876702020792031c063274a29f403580a905ca284a054cb5515fa17145ba406386f20b8c031406b840a0b94152401b969a0c4403a93a514fe01ac00d92bf215e18741cc85170ca2147c06e809280d72d349d28a7f062201d4094861d00d6157427a83d7015207442fd86650c3e16dc1cc41298ca2141c06e809b0a3d006e0dc8af705e62da2002c01b000900a60148004815302a4002412786c60012091c3310009044631c811080d318e4034411f8c7206ea03fc63900fd02360468004802f005c002406f80de001208ec6390635001e0038004823718e486a4117888a0012087c63906a504363d48004821720fc00241078c72523a082c639191503fe31c886081f7231400240f78c7210ba079d4b9000903c69fa800480f301e400240ed8c96001206fc6390619037631c81be81a7168c00240d18b420012066c75b000903263298004818b193c00240b78c9a0012058c6490009029e3238004813b1814002409b88d20012049c463000902162388004810718e40b340778cc6001203ac69b0d46286a01ec1e70052079c03a816b000a1c3c0118a07002a2d1403b803d057101d60b581e7140e27ec03a808502de53640418023000a17dc30986c70126199427a89fc81271a8c5538aa505aa26345504085a42e01d60028009000a01d419d81e7004601de03093770d4627c203ac16b140d01ce14d811e80d7008c18840698482029a006c3290019016e011852680ab008c04e4051804642da027c677021d013619f80c48093008c18e402d81da00b2008c5ed009100361a2865e800b01540c58011000a00340268b6d0a16122455b8621009e2dec16a93e916cd013e026800d000a00445b68489156e18842d9818b0fee52ac8698aff171e2d9c36282f0801b0034026c35715290036006801114bd0036002816f29be001424486c900aa062c0268023001a2aa459f945d0c4252ac4568b270ece0b548b38050801b0d140c580230d920154351828f009e003445787e10fd601da006d09128ae0034a558ad6809f008c380847709ea429406688af113a10ea026c04d0c3201540c58023068a2fec0278b2705aa0142027cc83115e1fac3f0834500461b24351828f24660c7c181934c809b062c30c8005091205bc28586c90e1e11f4328851f21a606fc36a882715d610dc14681af05c20cec56382f1155100161ab8011031601340028bbb174a52ac5208b570c321b143fb90d3162228dc1a282f0800b013402781bf181a04543fb80050022062c011834100b62db457f94ab0d460a441368b8e80b701540c581b7189e16a42768050800b0d5c0c58b9700e600145a484fb05ca228c351924a809f1944026c18b06ae004402a804d17762e945d5850b09ea008c28f80f108b613b451b404d86ae013c285818b0a3e116c2258055004601345ff80051796229441084050712479c5a486a301262e5a026c04f0a16062c28f845b00aa013452684ed0b522dea026c3410316008c02a84f50099013e1ab801100aa13540c58be100d22f3c0118341009b03c485284ed115a1d9c042403d852a) (ReplayFast.packedGroup 6 0x1aac004803107b2011417e86fa806301fc08d8009020e3dd406386ab05fa1bec3e492b3030a114a00dc0190002002c00486510a4a112c08d807f00360c1c01883d90622015478640318e5200d200dc00900360bf48b8401b800e17e400480010d16402417e80cb0dfa0be45ce401980a2013400c81f3006207cc292852100361a0c01ad0090211006e318899900360b2c11b89e30d0a102c02240318c62037435586d3109203a40fb801b80ce0a2a00cc051009a18c400083570012006c06e86ab0da607d401b8069150a051c2ba89e30b4a012c98180310902006409588010172031c035851f00ea06a41a880f5006a062419a820300c20b946744075800e00040b781850306067c065803504360be468f8401188901ae40080dd274a000428e86ef0106027c0658035030a0bd42d68cae8097169435584952732124c40080b90096031c0b680b3035206ac28e80f480d31aac8e79103092a124c9ca85ab25c1006e004801b0da604748b8401b809a0d5c00580090a4a046c03f830700363c3402a83d507ba0f6402291d480ab041c7ba8105018e35ec0e2933280a3013436d847d00120d8432885070a3e12ec0a080dd0d5607d48e486cd011202aa026c0010016079a01cc0df06520a14a328297027a13dc01f8256801701341bf804d28ca09dc30b800100aa01441b086510a0e050406e851f104e1aac606844b0746472408f80690e1e00e409c8327057a0b8c379800b00fe40b41bb8149045101a63dc825d046a0a0ca0184f725f901461178309009a519413b861700120004065806300a20842031c2fb06524d5c1a4813f00d613dc12a40558ca2141c28f80dd104e1aac8818548809b0d5c026800104d501361ab8069000201340e14051866a41b2026c0090002080c030800103960b949d2834304ee185c00086cf009a001c2fc844d27c207ec43d887711060b7c16b8a7d0fd620dc412876b09e653cc069842b06ea07ac05e83a6809b0c0481080710d9e42740e888ad03aa073201fc3410652078441486c9001a48cc272901080030024000403d8ca2209c06e4001804600f4425889d202a0d5c9d2804d00a205bc011803d1096227480a8001007e42bca01800706760234a6c900902ea01ec341828a80a303ac10980dd00a200fc00083e5004600f4425889d202a229442986150bee42bca1588cf09ee500c00386bb0d8a036419d82012902212452081651ed205c418a4051804600f4425889d202a0d5c9d2804d80aa29f201ec00106ae1a84351803d001201d402681d1000e013e1cd8815205a0e7c1128094809b42bc50f403d8d464e940264001a74a0d5c0008a7d004600f4027884b113a40549d98b6a809f1a8c0048b1c807b4e941ab800114fa17dc285804f011a00f433386a3212622c40048853154a431ca21403d8046212c44e901527662b545599457007a1b1ca558ace809f002402792fb000e12249d2835714fa184c01185f701ce092c05493b30d9222c445a82f110a61dac495892d161a1fbc0618063045a09c4271808e809f12249d2835714fa050c073803d0d4601360048a12807b008c2fb937700a22e02000c03f007a0004011804f02ca0204030804d01820a841924081804617dc97d800709da1c7444e805ba02a01569d98060809f002401e800106ae008c075821301ba063c02692fb0a16136c003880102ba13b478a8d11001604e2026c613004617dc03086c9068a475c3518a0e807b0004011816f248e4edc0778a0e8003008c000803d04ee01341a380810896013c5708b86809f09dc1a38081089613b45708277068e020401185f7100a016c34781570cce45341e78482809b0004004803d06ae013428f850b164a1f7c5b9404d84ee185c011844b009a01543518b24809b112c22d870d09da001a000c3570046013c0008ad327960b3407c4001809e03dc13b8617004617dc117829f067e01343e887ff10f202d4129825106e6190431f80db02ae0f3c0da83910f5a00043c140f784ee185c1ab8ba90012142c58a851f0d46112c02a404f804617dc10080f7009e176c040844b0a6228e2027c0f700464e9410082cd009e03e62db800709da04047bd40f78046184c2fb82770e16037c2db800709da0b5438e80f913f6227480a80f68103184c2fb944300aa21dc33392e8809f184c01185f701be013c283851f089601541ef8640809f184c01185f70fde242c4868acb159a1b1c3b481e10102013c429876b018503dea5586be81df250403040df807a27d206cc0d90cd6199c85184e081b3212c1eb80ef1139035e5ea8807104d034e1f283a481970d5c114400786ae29640f780290982001a041c16f0e1e08e41a88083035e06b477180c7031a147c40080f7104d02b60b794d9242e133c9d8823923f214ec2ec85dd00e605fc0658cfb01fd02363968014800f28dc00381ef011a06dc5064007811a058451b8af703de1a8c19685c5025a0d045268b6925161b145b2800728ca17dc9428b610cc222744678aaf02862d7a046c12914e5015e19a816f015a063c02b833b035e201c0d44057866a0d5c046805706f200f4011806101a6080c85c88af109e1fac364802329e6167c137819903d24bcc2bb8126811b0cd4034803c80af0cd401e80ad00ae01a606e806880af05bc28581ab259602340c7810300ad02b619a80ad01ae))) (q (q (ReplayFast.packedGroup 6 0x2f047264011800200bc008808501360a841bc82ff00360904109833502aa3b0c77f8dd9100201165d1814b1d1d00fe01f800101361c3c085403f80020314058809b05420de417f8213066a33a4411402f8022069c290800101360a8401740118002004404d82a1035e1484017c02f0002024c387800502190046000809b010a0a8417f851d008a201c0c6801102aa447c387803e808b000415082ff0352147404d80931dc60644109870f000a028471a823f007f03b42a74035809200d4a3280030ca100d69d28001007e012c2bb8049019600d4140861f03e2005c536403f8002012c150803f01d6011c00585250e1e021405b80a7171a05bc0c680450002021424f81250256034495a849f06f205140324047807e010e00080f2807f4e9401dc049000500c6095818c804f000401f401f80020c9c091800e801b1a6c3ec888b1122170c98a40098002479c1ec83db00ed000e00080cb009a03341bc801f0062010c019802700121b24a61828f115e1fac919899b008e09a4001800d027e074c0a580e3040e00ea023c3790086032c0198009066a530c457884f05ce529c1e886c90a86011c0e940098196093416882c9058a1af491c869f014a0ca414882a9261e22b40e9820d0fba1ff48128008804f000406580cd09e213dc0138354808f1a7c3f587e11792011c18f401f803e073427880cb09ee00040e180278126147a00fc001019603340a7804d000a02340b7837905fe007c9128051115e141c7e78cf71d92073413784d9004d0146000814f019600140469225116a1dac1bc804f06de09d413988af106e18842ae81cb0ff6080c0e6822704de08641d384c715c9004e00080e50025013e1938056809b000402480cd15f200760cd826f003a0182025c001012614c2024c001005101160c88b7d031900fe002808c807b0004078402780c2310c101401985f2009c00c403586ae00d201cc35700e100ce1ab8032806f0d5c073403186ae0d2a00ac3570029009e1ab80be803b0d5c00e401f86ae0c0200dc35706b100661ab8234801f1f9402b400b8002005a004c69f22ba1ddc02e82310f421e4a001ca1b065209a2000c00f001200049d2800b09e2143400f8049000600c41a08735115a409401b801900060c2400d8027000e013c09a40278002003c0058031000601241a0850d003e13c439a88b110a6009c156401b80020024007800b0062000c9d280490682143400f84f10e6a22b4812801b006f17541f287770409006e000800b0a0e00c4182800f0a1a007c278800306821cd44578049274a0024101801b026e090c02f847704b1006e1a08735115a409491f8329052222c418288b50ed622bc3f5885310ce512400d803f0531006e1a08c7f09fa0444061400380161434038801b0006011200dc0490016141c9d2800f0002097413083e5213a00644588a4110a631fc27e82ad0aee0ccc816800680070004007800b0a1a007c00487e5064e009c00193650405000e02493a5001e000415283e50036000a013c0490016141c9d2800f000207340e583e5003213f40cc400ba74a003c0048001006e0d5c01e800b04fe08ac123810f00c5002e000800f006e0d5c00f93a50012002c2ea83e5040a009c53e400b806e0c241ab8001007a0cdc007801f274a0024005801905120b4c16e8297048a0a4c148832928061b1445888af116a214c3f5876b018613f401c403d80024e9401e81cc804f0ca49d28026807b00f4024c001001e070a01ec001001e00dc1ab8309274a00241f280190a420374025851f00061524225804f007a00d40248341060a50ac41588ad01764094101923f02ca114c18a4049846608ec0c082da806f4e940078001006e05ac024822b14fa0f9400580df06a24024a4180730a42012e00780dd1092000a024c001001e00dc0b5801f02de4e94022835102ea5364a4181af0176070c0e6800f000213dc1f28019012e22c441482a7085a001c1d181b2808b4e94007800101be002c0e183e5039900de9d2800f00120004141825d04be0f940058357003208d4520828309ee43d445a876b115e1fac45888290d8a0f9430a82f9058a0b94919813103ae09841d4844109fa04cc2168ba306e9003e000850b27d200dc24480cb0c26033c004810901ba147c2328155025606c40fa819b0406066414886c5001e01840b282e50eda2ca201bc50b27d2001c2fc80310a3e112c01b944300b621da01bc00103cd00c600080ca804f41b4152401b83e6016480440038032006c06e86ab000611f48e491ff20ea035a001c0190036037436e8003274a001c000803101961aac00c83bf000200241ab8035006e044c2bb85f9003e002c182872f116222bc45a8821105220dc3b58049004e09ec13c81c3085210ac029808b038a101c1c48729008a402437d82e3039653a412c8a41074e0d04194837080930d5c00c8001003e00d4182872f116a1dac45788371162214c00480370aee1144226863b05de092414082170b0215e482083a702b61004024835120121f9405690c50312358a024c27f05de0a0c02483410522030a01bc01f006e0c1439788b110a61b940e14037845608ec119844d176100c60008357274a00d400d80dd000e17e400c844b0a3a00c42bb86f30dde0e1c19d8099019500d617a822b047613cc53e403180fe046c00d851d01ba) (ReplayFast.packedGroup 4 0xbfc00880571f4500460028014800f001400a8019001e0044150837905fe00d47db8fb3000e0fec2008d791dc6061c0c48ddb1d8a391c5e08f00800f00047d98fbb079e001c00d818703123b147238f0101ca1164418879125423ed200dc001013a05bc15840058002001400cc00f00220a841bc82ff066a084c7d18fa91f4a00649d28eff006e13b40098fa6801f007c00882a106f20bfc01a800f0036013c0b781a5034e00941fd8309029a00b47828ec71d2637740a981b501fa0244872402d800205349b78b3908b220b440d87a50f6e14f46d88ead02d239e2012d3a50076001c0b7801105420de417f8ecd0082009474c8de11f8e3c340c480fd01b64d2c726400f854200b419a8327001d00b600f81a700020a8417f8379003e067c120802f029e00b2017cec31bb206940228efe805b0a84109401f8a3e004600882a1003e05bc075401fa74a000c0118001274a000c351801102ca0a8404d816f005a001c2ff808506f21c6445187e1055604540aa40118002026c00382a106f24e940088191031a0c9c08a801f00061a8c2ff871911461f8405782aa803f0004008818d005e026c00382a106f20bfc3288801035603540438ecd1e1a3a647e6901108664762008c03f0ca200fc008801f005e0a841bc82ff008206246f08ecd1e1a)) (q (ReplayFast.packedGroup 3 0x49008481025e43148f3804d01f6000c004802b00da156c021806e80070004024800b00060134091801c80070004002807d00160bfc1bc8003006604ac011821302aa3e9c77f83fb0136004c7d24003800a002c50d837905fe01f4003800d274a012406580030d7a009c9cc812b0a4214947868fd502c6318472684f117e20c9c7e2802103a500360008007007a00a40074007800200140058a1b06f215dc003809b01e6147c2788039001a003e96c8002801b008c006400780024e9400385250052000a003c0010e1e002c17f80930192029c05b86ef1046028c2a78319006100160008017000e003c150800506f2) (ReplayFast.packedGroup 0 0x280010092080a000c0010006013409790c5000e038403c8524800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27984 : (runProg 6 (evenMask 217) (s27984,get4 s27984 0) p27984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h32 h64 h78 h79 h86 h91 h96 h106 h108 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27984 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R (R Z7850 u64 64) u110 110),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R (R Z5069 u22 22) u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1939,Z5816,Z1939,Z1939⟩,⟨(R u117 Z2780 117),Z7046,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3831,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1218,(R (R Z5179 u22 22) u86 86),Z1218,Z1218⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6226,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2933 121),(R Z7196 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4193 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5324 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u112 (R u79 Z2431 79) 112),Z6534,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7435 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4496,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1694 65),(R Z5483 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,(R Z6852 u110 110),Z2673,Z2673⟩,⟨Z3378,(R Z7651 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5088 u22 22) u86 86) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z5864,Z1977,Z1977⟩,⟨(R u53 Z2821 53),(R Z7079 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1288,Z5196,Z1288,Z1288⟩,⟨Z2191,(R Z6314 u80 80),Z2191,Z2191⟩,⟨(R u57 Z2951 57),(R Z7273 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4260,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1497,Z5370,Z1497,Z1497⟩,⟨(R u112 (R (R (R Z2503 u80 80) u108 108) u110 110) 112),Z6594,(R u112 (R (R (R Z2503 u80 80) u108 108) u110 110) 112),(R u112 (R (R (R Z2503 u80 80) u108 108) u110 110) 112)⟩,⟨Z3197,(R Z7455 u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),Z4547,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1761,Z5530,Z1761,Z1761⟩,⟨Z2698,Z6906,Z2698,Z2698⟩,⟨Z3428,Z7685,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3730,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,(R (R Z5110 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2025,Z5989,Z2025,Z2025⟩,⟨(R Z2883 u64 64),Z7115,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4125 u22 22) u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1329,Z5232,Z1329,Z1329⟩,⟨(R Z2239 u108 108),(R Z6382 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3002 57),(R Z7342 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4310,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 Z1557 32),Z5409,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2582,Z6719,Z2582,Z2582⟩,⟨Z3258,(R (R (R Z7485 u64 64) u80 80) u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z849 65),Z4640,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5682,Z1818,Z1818⟩,⟨Z2718,Z6957,Z2718,Z2718⟩,⟨Z3495,(R Z7713 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3784,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1172,(R (R Z5145 u22 22) u86 86),Z1172,Z1172⟩,⟨(R u112 Z2061 112),(R Z6098 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2909,Z7156,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4168 u22 22) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1367,Z5298,Z1367,Z1367⟩,⟨Z2321,Z6486,Z2321,Z2321⟩,⟨(R Z3073 u64 64),(R Z7413 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4363 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1611 32),(R Z5446 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2639,Z6770,Z2639,Z2639⟩,⟨Z3321,Z7633,Z3321,Z3321⟩⟩,⟨⟨(R Z913 u86 86),Z4716,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1874 53),Z5749,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),(R Z6991 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3566,Z7738,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5073 u22 22) u86 86) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1949,Z5831,Z1949,Z1949⟩,⟨(R u117 Z2785 117),(R Z7052 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3837,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1233 u96 96),(R (R Z5183 u22 22) u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2125 121),Z6253,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z7228,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4205,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z5329,Z1447,Z1447⟩,⟨(R u112 Z2435 112),Z6542,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7441 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4504,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1712,(R Z5496 u91 91),Z1712,Z1712⟩,⟨Z2678,Z6867,Z2678,Z2678⟩,⟨Z3386,Z7657,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5094 u22 22) u86 86) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1998,Z5868,Z1998,Z1998⟩,⟨(R u117 Z2835 117),Z7089,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z228,Z3880,Z228,Z228⟩,⟨Z1310,Z5204,Z1310,Z1310⟩,⟨Z2198,(R (R Z6330 u80 80) u108 108),Z2198,Z2198⟩,⟨(R u121 Z2974 121),(R (R Z7289 u64 64) u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4280,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1501 32),Z5387,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6630,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3208 u110 110),(R Z7459 u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4592,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1782,Z5541,Z1782,Z1782⟩,⟨Z2703,Z6920,Z2703,Z2703⟩,⟨Z3446,(R Z7693 u110 110),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1137,(R (R Z5114 u22 22) u86 86),Z1137,Z1137⟩,⟨Z2029,(R Z6010 u108 108),Z2029,Z2029⟩,⟨Z2893,Z7122,Z2893,Z2893⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4136 u22 22) u86 86),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1336,Z5255,Z1336,Z1336⟩,⟨Z2252,Z6409,Z2252,Z2252⟩,⟨(R u57 Z3012 57),Z7350,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4321 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1564,Z5414,Z1564,Z1564⟩,⟨Z2600,Z6734,Z2600,Z2600⟩,⟨Z3263,(R Z7545 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z864,Z4677,Z864,Z864⟩,⟨(R u4 Z1828 4),Z5701,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z6971,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3505,(R Z7724 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3795,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,(R (R Z5159 u22 22) u86 86),Z1178,Z1178⟩,⟨(R u112 Z2070 112),Z6129,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2916 57),(R (R Z7163 u108 108) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4176 u22 22) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1399 32),Z5303,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2346 u110 110),Z6496,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3078 u64 64),(R Z7421 u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4380,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1618 32),(R Z5451 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2649,(R Z6784 u80 80),Z2649,Z2649⟩,⟨Z3337,(R Z7639 u110 110),Z3337,Z3337⟩⟩,⟨⟨Z917,Z4728,Z917,Z917⟩,⟨(R u117 Z1903 117),Z5794,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z7015 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3574,Z7752,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R (R Z5079 u22 22) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1962,Z5837,Z1962,Z1962⟩,⟨(R u53 Z2807 53),(R Z7067 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3859,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),(R (R Z5187 u22 22) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2182 106),Z6286,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2942 121),Z7241,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4220,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1470,Z5336,Z1470,Z1470⟩,⟨(R u79 Z2442 79),(R Z6556 u110 110),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3158,(R Z7447 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4520,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R Z1738 u42 42),(R Z5500 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2689,Z6889,Z2689,Z2689⟩,⟨Z3415,Z7671,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z5099 u22 22) u86 86) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2007,Z5914,Z2007,Z2007⟩,⟨(R u117 Z2845 117),Z7105,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3884,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1314,(R Z5213 u91 91),Z1314,Z1314⟩,⟨Z2212,(R Z6342 u80 80),Z2212,Z2212⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7301 u80 80),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z493,Z4289,Z493,Z493⟩,⟨(R u78 Z1532 78),Z5394,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6650 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3233 u64 64),(R (R Z7469 u80 80) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4612,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1796,Z5563,Z1796,Z1796⟩,⟨Z2707,(R Z6935 u80 80),Z2707,Z2707⟩,⟨Z3471,Z7698,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3754,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1153,(R (R Z5132 u22 22) u86 86),Z1153,Z1153⟩,⟨Z2046,Z6046,Z2046,Z2046⟩,⟨Z2901,Z7131,Z2901,Z2901⟩⟩,⟨⟨Z330,(R (R Z4145 u22 22) u86 86),Z330,Z330⟩,⟨Z1340,Z5266,Z1340,Z1340⟩,⟨(R Z2266 u42 42),(R Z6430 u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3026 121),(R Z7378 u108 108),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4340 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u79 Z1593 79),(R Z5419 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2607,Z6742,Z2607,Z2607⟩,⟨(R u112 Z3296 112),Z7568,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R Z887 u22 22),Z4688,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1838 4),Z5723,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R Z6978 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3538,(R (R Z7729 u64 64) u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R (R Z5164 u22 22) u86 86),Z1182,Z1182⟩,⟨(R u112 Z2076 112),Z6190,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2921 57),Z7176,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4181 u22 22) u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1404,Z5311,Z1404,Z1404⟩,⟨Z2401,Z6510,Z2401,Z2401⟩,⟨Z3091,(R Z7427 u80 80),Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4412,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5462 u91 91),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2662,(R (R Z6792 u64 64) u80 80),Z2662,Z2662⟩,⟨Z3352,Z7643,Z3352,Z3352⟩⟩,⟨⟨Z940,(R (R Z5057 u22 22) u86 86),Z940,Z940⟩,⟨(R u117 Z1911 117),Z5806,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2752 117),(R Z7029 u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3591,(R Z7758 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z5084 u22 22) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1971 u110 110),Z5859,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2817 53),(R Z7073 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3866,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),(R (R Z5191 u22 22) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6304 u80 80),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2946,(R Z7247 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4247,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1476,Z5361,Z1476,Z1476⟩,⟨(R u79 Z2446 79),(R Z6565 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3180 u64 64),(R Z7451 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4537,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1749 106),(R Z5506 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2694,Z6899,Z2694,Z2694⟩,⟨Z3422,(R Z7679 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R (R Z5104 u22 22) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2012,(R Z5970 u80 80),Z2012,Z2012⟩,⟨Z2859,Z7111,Z2859,Z2859⟩⟩,⟨⟨(R Z277 u86 86),Z3938,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1322,(R Z5219 u91 91),Z1322,Z1322⟩,⟨Z2235,Z6361,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7334,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z517,Z4300,Z517,Z517⟩,⟨(R (R Z1548 u86 86) u96 96),Z5405,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2560,(R Z6682 u108 108),Z2560,Z2560⟩,⟨Z3244,(R (R (R Z7479 u80 80) u108 108) u110 110),Z3244,Z3244⟩⟩,⟨⟨(R u1 Z825 1),Z4632,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,Z5575,Z1814,Z1814⟩,⟨Z2714,(R Z6940 u80 80),Z2714,Z2714⟩,⟨Z3488,Z7702,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,(R (R Z5137 u22 22) u86 86),Z1161,Z1161⟩,⟨(R Z2056 u48 48),Z6074,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2905,(R Z7151 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4157 u22 22) u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1358,Z5282,Z1358,Z1358⟩,⟨Z2302,Z6450,Z2302,Z2302⟩,⟨(R u121 Z3037 121),(R Z7404 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4357 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5428 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2613,(R Z6749 u80 80),Z2613,Z2613⟩,⟨(R u112 Z3304 112),(R Z7587 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z892,Z4700,Z892,Z892⟩,⟨(R u68 Z1857 68),Z5730,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z6982,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3548,Z7734,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1200 32),(R (R Z5169 u22 22) u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2099 57),Z6206,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2929 57),(R Z7191 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4186 u22 22) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1435,(R Z5316 u91 91),Z1435,Z1435⟩,⟨Z2418,Z6526,Z2418,Z2418⟩,⟨(R Z3101 u108 108),(R Z7431 u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u78 Z634 78),Z4472,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1659,(R Z5476 u91 91),Z1659,Z1659⟩,⟨Z2667,Z6830,Z2667,Z2667⟩,⟨Z3359,(R Z7647 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5062 u22 22) u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1919,Z5810,Z1919,Z1919⟩,⟨(R u53 Z2756 53),Z7037,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3596,(R (R Z7793 u64 64) u110 110),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R Z7852 u64 64),(R u1 Z5 1)⟩,⟨Z970,(R (R Z5070 u22 22) u86 86),Z970,Z970⟩,⟨Z1942,Z5824,Z1942,Z1942⟩,⟨(R u117 Z2781 117),Z7047,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3832,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5180 u22 22) u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6234 u80 80),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2934 121),(R (R Z7197 u80 80) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4195 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1444 u91 91),(R Z5325 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u112 Z2432 112),Z6536,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7437 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4497,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1698 65),(R Z5485 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z6853,Z2674,Z2674⟩,⟨Z3382,Z7654,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5090 u22 22) u86 86) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,Z5865,Z1984,Z1984⟩,⟨(R u53 Z2822 53),(R Z7080 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3876,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1299,Z5197,Z1299,Z1299⟩,⟨Z2193,(R Z6316 u80 80),Z2193,Z2193⟩,⟨(R u57 Z2953 57),Z7276,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4268,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1498,Z5371,Z1498,Z1498⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),(R Z6597 u64 64),(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,⟨Z3199,(R (R Z7456 u80 80) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z749 79),Z4548,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,Z5534,Z1765,Z1765⟩,⟨Z2699,Z6907,Z2699,Z2699⟩,⟨Z3430,Z7688,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3732,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1132,(R (R Z5111 u22 22) u86 86),Z1132,Z1132⟩,⟨Z2026,Z5990,Z2026,Z2026⟩,⟨(R Z2884 u64 64),Z7116,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z304,(R (R Z4128 u22 22) u86 86),Z304,Z304⟩,⟨Z1331,Z5233,Z1331,Z1331⟩,⟨(R Z2240 u108 108),Z6394,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z3003 57),Z7343,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4311,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u32 Z1558 32),Z5410,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2583,(R Z6730 u64 64),Z2583,Z2583⟩,⟨Z3259,(R Z7500 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z5683,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R Z6958 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3498,Z7715,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3786,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1173,(R (R Z5146 u22 22) u86 86),Z1173,Z1173⟩,⟨(R u112 Z2064 112),(R Z6100 u64 64),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2910,(R Z7157 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4169 u22 22) u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,Z5299,Z1394,Z1394⟩,⟨(R Z2342 u110 110),(R Z6492 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3074 u64 64),(R Z7414 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4364 u91 91),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u32 Z1612 32),(R Z5448 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2645,(R Z6781 u80 80),Z2645,Z2645⟩,⟨Z3323,Z7634,Z3323,Z3323⟩⟩,⟨⟨Z914,Z4717,Z914,Z914⟩,⟨(R u53 Z1879 53),Z5750,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),Z6992,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3568,Z7739,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R (R Z5074 u22 22) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1951,Z5833,Z1951,Z1951⟩,⟨(R u117 Z2787 117),(R Z7053 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z175,Z3841,Z175,Z175⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5184 u22 22) u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u121 Z2126 121),Z6254,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),Z7229,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4209,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1450,Z5331,Z1450,Z1450⟩,⟨(R u112 (R u79 Z2436 79) 112),Z6545,(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7442 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4508,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1724,(R Z5497 u91 91),Z1724,Z1724⟩,⟨Z2680,(R Z6876 u108 108),Z2680,Z2680⟩,⟨Z3390,Z7658,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5096 u22 22) u86 86) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2001,Z5869,Z2001,Z2001⟩,⟨(R u117 Z2836 117),Z7093,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3881,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1311,Z5206,Z1311,Z1311⟩,⟨Z2202,(R (R Z6334 u80 80) u110 110),Z2202,Z2202⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7295 u80 80),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4281,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u32 Z1504 32),Z5388,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6634 u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3209 u110 110),(R (R Z7460 u64 64) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4597,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1787,Z5555,Z1787,Z1787⟩,⟨Z2704,(R Z6931 u64 64),Z2704,Z2704⟩,⟨Z3447,Z7694,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨Z1141,(R (R Z5127 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,⟨Z2895,Z7126,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4141 u22 22) u86 86),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1337,Z5259,Z1337,Z1337⟩,⟨(R (R Z2263 u42 42) u48 48),Z6410,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z3013 57),Z7351,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4324 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1566,Z5415,Z1566,Z1566⟩,⟨Z2601,Z6736,Z2601,Z2601⟩,⟨Z3292,(R Z7551 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z873,Z4680,Z873,Z873⟩,⟨(R u4 Z1833 4),Z5704,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6972,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3506,(R Z7725 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3797,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1179,(R (R Z5161 u22 22) u86 86),Z1179,Z1179⟩,⟨(R u112 Z2071 112),(R Z6150 u108 108),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2917 57),(R Z7165 u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4177 u22 22) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1400 32),Z5304,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2347,Z6497,Z2347,Z2347⟩,⟨Z3085,(R Z7423 u80 80),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4388,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1620 32),(R Z5456 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2659,(R Z6786 u80 80),Z2659,Z2659⟩,⟨Z3339,Z7640,Z3339,Z3339⟩⟩,⟨⟨Z922,Z4729,Z922,Z922⟩,⟨(R u117 Z1905 117),Z5795,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),Z7020,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3575,(R Z7753 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R Z5080 u22 22) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,Z5855,Z1963,Z1963⟩,⟨(R u53 Z2808 53),(R Z7068 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3860,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 Z1248 57),(R (R Z5188 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6294 u80 80),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u121 Z2943 121),Z7242,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z436,Z4224,Z436,Z436⟩,⟨Z1471,Z5338,Z1471,Z1471⟩,⟨(R u79 Z2443 79),Z6557,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3177,(R (R Z7448 u80 80) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4524,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u106 Z1743 106),(R Z5501 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2690,Z6890,Z2690,Z2690⟩,⟨Z3417,(R Z7672 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z5100 u22 22) u86 86) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2008,Z5954,Z2008,Z2008⟩,⟨(R u117 Z2846 117),Z7107,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3885,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1315,(R Z5214 u91 91),Z1315,Z1315⟩,⟨Z2215,(R (R Z6346 u64 64) u80 80),Z2215,Z2215⟩,⟨(R u121 Z2979 121),(R Z7305 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z503,Z4292,Z503,Z503⟩,⟨Z1533,Z5395,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6654 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3234 u64 64),(R Z7472 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z757 79),Z4616,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1805,Z5564,Z1805,Z1805⟩,⟨Z2709,(R Z6936 u80 80),Z2709,Z2709⟩,⟨Z3472,Z7699,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1154,(R (R Z5134 u22 22) u86 86),Z1154,Z1154⟩,⟨(R Z2052 u48 48),Z6058,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2902,Z7135,Z2902,Z2902⟩⟩,⟨⟨Z334,(R (R Z4147 u22 22) u86 86),Z334,Z334⟩,⟨Z1343,Z5267,Z1343,Z1343⟩,⟨(R (R Z2268 u42 42) u48 48),Z6442,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3027 121),(R Z7399 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4345 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1594,(R Z5422 u91 91),Z1594,Z1594⟩,⟨Z2608,(R Z6743 u108 108),Z2608,Z2608⟩,⟨(R u112 Z3298 112),Z7576,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z888,Z4689,Z888,Z888⟩,⟨(R u68 Z1848 68),Z5726,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z6979,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3540,(R Z7731 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1187 32),(R (R Z5166 u22 22) u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2079,Z6193,Z2079,Z2079⟩,⟨(R u57 Z2922 57),(R Z7188 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4183 u22 22) u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1407 32),Z5312,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2412,(R Z6514 u108 108),Z2412,Z2412⟩,⟨Z3096,(R Z7428 u80 80),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z631 78),Z4416,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5463 u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2663,Z6819,Z2663,Z2663⟩,⟨Z3353,Z7644,Z3353,Z3353⟩⟩,⟨⟨Z941,(R (R (R Z5058 u22 22) u86 86) u91 91),Z941,Z941⟩,⟨(R u117 Z1913 117),Z5807,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,(R (R Z7030 u64 64) u108 108),Z2753,Z2753⟩,⟨Z3593,(R (R Z7762 u64 64) u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),(R (R Z5085 u22 22) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1972 u110 110),Z5860,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2818 53),(R Z7075 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3868,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),(R (R Z5192 u22 22) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6306 u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2947 57),Z7248,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4248,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1479,Z5362,Z1479,Z1479⟩,⟨(R u79 Z2447 79),(R Z6568 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3181 u64 64),(R (R Z7452 u64 64) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),Z4538,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1750,(R Z5507 u91 91),Z1750,Z1750⟩,⟨Z2695,(R Z6900 u64 64),Z2695,Z2695⟩,⟨Z3424,(R Z7680 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5106 u22 22) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2020,Z5974,Z2020,Z2020⟩,⟨Z2878,Z7112,Z2878,Z2878⟩⟩,⟨⟨Z281,Z3958,Z281,Z281⟩,⟨Z1325,(R Z5220 u91 91),Z1325,Z1325⟩,⟨(R Z2236 u108 108),Z6362,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2999,Z7337,Z2999,Z2999⟩⟩,⟨⟨(R Z518 u15 15),Z4303,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1553,Z5406,Z1553,Z1553⟩,⟨Z2575,(R Z6710 u64 64),Z2575,Z2575⟩,⟨Z3245,(R (R Z7480 u80 80) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z840 65),Z4633,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z5583,Z1815,Z1815⟩,⟨Z2715,(R (R Z6941 u80 80) u108 108),Z2715,Z2715⟩,⟨Z3489,Z7703,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,(R (R Z5140 u22 22) u86 86),Z1163,Z1163⟩,⟨(R u112 Z2058 112),Z6078,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2906,Z7152,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4160 u22 22) u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1363,Z5283,Z1363,Z1363⟩,⟨Z2316,Z6453,Z2316,Z2316⟩,⟨(R u121 Z3039 121),(R (R Z7406 u80 80) u108 108),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4359 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1607 32),(R Z5429 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2623,Z6753,Z2623,Z2623⟩,⟨(R u112 Z3307 112),Z7588,(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨Z899,Z4704,Z899,Z899⟩,⟨(R u68 Z1860 68),Z5741,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z6983,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3550,Z7735,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1202 32),(R (R Z5170 u22 22) u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2102 57),Z6210,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2930 121),(R Z7192 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4187 u22 22) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1436,(R Z5318 u91 91),Z1436,Z1436⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6529 u64 64),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R Z3102 u108 108),(R Z7432 u80 80),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u78 Z635 78),Z4477,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u1 Z1663 1),(R Z5477 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z6838 u64 64),Z2668,Z2668⟩,⟨Z3373,(R Z7648 u110 110),Z3373,Z3373⟩⟩,⟨⟨Z966,(R (R Z5064 u22 22) u86 86),Z966,Z966⟩,⟨Z1924,Z5811,Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R Z7038 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3613,(R Z7818 u108 108),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z973 4),(R (R Z5071 u22 22) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1945,Z5827,Z1945,Z1945⟩,⟨(R u117 Z2782 117),(R Z7048 u108 108),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3833,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5181 u22 22) u86 86),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u121 Z2121 121),Z6238,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),(R Z7200 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4196 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5326 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 Z2433 112),Z6537,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7438 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4499,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1700 65),(R Z5486 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,(R Z6862 u64 64),Z2675,Z2675⟩,⟨Z3384,(R Z7655 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5091 u22 22) u86 86) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1986,Z5866,Z1986,Z1986⟩,⟨(R u117 Z2833 117),(R (R Z7081 u64 64) u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3877,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,Z5200,Z1302,Z1302⟩,⟨Z2194,(R Z6322 u80 80),Z2194,Z2194⟩,⟨(R u57 Z2955 57),(R Z7285 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4272,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1499,Z5372,Z1499,Z1499⟩,⟨(R u112 (R (R (R Z2506 u80 80) u108 108) u110 110) 112),(R Z6598 u64 64),(R u112 (R (R (R Z2506 u80 80) u108 108) u110 110) 112),(R u112 (R (R (R Z2506 u80 80) u108 108) u110 110) 112)⟩,⟨(R Z3205 u110 110),(R (R Z7457 u80 80) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u79 Z750 79),Z4549,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,Z5538,Z1770,Z1770⟩,⟨Z2700,(R Z6916 u64 64),Z2700,Z2700⟩,⟨Z3441,Z7691,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,(R (R Z5112 u22 22) u86 86),Z1134,Z1134⟩,⟨Z2027,Z5996,Z2027,Z2027⟩,⟨(R Z2885 u64 64),(R Z7117 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4129 u22 22) u86 86) u91 91),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1334,Z5234,Z1334,Z1334⟩,⟨Z2241,(R Z6398 u64 64),Z2241,Z2241⟩,⟨(R u57 Z3010 57),Z7344,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4312,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1560 32),Z5411,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2585,Z6731,Z2585,Z2585⟩,⟨Z3260,Z7502,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z854 65),Z4648,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),Z5694,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z6961,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3500,(R Z7717 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3787,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1176,(R (R Z5147 u22 22) u86 86),Z1176,Z1176⟩,⟨(R u112 Z2065 112),(R Z6110 u80 80),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2911,(R Z7158 u108 108),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4172 u22 22) u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1395 32),Z5300,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2344 u110 110),Z6493,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3075 u64 64),(R Z7416 u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z599,(R Z4368 u91 91),Z599,Z599⟩,⟨(R u32 Z1614 32),(R Z5449 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2647,(R Z6782 u80 80),Z2647,Z2647⟩,⟨Z3325,Z7637,Z3325,Z3325⟩⟩,⟨⟨(R Z915 u86 86),Z4720,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1885 53),Z5752,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),(R Z7000 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3570,(R Z7740 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R (R Z5076 u22 22) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,Z5834,Z1954,Z1954⟩,⟨(R Z2805 u86 86),Z7056,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z176 1),Z3854,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R (R Z5185 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6270,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),(R Z7237 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4211,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1464,Z5332,Z1464,Z1464⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z6549 u108 108),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7443 u64 64) u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4509,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R Z1734 u42 42),(R Z5498 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2683,Z6884,Z2683,Z2683⟩,⟨Z3412,(R Z7659 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R (R Z5097 u22 22) u86 86) u91 91),Z1023,Z1023⟩,⟨Z2003,Z5871,Z2003,Z2003⟩,⟨(R u117 Z2843 117),(R Z7094 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3882,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1312,(R Z5208 u91 91),Z1312,Z1312⟩,⟨Z2207,(R Z6338 u80 80),Z2207,Z2207⟩,⟨(R u121 Z2976 121),(R Z7296 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4283,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1507,Z5389,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6642,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3211,(R (R Z7467 u64 64) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4604,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1788,Z5556,Z1788,Z1788⟩,⟨Z2705,(R Z6932 u80 80),Z2705,Z2705⟩,⟨Z3469,Z7695,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3746,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1146,(R (R Z5129 u22 22) u86 86),Z1146,Z1146⟩,⟨Z2033,Z6034,Z2033,Z2033⟩,⟨Z2897,(R Z7127 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4143 u22 22) u86 86),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1338,Z5260,Z1338,Z1338⟩,⟨(R (R Z2264 u42 42) u48 48),Z6414,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3014 57),(R Z7352 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4325 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1568,Z5416,Z1568,Z1568⟩,⟨Z2602,Z6737,Z2602,Z2602⟩,⟨(R u112 Z3293 112),(R Z7566 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z879,Z4683,Z879,Z879⟩,⟨(R u4 Z1836 4),Z5707,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z6973,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3522,(R (R Z7726 u64 64) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1180,(R (R Z5162 u22 22) u86 86),Z1180,Z1180⟩,⟨Z2072,(R Z6174 u80 80),Z2072,Z2072⟩,⟨(R u57 Z2918 57),(R (R Z7166 u64 64) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4179 u22 22) u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1401 32),Z5305,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2356,Z6498,Z2356,Z2356⟩,⟨Z3087,(R Z7424 u80 80),Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4392,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1623 32),(R Z5460 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2660,(R (R Z6788 u80 80) u108 108),Z2660,Z2660⟩,⟨Z3341,Z7641,Z3341,Z3341⟩⟩,⟨⟨Z935,Z4731,Z935,Z935⟩,⟨(R u117 Z1907 117),Z5802,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),(R Z7021 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3577,(R Z7754 u108 108),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R Z5082 u22 22) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,Z5856,Z1966,Z1966⟩,⟨(R u53 Z2809 53),(R Z7070 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),(R (R Z5189 u22 22) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6298 u80 80),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u121 Z2944 121),(R Z7243 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z440,Z4244,Z440,Z440⟩,⟨Z1473,Z5339,Z1473,Z1473⟩,⟨Z2444,Z6561,Z2444,Z2444⟩,⟨Z3178,(R (R Z7449 u80 80) u110 110),Z3178,Z3178⟩⟩,⟨⟨(R u79 Z742 79),Z4532,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1744,(R Z5502 u91 91),Z1744,Z1744⟩,⟨Z2691,(R Z6896 u108 108),Z2691,Z2691⟩,⟨Z3418,(R Z7677 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z5101 u22 22) u86 86) u91 91),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2009,Z5962,Z2009,Z2009⟩,⟨(R u117 Z2847 117),Z7108,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3886,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1316,(R Z5217 u91 91),Z1316,Z1316⟩,⟨Z2230,Z6350,Z2230,Z2230⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7332,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4296,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u78 Z1536 78),Z5403,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6666,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3235 u64 64),(R (R Z7474 u80 80) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4617,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1808,Z5565,Z1808,Z1808⟩,⟨Z2710,(R Z6937 u80 80),Z2710,Z2710⟩,⟨Z3473,(R Z7700 u108 108),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,(R (R Z5135 u22 22) u86 86),Z1158,Z1158⟩,⟨Z2053,Z6061,Z2053,Z2053⟩,⟨Z2903,(R Z7136 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4148 u22 22) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1347,Z5277,Z1347,Z1347⟩,⟨Z2295,(R Z6446 u64 64),Z2295,Z2295⟩,⟨(R u121 Z3028 121),(R Z7401 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4348 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u79 Z1595 79),(R Z5423 u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2610,Z6746,Z2610,Z2610⟩,⟨Z3301,(R Z7577 u64 64),Z3301,Z3301⟩⟩,⟨⟨(R Z889 u22 22),Z4692,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u68 Z1851 68),Z5727,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z6980,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3546,(R Z7732 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1190 32),(R (R Z5167 u22 22) u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2083,Z6194,Z2083,Z2083⟩,⟨(R u57 Z2927 57),(R Z7189 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4184 u22 22) u86 86),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u32 Z1412 32),(R Z5313 u91 91),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2413,(R Z6518 u110 110),Z2413,Z2413⟩,⟨(R Z3099 u108 108),(R (R Z7429 u80 80) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u78 Z632 78),Z4420,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5473 u91 91),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2665,Z6820,Z2665,Z2665⟩,⟨Z3355,Z7645,Z3355,Z3355⟩⟩,⟨⟨Z950,(R (R Z5059 u22 22) u86 86),Z950,Z950⟩,⟨(R u117 Z1914 117),Z5808,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3594,(R (R Z7765 u64 64) u110 110),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R Z5086 u22 22) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1974 u110 110),Z5861,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2819 53),(R Z7076 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3873,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),(R Z5193 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6309 u80 80),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u57 Z2948 57),Z7251,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4252,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1495,Z5365,Z1495,Z1495⟩,⟨(R u112 Z2488 112),Z6574,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R Z3182 u64 64),(R Z7453 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4540,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1752 106),(R Z5508 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2696,(R Z6902 u80 80),Z2696,Z2696⟩,⟨Z3425,(R (R Z7681 u64 64) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5107 u22 22) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2021,Z5982,Z2021,Z2021⟩,⟨(R Z2880 u64 64),(R Z7113 u108 108),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z291,Z3966,Z291,Z291⟩,⟨Z1326,(R Z5221 u91 91),Z1326,Z1326⟩,⟨(R Z2237 u108 108),Z6374,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3000 57),(R Z7338 u108 108),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z520 79),Z4308,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u32 Z1554 32),Z5407,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2576,Z6713,Z2576,Z2576⟩,⟨Z3246,(R (R Z7481 u80 80) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z843 65),Z4635,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z5584,Z1816,Z1816⟩,⟨Z2716,(R Z6944 u80 80),Z2716,Z2716⟩,⟨Z3491,(R Z7704 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1165,(R (R Z5142 u22 22) u86 86),Z1165,Z1165⟩,⟨Z2059,(R Z6082 u108 108),Z2059,Z2059⟩,⟨Z2907,(R Z7153 u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4165 u22 22) u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1364,Z5289,Z1364,Z1364⟩,⟨Z2318,Z6454,Z2318,Z2318⟩,⟨Z3052,(R Z7409 u80 80),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z574 68),(R Z4360 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1608 32),(R Z5430 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2634,Z6757,Z2634,Z2634⟩,⟨(R Z3312 u96 96),Z7616,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z905,Z4706,Z905,Z905⟩,⟨(R u68 Z1863 68),Z5745,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),Z6986,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3563,(R Z7736 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1205 u22 22),(R (R Z5171 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6214 u108 108),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2931 121),(R Z7193 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4188 u22 22) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5319 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2428 112),(R Z6530 u64 64),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3103 u108 108),(R (R Z7433 u64 64) u80 80),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u79 Z637 79),Z4484,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u1 Z1668 1),(R Z5478 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2671,Z6839,Z2671,Z2671⟩,⟨Z3375,Z7649,Z3375,Z3375⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5065 u22 22) u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1935,Z5812,Z1935,Z1935⟩,⟨(R u53 Z2759 53),Z7039,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3614,(R (R Z7829 u64 64) u110 110),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R (R Z5072 u22 22) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1947,Z5830,Z1947,Z1947⟩,⟨(R u117 Z2784 117),Z7051,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3835,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5182 u22 22) u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u121 Z2123 121),Z6250,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z7220,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4200,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1446 u96 96),Z5328,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6541,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7439 u80 80) u108 108),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4500,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1706,(R Z5487 u91 91),Z1706,Z1706⟩,⟨Z2677,(R Z6864 u108 108),Z2677,Z2677⟩,⟨Z3385,(R Z7656 u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5093 u22 22) u86 86) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1995,Z5867,Z1995,Z1995⟩,⟨(R u117 Z2834 117),Z7083,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z225,Z3879,Z225,Z225⟩,⟨Z1305,Z5202,Z1305,Z1305⟩,⟨Z2196,(R Z6326 u80 80),Z2196,Z2196⟩,⟨(R u121 Z2973 121),(R (R Z7286 u64 64) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4277,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1500,Z5386,Z1500,Z1500⟩,⟨Z2507,(R Z6626 u64 64),Z2507,Z2507⟩,⟨(R Z3207 u110 110),(R Z7458 u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u79 Z751 79),Z4552,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1771,Z5540,Z1771,Z1771⟩,⟨Z2701,(R Z6917 u80 80),Z2701,Z2701⟩,⟨Z3443,(R Z7692 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,(R (R Z5113 u22 22) u86 86),Z1135,Z1135⟩,⟨Z2028,Z6002,Z2028,Z2028⟩,⟨Z2891,Z7119,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z315 79),(R (R (R Z4132 u22 22) u86 86) u91 91),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1335,Z5254,Z1335,Z1335⟩,⟨Z2250,Z6406,Z2250,Z2250⟩,⟨(R u57 Z3011 57),Z7347,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,(R Z4316 u91 91),Z546,Z546⟩,⟨(R u32 Z1562 32),Z5412,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2598,(R Z6733 u80 80),Z2598,Z2598⟩,⟨Z3261,Z7522,Z3261,Z3261⟩⟩,⟨⟨Z859,Z4676,Z859,Z859⟩,⟨(R u4 Z1827 4),Z5698,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),(R Z6970 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3501,(R Z7722 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1177,(R (R Z5157 u22 22) u86 86),Z1177,Z1177⟩,⟨(R u112 Z2067 112),Z6114,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2914 57),Z7161,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4173 u22 22) u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1398,Z5301,Z1398,Z1398⟩,⟨(R Z2345 u110 110),Z6494,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3077 u64 64),(R (R Z7418 u80 80) u108 108),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z618,Z4376,Z618,Z618⟩,⟨(R u32 Z1617 32),(R Z5450 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2648,(R Z6783 u80 80),Z2648,Z2648⟩,⟨Z3331,(R Z7638 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z916 u86 86),Z4724,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1900 117),Z5792,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),(R Z7008 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3572,(R Z7747 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R (R Z5077 u22 22) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,Z5835,Z1957,Z1957⟩,⟨Z2806,Z7066,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z180 1),Z3858,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R (R Z5186 u22 22) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2171 106),(R Z6274 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2940 121),Z7238,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4212,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1469,Z5334,Z1469,Z1469⟩,⟨Z2441,(R Z6550 u108 108),Z2441,Z2441⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7444 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4512,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1736 u42 42),(R Z5499 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2684,Z6887,Z2684,Z2684⟩,⟨Z3413,(R Z7666 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5098 u22 22) u86 86) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2004,Z5872,Z2004,Z2004⟩,⟨(R u117 Z2844 117),Z7095,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3883,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1313,(R Z5210 u91 91),Z1313,Z1313⟩,⟨Z2210,(R Z6340 u80 80),Z2210,Z2210⟩,⟨(R u121 Z2977 121),(R Z7298 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4284,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u32 Z1513 32),Z5393,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6646,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3232 u64 64),(R Z7468 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4608,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1789,Z5557,Z1789,Z1789⟩,⟨Z2706,(R Z6934 u80 80),Z2706,Z2706⟩,⟨Z3470,(R Z7696 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3749,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,(R (R Z5130 u22 22) u86 86),Z1151,Z1151⟩,⟨Z2040,(R Z6042 u80 80),Z2040,Z2040⟩,⟨Z2899,Z7128,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4144 u22 22) u86 86),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1339,Z5263,Z1339,Z1339⟩,⟨(R (R Z2265 u42 42) u48 48),Z6422,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z3015 57),(R Z7361 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4328 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1571,Z5417,Z1571,Z1571⟩,⟨Z2605,Z6741,Z2605,Z2605⟩,⟨Z3295,Z7567,Z3295,Z3295⟩⟩,⟨⟨(R Z885 u22 22),Z4684,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1837 4),Z5721,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z6976,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3524,(R Z7727 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1181,(R (R Z5163 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u112 Z2073 112),Z6182,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2920 57),(R Z7168 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4180 u22 22) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1403,Z5310,Z1403,Z1403⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6506,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3089,(R Z7425 u80 80),Z3089,Z3089⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4408,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5461 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2661,(R Z6791 u80 80),Z2661,Z2661⟩,⟨Z3351,(R Z7642 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z938,Z4732,Z938,Z938⟩,⟨(R u117 Z1909 117),Z5804,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),(R Z7026 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3589,Z7757,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z5083 u22 22) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1969,Z5858,Z1969,Z1969⟩,⟨(R u53 Z2810 53),(R Z7071 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3862,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),(R (R Z5190 u22 22) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6302 u80 80),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u121 Z2945 121),Z7246,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4245,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1474,Z5359,Z1474,Z1474⟩,⟨(R u79 Z2445 79),Z6562,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R Z3179 u64 64),(R Z7450 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),Z4536,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1746 106),(R Z5505 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2693,Z6898,Z2693,Z2693⟩,⟨Z3420,(R (R Z7678 u108 108) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R Z5103 u22 22) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,Z5966,Z2010,Z2010⟩,⟨(R u117 Z2848 117),Z7109,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3926,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1317,(R Z5218 u91 91),Z1317,Z1317⟩,⟨Z2233,Z6358,Z2233,Z2233⟩,⟨(R u121 Z2981 121),Z7333,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4297,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u78 Z1545 78),Z5404,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6678 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3237,(R Z7477 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z814 1),Z4620,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z5573,Z1813,Z1813⟩,⟨Z2713,(R Z6939 u80 80),Z2713,Z2713⟩,⟨Z3475,(R Z7701 u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,(R (R Z5136 u22 22) u86 86),Z1160,Z1160⟩,⟨(R Z2055 u48 48),Z6062,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2904,Z7138,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4156 u22 22) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,Z5281,Z1349,Z1349⟩,⟨Z2299,Z6449,Z2299,Z2299⟩,⟨(R u121 Z3036 121),(R Z7402 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4356 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u79 Z1599 79),(R Z5427 u91 91),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2611,(R Z6747 u64 64),Z2611,Z2611⟩,⟨(R u112 Z3302 112),Z7586,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R Z890 u22 22),Z4696,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1854 68),Z5728,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),(R Z6981 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3547,Z7733,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1191 32),(R (R Z5168 u22 22) u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2095 57),Z6198,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),(R Z7190 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,(R (R Z4185 u22 22) u86 86),Z387,Z387⟩,⟨(R u32 Z1413 32),(R Z5315 u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2415,Z6521,Z2415,Z2415⟩,⟨Z3100,(R (R Z7430 u80 80) u110 110),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z633 78),Z4469,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5475 u91 91),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2666,(R Z6828 u64 64),Z2666,Z2666⟩,⟨Z3357,Z7646,Z3357,Z3357⟩⟩,⟨⟨Z956,(R (R Z5061 u22 22) u86 86),Z956,Z956⟩,⟨(R u117 Z1917 117),Z5809,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),(R Z7036 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3595,(R Z7767 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z5087 u22 22) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1976 u110 110),Z5862,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2820 53),(R (R Z7077 u80 80) u108 108),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3874,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1282 u91 91),Z5194,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2189,(R Z6310 u80 80),Z2189,Z2189⟩,⟨(R u57 Z2950 57),(R Z7256 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4256 u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1496,Z5369,Z1496,Z1496⟩,⟨(R u112 (R (R (R Z2502 u80 80) u108 108) u110 110) 112),(R Z6588 u110 110),(R u112 (R (R (R Z2502 u80 80) u108 108) u110 110) 112),(R u112 (R (R (R Z2502 u80 80) u108 108) u110 110) 112)⟩,⟨Z3183,(R Z7454 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z747 79),Z4544,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1755 106),Z5528,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2697,Z6905,Z2697,Z2697⟩,⟨Z3427,(R (R Z7684 u64 64) u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5109 u22 22) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2024,Z5986,Z2024,Z2024⟩,⟨(R Z2881 u64 64),(R Z7114 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4124 u22 22) u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1328,Z5226,Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z6378,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3001 57),Z7341,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z523,Z4309,Z523,Z523⟩,⟨(R u32 Z1555 32),Z5408,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2581,(R Z6716 u80 80),Z2581,Z2581⟩,⟨Z3247,(R (R (R Z7482 u64 64) u80 80) u108 108),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z845 65),Z4636,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5586,Z1817,Z1817⟩,⟨Z2717,(R (R Z6945 u64 64) u80 80),Z2717,Z2717⟩,⟨Z3493,(R Z7711 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3782,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1167,(R (R Z5144 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2060,Z6094,Z2060,Z2060⟩,⟨Z2908,Z7155,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4166 u22 22) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1365,Z5290,Z1365,Z1365⟩,⟨Z2320,Z6456,Z2320,Z2320⟩,⟨Z3072,(R Z7411 u80 80),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z580 68),(R Z4361 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1609 32),(R Z5443 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2635,Z6762,Z2635,Z2635⟩,⟨Z3317,(R Z7625 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z911 u86 86),Z4708,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z6990,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3564,(R Z7737 u110 110),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1215,(R (R Z5178 u22 22) u86 86),Z1215,Z1215⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6222,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2932 121),(R Z7195 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4192,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5323 u91 91),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u112 Z2429 112),Z6533,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3104 u108 108),(R Z7434 u80 80),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u79 Z639 79),Z4489,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1689 65),(R Z5479 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2672,(R Z6847 u64 64),Z2672,Z2672⟩,⟨Z3376,Z7650,Z3376,Z3376⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5067 u22 22) u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1937,Z5813,Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z7041,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3615,(R (R (R Z7845 u64 64) u108 108) u110 110),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27984 ok27984)
