import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s23444 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1135043454465704056) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 126457528238156) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 8559982885914686996500) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136904768684216)) (node (node (lf 112711552835723) (lf 98967723868206) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959840803) (lf 9298167937122211463254) (lf 3959840803) (lf 3959840803)) (node (lf 136904298930329) (lf 846759197478977558) (lf 136904298930329) (lf 136904298930329)) (lf 3309873)) (node (node (lf 14563877015) (lf 981883680853753908) (lf 14563877015) (lf 14563877015)) (node (lf 4094074925) (lf 114355853836368) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 6936723459416915230756) (lf 6510288977) (lf 6510288977)) (lf 3359079)) (node (node (lf 1335331) (lf 9372062982216054931510) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 828739303558807564) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 120952588042302) (lf 8389501029) (lf 8389501029)) (lf 1116991672560844852))) (node (node (node (lf 7158066364012550996100) (lf 8264961094718503436332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 117661569302606) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 6936723450620822208532) (lf 123709085573321) (lf 123709085573321)) (lf 8523604031)) (node (node (lf 5435957261) (lf 8043744282121173909550) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930803) (lf 126458467762266) (lf 34638441930803) (lf 34638441930803)) (node (lf 120960977551514) (lf 6494001596149522546714) (lf 120960977551514) (lf 120960977551514)) (lf 3391803)) (node (node (lf 12550627467) (lf 9371954894725486215220) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 6051198665889813790732) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 6936804525309719674918) (lf 1876069) (lf 1876069)) (lf 3391859)) (node (node (lf 99517413499043) (lf 8265105217603160948794) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 882782499087351820) (lf 15638077641) (lf 15638077641)) (lf 8523735119) (lf 1026922978548154426))) (node (node (node (lf 1630343) (lf 9298077842039919706156) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 136353267253326) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 7674692292762348781588) (lf 48933972254741) (lf 48933972254741)) (lf 3383707)) (node (node (lf 10403094675) (lf 139649654702126) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 126459138850916) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 747685505382268960) (lf 6510321741) (lf 6510321741)) (lf 3490127)) (node (node (lf 4093911061) (lf 918834385179476022) (lf 4093911061) (lf 4093911061)) (node (lf 13624729795) (lf 693631312589963276) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166769830) (lf 96763331985456) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3539325)) (node (node (lf 127005875298467) (lf 9372062984415078187066) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893197963) (lf 6051252710184853962766) (lf 13893197963) (lf 13893197963)) (lf 13651140117477859147826) (lf 123154228576340))) (node (node (node (lf 1646761) (lf 9150566939844758159404) (lf 1646761) (lf 1646761)) (node (lf 1071952929991475342) (lf 1135030259721961556) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564384919) (lf 8117540251321749930004) (lf 14564384919) (lf 14564384919)) (lf 3244321)) (node (node (lf 12282175639) (lf 102266661453876) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 846753702403866636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701915) (lf 8117414157129253093408) (lf 69825498701915) (lf 69825498701915)) (lf 3359067)) (node (node (lf 10805764239) (lf 9298122883533751631926) (lf 10805764239) (lf 10805764239)) (node (lf 1630279) (lf 6936714439023520940044) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 103360401752124) (lf 893003) (lf 893003)) (lf 963864887183458348)) (node (node (lf 11342766245) (lf 8043744298613848326220) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 7674674275065304383502) (lf 121510062301325) (lf 121510062301325)) (lf 2089175) (lf 15301910628)))) (node (node (node (node (lf 1335429) (lf 9371729710346070769708) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 139651667968076) (lf 11745452195) (lf 11745452195)) (node (lf 1071971074416656582) (lf 720657308400746516) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1007675)) (node (node (lf 918828891648401540) (lf 9150404811357684154414) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025198314593337380) (lf 9298194958719975735382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117012018962432152) (lf 936831192174034966) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3424565)) (node (node (lf 12416458905) (lf 1116991671688134708) (lf 12416458905) (lf 12416458905)) (node (lf 12685107381) (lf 120952923603036) (lf 12685107381) (lf 12685107381)) (node (lf 123709890961617) (lf 846766894060372004) (lf 123709890961617) (lf 123709890961617)) (lf 3506535)) (node (node (lf 11208532131) (lf 112162668904506) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 7674692288364302270476) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 936856480941473860) (lf 8389500973) (lf 8389500973)) (lf 918834388467810358))) (node (node (node (lf 565253) (lf 837764094328520748) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 8265123242996786741326) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322191048) (lf 792714902438805524) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523849825)) (node (node (lf 9731956877) (lf 119858445107246) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 138553095848026) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555817045) (lf 8117414153830718210074) (lf 53332555817045) (lf 53332555817045)) (lf 3522875)) (node (node (lf 981886983751221386) (lf 9298194940028278063156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685025441) (lf 666609714825691148) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076771388835266596) (lf 990883183661137958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539315)) (node (node (lf 125906229469349) (lf 8265123232001670463546) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167996995) (lf 972854491634925580) (lf 5167996995) (lf 5167996995)) (lf 16040911055) (lf 12483354682))) (node (node (node (lf 1253511) (lf 113261241024556) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 981902372551442516) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726246480931749908) (lf 8560136008302017871892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3260681)) (node (node (lf 3556974613) (lf 7527091336166825705524) (lf 3556974613) (lf 3556974613)) (node (lf 12416622761) (lf 138553766936676) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 7969786161343779700768) (lf 8389369941) (lf 8389369941)) (lf 3375445)) (node (node (lf 6241624097) (lf 9150503894947532996662) (lf 6241624097) (lf 6241624097)) (node (lf 55530505150531) (lf 693631314737446924) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500738601) (lf 7231970454783723536440) (lf 66527500738601) (lf 66527500738601)) (lf 3441023)) (node (node (lf 8486322021408760414342) (lf 8043708269816829296716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 7969714093854136991758) (lf 42336231399437) (lf 42336231399437)) (lf 8121131061) (lf 688135))) (node (node (node (lf 10403029131) (lf 9298167914032467279916) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 15435874388) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 6125039690877872898070) (lf 53332287348821) (lf 53332287348821)) (lf 3227941)) (node (node (lf 14429905047) (lf 7896125296833490157620) (lf 14429905047) (lf 14429905047)) (node (lf 12617998506) (lf 972858890016981012) (lf 12617998506) (lf 12617998506)) (node (lf 52232909938767) (lf 936836688792502304) (lf 52232909938767) (lf 52232909938767)) (lf 3490139)) (node (node (lf 10738679958) (lf 9298140897932261146678) (lf 10738679958) (lf 10738679958)) (node (lf 98531217821732469624815622) (lf 6936723446222775697420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 972880879913992252) (lf 811083) (lf 811083)) (lf 1116987274514333740)) (node (node (lf 11879653541) (lf 9371909871923351961676) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132676) (lf 7674728318260832927758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1761463) (lf 15436144742)))) (node (node (node (node (lf 1335431) (lf 8264952087519248678956) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 981897974504915022) (lf 1417261) (lf 1417261)) (node (lf 1071970524325265550) (lf 8560009907512451268628) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980476124)) (node (node (lf 13892706443) (lf 9150422825756193669166) (lf 13892706443) (lf 13892706443)) (node (lf 101716973625493) (lf 9298276023513268551766) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961290) (lf 6936696432321592819738) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359031)) (node (node (lf 1269787) (lf 9298122882434240004148) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 6493893502061884063756) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709823844560) (lf 1044925280483262500) (lf 123709823844560) (lf 123709823844560)) (lf 3359083)) (node (node (lf 1351717) (lf 8043708259921224646714) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 8560136003903971360780) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 990900775981645894) (lf 15906676909) (lf 15906676909)) (lf 12214919222))) (node (node (node (lf 1613957) (lf 9150422824656682041388) (lf 1613957) (lf 1613957)) (node (lf 103915460010125) (lf 9371927887421373104206) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229187940496) (lf 6936804515414115024916) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3162371)) (node (node (lf 11879456909) (lf 123156980039726) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 9372081016405773746266) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 990876586725834778) (lf 68725718605909) (lf 68725718605909)) (lf 3342661)) (node (node (lf 6241394715) (lf 139650057355316) (lf 6241394715) (lf 6241394715)) (node (lf 12617973920) (lf 8559955859918876213260) (lf 12617973920) (lf 12617973920)) (node (lf 127558718357668) (lf 936839988267057190) (lf 127558718357668) (lf 127558718357668)) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 9298167921729048674362) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107521091) (lf 6493920524759159963662) (lf 6107521091) (lf 6107521091)) (lf 16040714415) (lf 1026932874152804428))) (node (node (node (lf 1253509) (lf 11543412780) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 1144031961552699476) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 990873288056487956) (lf 48934106488855) (lf 48934106488855)) (lf 3162383)) (node (node (lf 83572884127876) (lf 100067638165556) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622825) (lf 138553901154406) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766861) (lf 828750296527601696) (lf 139103053766861) (lf 139103053766861)) (lf 3490133)) (node (node (lf 6241624077) (lf 113261912113206) (lf 6241624077) (lf 6241624077)) (node (lf 97926681079912863791333380) (lf 6789122472035066576908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899593) (lf 990893079265787960) (lf 136904835899593) (lf 136904835899593)) (lf 3178881)) (node (node (lf 2751782949) (lf 963882476215369804) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947084) (lf 7674584203072756809742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7852564565) (lf 14362402902))) (node (node (node (lf 11476787339) (lf 9298194935630231552044) (lf 11476787339) (lf 11476787339)) (node (lf 11879686289) (lf 1135043453861691476) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 738672806421889046) (lf 66526963769431) (lf 66526963769431)) (lf 3375405)) (node (node (lf 5972893719) (lf 8486421107193269551156) (lf 5972893719) (lf 5972893719)) (node (lf 12550750362) (lf 846777891659677752) (lf 12550750362) (lf 12550750362)) (node (lf 12913153249393756520526) (lf 1044923081460006944) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3277151)) (node (node (lf 1318945) (lf 9371954895824997842998) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 792710504392294412) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 1044942872669356094) (lf 1958125) (lf 1958125)) (lf 819754097153851444)) (node (node (lf 15637815465) (lf 9298140910026889052236) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 5903651739295679725588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121032793) (lf 16912449541)))) (node (node (node (node (lf 1597579) (lf 6863008545114027376684) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 8043744299713359953998) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396644407632368042000) (lf 7969732111551181389844) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 139104060407996)) (node (node (lf 2214731791) (lf 113261375242286) (lf 2214731791) (lf 2214731791)) (node (lf 103366442524820) (lf 9298167939321234718810) (lf 103366442524820) (lf 103366442524820)) (node (lf 104576584825607806998102042) (lf 720660609083113498) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3522871)) (node (node (lf 6107127819) (lf 9298140896832749518900) (lf 6107127819) (lf 6107127819)) (node (lf 139100905971885) (lf 7969633027961332547596) (lf 139100905971885) (lf 139100905971885)) (node (lf 827491) (lf 6936768496512700645414) (lf 827491) (lf 827491)) (lf 3539307)) (node (node (lf 88255274378863047984037892) (lf 12482936890) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 990868890009976844) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 1044953867785846872) (lf 1957999) (lf 1957999)) (lf 918836587491065914))) (node (node (node (lf 581639) (lf 7896125292435443646508) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 125358150811726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 828743701605318676) (lf 5704933395) (lf 5704933395)) (lf 3416479)) (node (node (lf 14027202705) (lf 126455514972206) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 6789149504627947126816) (lf 8389369947) (lf 8389369947)) (lf 3440973)) (node (node (lf 4093861901) (lf 8264979114614571089974) (lf 4093861901) (lf 4093861901)) (node (lf 1597507) (lf 6051225687487578062860) (lf 1597507) (lf 1597507)) (node (lf 13208364209916567371814) (lf 7674692308155511570480) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3416479)) (node (node (lf 56628540153895) (lf 126456320278586) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698520779) (lf 675618015739559950) (lf 14698520779) (lf 14698520779)) (lf 958515) (lf 1135019265209892940))) (node (node (node (lf 1384593) (lf 9150548925446248644652) (lf 1384593) (lf 1384593)) (node (lf 792729753094504590) (lf 1135026961187029076) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12617969311018801217558) (lf 8117450179329202356244) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3375389)) (node (node (lf 1237015) (lf 837768492375031860) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 139654620758136) (lf 34638710399003) (lf 34638710399003)) (node (lf 138553297944780) (lf 846764695037116448) (lf 138553297944780) (lf 138553297944780)) (lf 3473751)) (node (node (lf 10478164998019837231116) (lf 12214501430) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 8412634141899923931268) (lf 7969714092754625363980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 1044936275599802424) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 819749699107340332)) (node (node (lf 7046766629) (lf 13690896460) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 6936768483318561112078) (lf 114912724082829) (lf 114912724082829)) (lf 2040039) (lf 14630469639))) (node (node (node (lf 5167489035) (lf 9298276000423524368428) (lf 5167489035) (lf 5167489035)) (node (lf 3557187603) (lf 119861129461846) (lf 3557187603) (lf 3557187603)) (node (lf 123709622509769) (lf 747680007824130070) (lf 123709622509769) (lf 123709622509769)) (lf 3522863)) (node (node (lf 3825475609) (lf 7896134304032744914996) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 103360737558588) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 8117540257918819696672) (lf 6510338129) (lf 6510338129)) (lf 3391845)) (node (node (lf 1319057) (lf 136351656640566) (lf 1319057) (lf 1319057)) (node (lf 8486466157489772093574) (lf 8560081960708442816524) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958059) (lf 114355518177342) (lf 1958059) (lf 1958059)) (lf 981883683739484212)) (node (node (lf 3154485291) (lf 9371954907919625748556) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 693635710636474388) (lf 44535523106831) (lf 44535523106831)) (lf 16712016089) (lf 17046683653))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6715398563727063498796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 9298194953222417596492) (lf 11611234467) (lf 11611234467)) (node (lf 131405666967751) (lf 6125039689778361270292) (lf 131405666967751) (lf 131405666967751)) (lf 1024123)) (node (node (lf 774698310208405636) (lf 9297969756748374245422) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 9371954913417183887446) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570696) (lf 846759199626461206) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3326257)) (node (node (lf 10805780629) (lf 1008905279020630068) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 990910671921840216) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287299617) (lf 6936768495413189017636) (lf 53332287299617) (lf 53332287299617)) (lf 3408231)) (node (node (lf 2617548835) (lf 9372080996614564446262) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 846753699920838668) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 7674737355146901635140) (lf 7315693645) (lf 7315693645)) (lf 1135006071070359604))) (node (node (node (lf 106501) (lf 100067101294636) (lf 106501) (lf 106501)) (node (lf 103915728511147) (lf 9150548944137946316878) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085573265) (lf 747678906165018644) (lf 123709085573265) (lf 123709085573265)) (lf 14093884496544365527102)) (node (node (lf 3288604689) (lf 117659421818926) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 9150621008329054142554) (lf 34638441930791) (lf 34638441930791)) (node (lf 120960977551514) (lf 747682204699901978) (lf 120960977551514) (lf 120960977551514)) (lf 3440955)) (node (node (lf 14698111115) (lf 125356405981236) (lf 14698111115) (lf 14698111115)) (node (lf 69823216672815) (lf 6124985642184786214924) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 8117396146029278461990) (lf 57731139018789) (lf 57731139018789)) (lf 3424627)) (node (node (lf 125905692565667) (lf 117660227125306) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 8560181039900245147660) (lf 15638143177) (lf 15638143177)) (lf 8523735087) (lf 12482723845))) (node (node (node (lf 335897) (lf 9371864818334892130348) (lf 335897) (lf 335897)) (node (lf 34637904994343) (lf 138552290541646) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726248130400632900) (lf 7969840197942238478356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178761)) (node (node (lf 10403111059) (lf 9298276001523035996206) (lf 10403111059) (lf 10403111059)) (node (lf 12416639145) (lf 9298194966416557129828) (lf 12416639145) (lf 12416639145)) (node (lf 8389402717) (lf 8560036935707285307424) (lf 8389402717) (lf 8389402717)) (lf 3178833)) (node (node (lf 6241394709) (lf 7896125297933001785398) (lf 6241394709) (lf 6241394709)) (node (lf 111063963566275) (lf 7674539165976971395084) (lf 111063963566275) (lf 111063963566275)) (node (lf 1908841) (lf 1044931877553029168) (lf 1908841) (lf 1908841)) (lf 3359103)) (node (node (lf 127005875364007) (lf 9372080998813587701818) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504387) (lf 6125039686479826386958) (lf 14698504387) (lf 14698504387)) (lf 8389599349) (lf 125353251864660))) (node (node (node (lf 7379454317793767374980) (lf 9298140892434703007788) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1144037459110920276) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 972858889681436692) (lf 14430036119) (lf 14430036119)) (lf 3277089)) (node (node (lf 14429659287) (lf 9297996781644673400884) (lf 14429659287) (lf 14429659287)) (node (lf 94905178115550791936065562) (lf 972854491970469900) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001999) (lf 846764697184600096) (lf 53332690001999) (lf 53332690001999)) (lf 3391835)) (node (node (lf 10403111055) (lf 8486484158687564480566) (lf 10403111055) (lf 10403111055)) (node (lf 47834057990211) (lf 7674584201973245181964) (lf 47834057990211) (lf 47834057990211)) (node (lf 892971) (lf 1044938474622795836) (lf 892971) (lf 892971)) (lf 981879285692973100)) (node (node (lf 11879653543) (lf 8265105227498765598796) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 882783596854099982) (lf 130306155323533) (lf 130306155323533)) (lf 2089143) (lf 1117018060839911524)))) (node (node (node (node (lf 1597573) (lf 6862999537914772619308) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 9372062994310682837068) (lf 12550791339) (lf 12550791339)) (node (lf 936862535504150670) (lf 7969714097152671875092) (lf 936862535504150670) (lf 936862535504150670)) (lf 2072701)) (node (node (lf 1171471) (lf 9297978763947629002798) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 136353804124246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867454455960) (lf 990874387702579222) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3473717)) (node (node (lf 14563942553) (lf 1144013269855010868) (lf 14563942553) (lf 14563942553)) (node (lf 12685107373) (lf 5903597691702104670220) (lf 12685107373) (lf 12685107373)) (node (lf 123709890961569) (lf 7231970443788607258660) (lf 123709890961569) (lf 123709890961569)) (lf 3539303)) (node (node (lf 11476967587) (lf 9150503897146556252218) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 7969840193544191967244) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 8560262135479863541828) (lf 7315497005) (lf 7315497005)) (lf 981884783251111990))) (node (node (node (lf 1155205) (lf 8043618180232095678508) (lf 1155205) (lf 1155205)) (node (lf 130304007577765) (lf 119860592590926) (lf 130304007577765) (lf 130304007577765)) (node (lf 941365585509941392) (lf 7969786154746709934100) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523817057)) (node (node (lf 11879456911) (lf 9150566940944269787182) (lf 11879456911) (lf 11879456911)) (node (lf 11437260579666835947558) (lf 139652607492186) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 53332555817037) (lf 846761398649716762) (lf 53332555817037) (lf 53332555817037)) (lf 3350935)) (node (node (lf 2214813717) (lf 9371981916323250487348) (lf 2214813717) (lf 2214813717)) (node (lf 12416589985) (lf 7969660049559096819724) (lf 12416589985) (lf 12416589985)) (node (lf 129757943210180) (lf 91265773846566) (lf 129757943210180) (lf 129757943210180)) (lf 3252619)) (node (node (lf 125906229502117) (lf 119859250413626) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107537483) (lf 990868890144440332) (lf 6107537483) (lf 6107537483)) (lf 16040911023) (lf 1116994971095728186))) (node (node (node (lf 1384583) (lf 9371873825534146887724) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 1008923970718318676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400518164) (lf 882786895388983316) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3293449)) (node (node (lf 5704458261) (lf 819754093865517108) (lf 5704458261) (lf 5704458261)) (node (lf 12416622745) (lf 139653278580836) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 792721501656055840) (lf 8389369933) (lf 8389369933)) (lf 3391829)) (node (node (lf 4093812749) (lf 9371864823832450269238) (lf 4093812749) (lf 4093812749)) (node (lf 46734412161093) (lf 8559982881516640485388) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757233557544) (lf 846777891324133432) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3473791)) (node (node (lf 8486322024707362447494) (lf 8265069198701746569292) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388872717) (lf 720654012013346830) (lf 44535388872717) (lf 44535388872717)) (lf 8389566565) (lf 136348368306260))) (node (node (node (lf 11476770955) (lf 9371954890327439704108) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 16643981396) (lf 11879702697) (lf 11879702697)) (node (lf 48934106603593) (lf 6789122477532624715798) (lf 48934106603593) (lf 48934106603593)) (lf 3309861)) (node (node (lf 7896026202252887867526) (lf 8043699249423435006004) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12617998490) (lf 990873288526495764) (lf 12617998490) (lf 12617998490)) (node (lf 69825364451415) (lf 972865486348337184) (lf 69825364451415) (lf 69825364451415)) (lf 3539291)) (node (node (lf 10738679950) (lf 9371927874227233570870) (lf 10738679950) (lf 10738679950)) (node (lf 113812943986883) (lf 747674508118507532) (lf 113812943986883) (lf 113812943986883)) (node (lf 811051) (lf 990895278423507004) (lf 811051) (lf 811051)) (lf 1135001673023848492)) (node (node (lf 12416524453) (lf 8265123241897275113548) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 882783598598979598) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144050660230742198) (lf 1135033558995271782)))) (node (node (node (node (lf 1597575) (lf 98967589650476) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 1026933971449708622) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 6936714443421567451156) (lf 1712209) (lf 1712209)) (lf 16980476092)) (node (node (lf 13892968591) (lf 112161863598126) (lf 13892968591) (lf 13892968591)) (node (lf 103915996881045) (lf 9372062999808240975958) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608357357961242) (lf 720660606935629850) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408183)) (node (node (lf 3959644179) (lf 9371909858729212428340) (lf 3959644179) (lf 3959644179)) (node (lf 12685058221) (lf 6936615359831718608908) (lf 12685058221) (lf 12685058221)) (node (lf 123709823844512) (lf 8560181053094384680996) (lf 123709823844512) (lf 123709823844512)) (lf 3441003)) (node (node (lf 55528357404707) (lf 113262180548666) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027399367) (lf 882782497342472204) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 972891875030270032) (lf 16980484301) (lf 16980484301)) (lf 1116992772072472630))) (node (node (node (lf 122887) (lf 9297996777246626889772) (lf 122887) (lf 122887)) (node (lf 130304812884133) (lf 123159127523406) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 828743699457835028) (lf 5839167571) (lf 5839167571)) (lf 3195139)) (node (node (lf 14026940557) (lf 9298167915131978907694) (lf 14026940557) (lf 14026940557)) (node (lf 12416639127) (lf 125359358771296) (lf 12416639127) (lf 12416639127)) (node (lf 6241869909) (lf 6936714450018637217824) (lf 6241869909) (lf 6241869909)) (lf 3211591)) (node (node (lf 1812111373) (lf 9372062981116543303732) (lf 1812111373) (lf 1812111373)) (node (lf 12617908384) (lf 6936651388628737638412) (lf 12617908384) (lf 12617908384)) (node (lf 129757741613220) (lf 846773491130138672) (lf 129757741613220) (lf 129757741613220)) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 9371954898024021098554) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107521035) (lf 666610814337318926) (lf 6107521035) (lf 6107521035)) (lf 1144045712428351662) (lf 1035940073407561804))) (node (node (node (lf 1384581) (lf 1116987273641623596) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 1008926169741606996) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641372183) (lf 81370169196564) (lf 52232641372183) (lf 52232641372183)) (lf 3162391)) (node (node (lf 810731505810817156) (lf 9297978767246163886132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622809) (lf 139653412798566) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 7969822190140798730272) (lf 139103322218701) (lf 139103322218701)) (lf 3539285)) (node (node (lf 10478164982626674442252) (lf 9371873831031705026614) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 125907840311491) (lf 6936696424625011425292) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899561) (lf 891813887597920312) (lf 136904835899561) (lf 136904835899561)) (lf 3244417)) (node (node (lf 3825541159) (lf 981896874993287244) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939107644646129676) (lf 6936723447322287325198) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7852564533) (lf 1026940570734198874))) (node (node (node (lf 11476885643) (lf 136350985551916) (lf 11476885643) (lf 11476885643)) (node (lf 797232803100295312) (lf 1144050653250650196) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769429) (lf 6936723451720333836310) (lf 66526963769429) (lf 66526963769429)) (lf 3440941)) (node (node (lf 2214797333) (lf 112162266251316) (lf 2214797333) (lf 2214797333)) (node (lf 1548349) (lf 990893079735795768) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 882793494203629600) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 1297089471455625232) (lf 125356540198966) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023109831) (lf 7674638245168773726220) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 108857959956542) (lf 1941707) (lf 1941707)) (lf 837768495663366196)) (node (node (lf 15637881001) (lf 9371927886321861476428) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898083468) (lf 6125012668180596998164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121032761) (lf 16912523388)))) (node (node (node (node (lf 1335443) (lf 7527091331768779194412) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 8265105228598277226574) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858317001) (lf 8117306064141126238228) (lf 114912858317001) (lf 114912858317001)) (lf 2089087)) (node (node (lf 3288473615) (lf 9371873826633658515502) (lf 3288473615) (lf 3288473615)) (node (lf 101167217803412) (lf 9371954915616207143002) (lf 101167217803412) (lf 101167217803412)) (node (lf 121510733373595) (lf 8560009910810986151962) (lf 121510733373595) (lf 121510733373595)) (lf 3277113)) (node (node (lf 6107389979) (lf 9371927873127721943092) (lf 6107389979) (lf 6107389979)) (node (lf 1135011022429913260) (lf 639588119208902668) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 843875) (lf 7969786164642314584102) (lf 843875) (lf 843875)) (lf 3285391)) (node (node (lf 88255274414891845003001860) (lf 1116994970223018042) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270277) (lf 76972122685452) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 1044956066809102428) (lf 8523735143) (lf 8523735143)) (lf 102263507550266))) (node (node (node (lf 1171591) (lf 8043699245025388494892) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486540) (lf 9371972923417646891086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 846758097967349780) (lf 6107619411) (lf 6107619411)) (lf 3449251)) (node (node (lf 1543675923) (lf 9298194936729743179822) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 139653010145376) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767885) (lf 747685503234785312) (lf 53332555767885) (lf 53332555767885)) (lf 3457357)) (node (node (lf 6241345549) (lf 102266795671606) (lf 6241345549) (lf 6241345549)) (node (lf 4765294659) (lf 6125012663782550487052) (lf 4765294659) (lf 4765294659)) (node (lf 13208364209366475784230) (lf 7969840213335401267248) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3441021)) (node (node (lf 56628540203047) (lf 136351925076026) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 6125012664882062114830) (lf 13758980235) (lf 13758980235)) (lf 811091) (lf 13825515598))) (node (node (node (lf 1646737) (lf 9298122878036193493036) (lf 1646737) (lf 1646737)) (node (lf 1071953480082866342) (lf 1144034160575987796) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12617996332616565440534) (lf 882786897133862932) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3490077)) (node (node (lf 10256632912558071889926) (lf 8043618184630142189620) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638576115755) (lf 139654889193596) (lf 34638576115755) (lf 34638576115755)) (node (lf 138553499295948) (lf 7231970441589584003104) (lf 138553499295948) (lf 138553499295948)) (lf 3490135)) (node (node (lf 10478164998020239884300) (lf 1135007169977679926) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1026930679425286276) (lf 8117288045344570212364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117020816129196200) (lf 882808885621538876) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 837764097616855084)) (node (node (lf 3825606697) (lf 1117004865827668044) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849485) (lf 7969786151448175050766) (lf 121509793849485) (lf 121509793849485)) (lf 2040023) (lf 1117012563281772634))) (node (node (node (lf 5167521805) (lf 9372062976718496792620) (lf 5167521805) (lf 5167521805)) (node (lf 3959873587) (lf 9298140915524447191126) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930391) (lf 6936768487716607623190) (lf 136904298930391) (lf 136904298930391)) (lf 3178801)) (node (node (lf 5972959257) (lf 8265069185507607035956) (lf 5972959257) (lf 5972959257)) (node (lf 4094124077) (lf 6644547646) (lf 4094124077) (lf 4094124077)) (node (lf 6510338081) (lf 972865486751203360) (lf 6510338081) (lf 6510338081)) (lf 3424613)) (node (node (lf 15100813457) (lf 138550679928886) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 6936804511016068513804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1663147) (lf 1044949469739221054) (lf 1663147) (lf 1663147)) (lf 1026919680013271092)) (node (node (lf 3959791659) (lf 125358016593996) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 7969687075554907602964) (lf 52232238784527) (lf 52232238784527)) (lf 16712016057) (lf 17046741118))))) (node (node (node (node (node (lf 1138821) (lf 6862972516317008347180) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 136353133035596) (lf 12550774955) (lf 12550774955)) (node (lf 114912858267791) (lf 6789122476433113088020) (lf 114912858267791) (lf 114912858267791)) (lf 1040507)) (node (node (lf 918813498284261508) (lf 8264961095818015064110) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 125358687682646) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 990874387568115734) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3375413)) (node (node (lf 12416393365) (lf 1026919677798547508) (lf 12416393365) (lf 12416393365)) (node (lf 8389107765) (lf 118753900347480) (lf 8389107765) (lf 8389107765)) (node (lf 6510288929) (lf 792723700679311396) (lf 6510288929) (lf 6510288929)) (lf 3424615)) (node (node (lf 3422855203) (lf 918836584202731578) (lf 3422855203) (lf 3422855203)) (node (lf 7047028807) (lf 7231970430594467725324) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 891820484667686980) (lf 7315693613) (lf 7315693613)) (lf 1135006071204577332))) (node (node (node (lf 172037) (lf 9371765739143089799212) (lf 172037) (lf 172037)) (node (lf 103915460059301) (lf 9298122896727891165262) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085556937) (lf 8117315071340380995604) (lf 123709085556937) (lf 123709085556937)) (lf 2089198)) (node (node (lf 5436088337) (lf 9298122879135705120814) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 9298194960918998990938) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698496154) (lf 8117315074638915878938) (lf 14698496154) (lf 14698496154)) (lf 3473723)) (node (node (lf 14698373275) (lf 9371972909123995729972) (lf 14698373275) (lf 14698373275)) (node (lf 12685090993) (lf 6789068428839538032652) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280644) (lf 846767993571999782) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473779)) (node (node (lf 125906229436579) (lf 9298122885732774887482) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 7969930265536739541004) (lf 1663051) (lf 1663051)) (lf 7449731119) (lf 12483338298))) (node (node (node (lf 79791760605869320014184452) (lf 927836086876094508) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 139651802185806) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762089264516544363790356) (lf 8117414150532183326740) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3211529)) (node (node (lf 1220629) (lf 9372062977818008420398) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 9371981942711529554020) (lf 12416639129) (lf 12416639129)) (node (lf 68725718556749) (lf 792721499508572192) (lf 68725718556749) (lf 68725718556749)) (lf 3244369)) (node (node (lf 4093911053) (lf 8412634131997808754742) (lf 4093911053) (lf 4093911053)) (node (lf 1613893) (lf 7969687071156861091852) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 936845485825196080) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 6715398561535624495238) (lf 927853679062138956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698504331) (lf 6493974567954688507918) (lf 14698504331) (lf 14698504331)) (lf 8121131109) (lf 688133))) (node (node (node (lf 1006739467) (lf 9371927868729675431980) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365801) (lf 15301640276) (lf 26941189365801) (lf 26941189365801)) (node (lf 118761685827734) (lf 990873288190951444) (lf 118761685827734) (lf 118761685827734)) (lf 3293473)) (node (node (lf 12282159251) (lf 9371783757939645825076) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 76972458491916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701911) (lf 8560136014899087638560) (lf 69825498701911) (lf 69825498701911)) (lf 3440987)) (node (node (lf 87971266216078) (lf 119858981978166) (lf 87971266216078) (lf 87971266216078)) (node (lf 56630687948871) (lf 8117306059743079727116) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 7969930291925018607676) (lf 909387) (lf 909387)) (lf 1026915281966759980)) (node (node (lf 12416524455) (lf 117661435084876) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 78071634313230) (lf 121509793800333) (lf 121509793800333)) (lf 1892567) (lf 1135032459349426276)))) (node (node (node (node (lf 1138823) (lf 7527082324569524437036) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 9372081008709192351820) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656526) (lf 8117288049742616723476) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 114852565098911132447113276)) (node (node (lf 9961448974183116652550) (lf 8264979110216524578862) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025196665124454420) (lf 138552827412566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 6125039693076896153626) (lf 1794139) (lf 1794139)) (lf 3506485)) (node (node (lf 14564139161) (lf 8265105214304626065460) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 6051171644292049518604) (lf 16980091067) (lf 16980091067)) (node (lf 123709890896033) (lf 7674692301558441803812) (lf 123709890896033) (lf 123709890896033)) (lf 3228009)) (node (node (lf 11476983971) (lf 9371864826031473524794) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 8117414146134136815628) (lf 7047094345) (lf 7047094345)) (node (lf 16980484325) (lf 990899676470018116) (lf 16980484325) (lf 16980484325)) (lf 1026920779524898870))) (node (node (node (lf 1220741) (lf 8264979109117012951084) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 9150566958536455831630) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322190992) (lf 792714904586289172) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8389599329)) (node (node (lf 14026940559) (lf 9298140893534214635566) (lf 14026940559) (lf 14026940559)) (node (lf 11437260579666835947542) (lf 9298276025712291807322) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 6510321755) (lf 990876586591371290) (lf 6510321755) (lf 6510321755)) (lf 3547567)) (node (node (lf 2214813709) (lf 136351522422836) (lf 2214813709) (lf 2214813709)) (node (lf 103366442483872) (lf 8117234002149041668108) (lf 103366442483872) (lf 103366442483872)) (node (lf 129757943210148) (lf 7674737338654227218470) (lf 129757943210148) (lf 129757943210148)) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 9371927876426256826426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5167996939) (lf 8560280119092047478796) (lf 5167996939) (lf 5167996939)) (lf 17114718415) (lf 1135009369605242938))) (node (node (node (lf 1646727) (lf 963864884029325356) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 14362001492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 936830091722735636) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 5704687637) (lf 8043600170231632674868) (lf 5704687637) (lf 5704687637)) (node (lf 16711622837) (lf 9372081021903331885156) (lf 16711622837) (lf 16711622837)) (node (lf 123709890977997) (lf 8560081971703559094304) (lf 123709890977997) (lf 123709890977997)) (lf 3424597)) (node (node (lf 6241296397) (lf 7896134305132256542774) (lf 6241296397) (lf 6241296397)) (node (lf 55531042086981) (lf 6125039685380314759180) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835916005) (lf 8560136028093227171896) (lf 136904835916005) (lf 136904835916005)) (lf 3506559)) (node (node (lf 8486322024707295297670) (lf 113263388508236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947140) (lf 8560009904213916385294) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389566549) (lf 1026938371710943318))) (node (node (node (lf 13624254603) (lf 125355869110316) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 16912449620) (lf 11879702673) (lf 11879702673)) (node (lf 66526426882133) (lf 720658407912374294) (lf 66526426882133) (lf 66526426882133)) (lf 3326245)) (node (node (lf 2214797335) (lf 8265060178308352278580) (lf 2214797335) (lf 2214797335)) (node (lf 103366643761306) (lf 846761398985261082) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825364451407) (lf 990879885126254624) (lf 69825364451407) (lf 69825364451407)) (lf 3162463)) (node (node (lf 10738647182) (lf 123157516910646) (lf 10738647182) (lf 10738647182)) (node (lf 118211393151171) (lf 8117315066942334484492) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 1044938474623057980) (lf 614443) (lf 614443)) (lf 11678031918)) (node (node (lf 15637749925) (lf 8412697194487219961932) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 6789077440436839301140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2039929) (lf 16643981317)))) (node (node (node (node (lf 1204363) (lf 9297969755648862617644) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 13825114190) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 738671706910261268) (lf 53331750412365) (lf 53331750412365)) (lf 16980345020)) (node (node (lf 7600842263877932630150) (lf 7896134300734210031662) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 846777897163456660) (lf 9372081014206750490710) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 104576584825608357357895706) (lf 7969714100451206758426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424567)) (node (node (lf 6107127827) (lf 8412697181293080428596) (lf 6107127827) (lf 6107127827)) (node (lf 16980091061) (lf 639588117061419020) (lf 16980091061) (lf 16980091061)) (node (lf 123709823778976) (lf 990882084283973668) (lf 123709823778976) (lf 123709823778976)) (lf 3457387)) (node (node (lf 55528894275619) (lf 9371873833230728282170) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564270279) (lf 936825693676224524) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 990906273539784784) (lf 16980484269) (lf 16980484269)) (lf 1135007170581987382))) (node (node (node (lf 188423) (lf 9371783753541599313964) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 9298167932724164952142) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 7231952420594004721684) (lf 6107603027) (lf 6107603027)) (lf 3260675)) (node (node (lf 11879587985) (lf 9371954891426951331886) (lf 11879587985) (lf 11879587985)) (node (lf 12282290327) (lf 126458870415456) (lf 12282290327) (lf 12282290327)) (node (lf 68725718605901) (lf 738678303980027936) (lf 68725718605901) (lf 68725718605901)) (lf 3260743)) (node (node (lf 4093861909) (lf 9372080995515052818484) (lf 4093861909) (lf 4093861909)) (node (lf 12349472928) (lf 675616914080448524) (lf 12349472928) (lf 12349472928)) (node (lf 57731273252903) (lf 7231970450385677025328) (lf 57731273252903) (lf 57731273252903)) (lf 3375485)) (node (node (lf 8412526040113757855876) (lf 125356808634426) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893214411) (lf 7674512145478718750734) (lf 13893214411) (lf 13893214411)) (lf 958563) (lf 13691297868))) (node (node (node (lf 1646725) (lf 1144008871808499756) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 1026940568519524436) (lf 131403519221903) (lf 131403519221903)) (node (lf 12617996333166656897094) (lf 1044916484390240276) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3277079)) (node (node (lf 98966046916740) (lf 9371765743541136310324) (lf 98966046916740) (lf 98966046916740)) (node (lf 9150418326558640242840) (lf 9372081023002843512934) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 123160135155916) (lf 8117396142730743578656) (lf 123160135155916) (lf 123160135155916)) (lf 3408215)) (node (node (lf 10478164998020239933460) (lf 1008906378532257846) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 125907840344261) (lf 720652910354235404) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117020816129425608) (lf 972878680890736696) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 783720902088310828)) (node (node (lf 7046766631) (lf 1008918473160163404) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114897932) (lf 7969741115451901263886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7852433461) (lf 14630469637))) (node (node (node (lf 13624369291) (lf 138550008840236) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 1144052852273938516) (lf 3691421747) (lf 3691421747)) (node (lf 103972048106303450790821912) (lf 7305658333195195957270) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3457325)) (node (node (lf 3825410069) (lf 9371864822732938641460) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504365) (lf 990893081346408504) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338141) (lf 7969930276531855818784) (lf 6510338141) (lf 6510338141)) (lf 3514795)) (node (node (lf 1319065) (lf 126456051843126) (lf 1319065) (lf 1319065)) (node (lf 8486430125394151096454) (lf 7969786150348663422988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941675) (lf 1044943972181000254) (lf 1941675) (lf 1941675)) (lf 918833288956182580)) (node (node (lf 8560118009301034123428) (lf 123158993305676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 6789095454835348815892) (lf 1695823) (lf 1695823)) (lf 8120901689) (lf 16912449543)))) (node (node (node (node (lf 1597587) (lf 819749695819005996) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 8412679181188222074958) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573325) (lf 738671709057744916) (lf 123709085573325) (lf 123709085573325)) (lf 8523735135)) (node (node (lf 2214731789) (lf 11677630510) (lf 2214731789) (lf 2214731789)) (node (lf 103366241058964) (lf 125358956118106) (lf 103366241058964) (lf 103366241058964)) (node (lf 14765744330) (lf 6936714446720102334490) (lf 14765744330) (lf 14765744330)) (lf 3309881)) (node (node (lf 12550627475) (lf 123157382692916) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 5682263784414951669772) (lf 34638576148527) (lf 34638576148527)) (node (lf 811075) (lf 792724800190939174) (lf 811075) (lf 811075)) (lf 3482023)) (node (node (lf 99517145063587) (lf 1144016568389894202) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638012101) (lf 1044912086343729164) (lf 15638012101) (lf 15638012101)) (lf 7449927759) (lf 981886982274367546))) (node (node (node (lf 1237127) (lf 112161729380396) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 126457662455886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 7231970434992514236436) (lf 5839151171) (lf 5839151171)) (lf 3514795)) (node (node (lf 1812127763) (lf 136351119769646) (lf 1812127763) (lf 1812127763)) (node (lf 66524279119897) (lf 9372063005305799114848) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057749) (lf 7969741125347505913888) (lf 68725987057749) (lf 68725987057749)) (lf 3490125)) (node (node (lf 6241624091) (lf 9150422830154240180278) (lf 6241624091) (lf 6241624091)) (node (lf 13356277955) (lf 6789095450437302304780) (lf 13356277955) (lf 13356277955)) (node (lf 15638257831) (lf 846773493277622320) (lf 15638257831) (lf 15638257831)) (lf 3473789)) (node (node (lf 100617059377319) (lf 138550948364346) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893198019) (lf 6493947546356924235790) (lf 13893198019) (lf 13893198019)) (lf 811059) (lf 13825531982))) (node (node (node (lf 1384601) (lf 9371909854331165917228) (lf 1384601) (lf 1384601)) (node (lf 1071953480082866318) (lf 1026943867054456916) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14564384967) (lf 8560181044298291658772) (lf 14564384967) (lf 14564384967)) (lf 3522845)) (node (node (lf 10256777027746147745798) (lf 8264979113515059462196) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665770) (lf 9372081032898448162936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034775) (lf 7674692299359418548256) (lf 53332690034775) (lf 53332690034775)) (lf 3178841)) (node (node (lf 10805797015) (lf 8043744286519220420662) (lf 10805797015) (lf 10805797015)) (node (lf 1026932878448541828) (lf 720652912501719052) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117020815994978472) (lf 891816085010497596) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 918828890909671468)) (node (node (lf 7046832169) (lf 1135019264605585484) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 792711606051405838) (lf 121510062301381) (lf 121510062301381)) (lf 2039991) (lf 1144034161180262490))) (node (node (node (lf 5167751181) (lf 9372080991117006307372) (lf 5167751181) (lf 5167751181)) (node (lf 3691405347) (lf 9371927891819419615318) (lf 3691405347) (lf 3691405347)) (node (lf 123709622509721) (lf 6936804516513626652694) (lf 123709622509721) (lf 123709622509721)) (lf 3211569)) (node (node (lf 10268893333) (lf 113261777895476) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 972891875365814352) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321753) (lf 990879885260718112) (lf 6510321753) (lf 6510321753)) (lf 3457381)) (node (node (lf 1843361) (lf 139650191573046) (lf 1843361) (lf 1843361)) (node (lf 1646665) (lf 828739301411323916) (lf 1646665) (lf 1646665)) (node (lf 130857723052202) (lf 118753564753982) (lf 130857723052202) (lf 130857723052202)) (lf 1035926879268028468)) (node (node (lf 3959808043) (lf 9150611993433217990732) (lf 3959808043) (lf 3959808043)) (node (lf 52232104501263) (lf 8117261028144852451348) (lf 52232104501263) (lf 52232104501263)) (lf 16711884985) (lf 17046683655))))) (node (node (node (node (node (lf 1204357) (lf 95669054717996) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 138552156323916) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967695) (lf 6936696429023057936404) (lf 131405666967695) (lf 131405666967695)) (lf 1007707)) (node (node (lf 918828891447050372) (lf 100067235512366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538661720085) (lf 126458199326806) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867454570648) (lf 891795195900248086) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3391797)) (node (node (lf 14563877013) (lf 12080283700) (lf 14563877013) (lf 14563877013)) (node (lf 8389107757) (lf 118755510960216) (lf 8389107757) (lf 8389107757)) (node (lf 6510223393) (lf 7231952429390097743908) (lf 6510223393) (lf 6510223393)) (lf 3457383)) (node (node (lf 3422904355) (lf 7896125300132025040954) (lf 3422904355) (lf 3422904355)) (node (lf 5436416069) (lf 7305757406889440149516) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 8560181070686570725444) (lf 8389501005) (lf 8389501005)) (lf 837769595174993974))) (node (node (node (lf 303109) (lf 7527109346167288709164) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 9371909873022863589454) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556881) (lf 6936768486617095995412) (lf 123709085556881) (lf 123709085556881)) (lf 8523849849)) (node (node (lf 5436219409) (lf 9371909855430677545006) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 136354072559706) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 792718200973688858) (lf 1810525) (lf 1810525)) (lf 3506491)) (node (node (lf 120409073868939) (lf 126455917625396) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685090977) (lf 6936642381429482881036) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280612) (lf 846767995719483430) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506547)) (node (node (lf 125905692598437) (lf 9371909862027747311674) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302231115) (lf 936825694615896076) (lf 5302231115) (lf 5302231115)) (lf 17114718439) (lf 12482723847))) (node (node (node (lf 1187975) (lf 7896134299634698403884) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 9372062995410194464846) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726248130400632852) (lf 846758100114833428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227913)) (node (node (lf 5704425491) (lf 9372080992216517935150) (lf 5704425491) (lf 5704425491)) (node (lf 16711622839) (lf 136354743648356) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 7674638256163890004000) (lf 6241820749) (lf 6241820749)) (lf 3342673)) (node (node (lf 6241394701) (lf 112162400469046) (lf 6241394701) (lf 6241394701)) (node (lf 46734412128323) (lf 8117261023746805940236) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500738633) (lf 846777889176649784) (lf 66527500738633) (lf 66527500738633)) (lf 3408255)) (node (node (lf 8486285992611741450374) (lf 7896134317226884448332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 7231844330904412749838) (lf 1679437) (lf 1679437)) (lf 8121131093) (lf 1089620))) (node (node (node (lf 9597722763) (lf 123156845821996) (lf 9597722763) (lf 9597722763)) (node (lf 1369121227842846736) (lf 1144039658134208596) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1777753) (lf 8560280123490093989908) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 14429642899) (lf 918833285667848244) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 846758100450377748) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701903) (lf 882793492458749984) (lf 69825498701903) (lf 69825498701903)) (lf 3473755)) (node (node (lf 87971266216078) (lf 9150566945342316298294) (lf 87971266216078) (lf 87971266216078)) (node (lf 98530627489893313900199942) (lf 738667311011233804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 936852082894962748) (lf 909355) (lf 909355)) (lf 11543814188)) (node (node (lf 15637749927) (lf 9150548943038434689100) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629901) (lf 7305793436785970806798) (lf 130306960629901) (lf 130306960629901)) (lf 1892535) (lf 15436128358)))) (node (node (node (node (lf 1204359) (lf 8043591158634331406380) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 963883575726997582) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416623758) (lf 720657310548230164) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 139104127525053)) (node (node (lf 13892722831) (lf 102266258800686) (lf 13892722831) (lf 13892722831)) (node (lf 93091568025198314593222676) (lf 139652339056726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232909905995) (lf 6789122479731647971354) (lf 52232909905995) (lf 52232909905995)) (lf 3522869)) (node (node (lf 7969822190145161576596) (lf 117659824472116) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139100906021045) (lf 6124958620587021942796) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622460577) (lf 846766896207855652) (lf 123709622460577) (lf 123709622460577)) (lf 3309929)) (node (node (lf 93469629776035) (lf 7896134307331279798330) (lf 93469629776035) (lf 93469629776035)) (node (lf 7047159881) (lf 846753702068322316) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 8560280149878373056580) (lf 15906676941) (lf 15906676941)) (lf 12214902838))) (node (node (node (lf 1351813) (lf 102266124582956) (lf 1351813) (lf 1351813)) (node (lf 130304812916909) (lf 9298140911126400680014) (lf 130304812916909) (lf 130304812916909)) (node (lf 1008921229322158224) (lf 8560081965106489327636) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 211114689232992)) (node (node (lf 10805715085) (lf 9371927869829187059758) (lf 10805715085) (lf 10805715085)) (node (lf 11437260579116744491030) (lf 9372063002007264231514) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 51133398294605) (lf 84668704079898) (lf 51133398294605) (lf 51133398294605)) (lf 3195205)) (node (node (lf 4093911067) (lf 138550545711156) (lf 4093911067) (lf 4093911067)) (node (lf 12617973936) (lf 666609716973174796) (lf 12617973936) (lf 12617973936)) (node (lf 1062977070777794724) (lf 891803991993270310) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3506553)) (node (node (lf 8412490009117514285188) (lf 123157785346106) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107553867) (lf 6124985643284297842702) (lf 6107553867) (lf 6107553867)) (lf 17114718383) (lf 112159112200268))) (node (node (node (lf 1187973) (lf 981879282807242796) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 1135024762163740756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775721031) (lf 972858889278570516) (lf 52232775721031) (lf 52232775721031)) (lf 3244301)) (node (node (lf 810731505810817156) (lf 8412535051706494795828) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614280873) (lf 136354877866086) (lf 136901614280873) (lf 136901614280873)) (node (lf 139103322218715) (lf 6936804522011184791584) (lf 139103322218715) (lf 139103322218715)) (lf 3473749)) (node (node (lf 6241624085) (lf 8043708257722201391158) (lf 6241624085) (lf 6241624085)) (node (lf 97926090784102505085681668) (lf 6493974566855176880140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608659657) (lf 972878680487870520) (lf 128108608659657) (lf 128108608659657)) (lf 3539327)) (node (node (lf 1384489) (lf 9371873843126332932172) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 6936714440123032567822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8389566517) (lf 14362386518))) (node (node (node (lf 10403045515) (lf 126455380754476) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 17046683732) (lf 11879686313) (lf 11879686313)) (node (lf 48934106603545) (lf 6936714444521079078934) (lf 48934106603545) (lf 48934106603545)) (lf 3309867)) (node (node (lf 3825410071) (lf 8412634130898297126964) (lf 3825410071) (lf 3825410071)) (node (lf 103366643761306) (lf 846764697520144416) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825364418639) (lf 87967238963232) (lf 69825364418639) (lf 69825364418639)) (lf 3244383)) (node (node (lf 10335993998) (lf 9298167919530025418806) (lf 10335993998) (lf 10335993998)) (node (lf 127007486173379) (lf 6936768482219049484300) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 990899676335603774) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 1135002772669693998)) (node (node (lf 12416589993) (lf 119860458373196) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132620) (lf 6936651393026784149524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121131113) (lf 16643981319)))) (node (node (node (node (lf 1335435) (lf 9371756731943835041836) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 1144027563506171982) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396644407632502259728) (lf 7231862348601457147924) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 139104060407996)) (node (node (lf 1140973581) (lf 8043708253324154880046) (lf 1140973581) (lf 1140973581)) (node (lf 103366442524836) (lf 123159932829786) (lf 103366442524836) (lf 103366442524836)) (node (lf 104576584816600607743361050) (lf 8117288053041151606810) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473719)) (node (node (lf 3959644171) (lf 119858847760436) (lf 3959644171) (lf 3959644171)) (node (lf 16980091053) (lf 7305550241306580729868) (lf 16980091053) (lf 16980091053)) (node (lf 123709555343520) (lf 1044925280483524644) (lf 123709555343520) (lf 123709555343520)) (lf 3506539)) (node (node (lf 55528894341157) (lf 1008908577555513402) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 972854491232059404) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 990910671586295896) (lf 15906480301) (lf 15906480301)) (lf 1135007170716205110))) (node (node (node (lf 319495) (lf 918828887621337132) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 9371954909019137376334) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933443) (lf 8117396136133673811988) (lf 5704933443) (lf 5704933443)) (lf 3293443)) (node (node (lf 14027071633) (lf 9371972905825460846638) (lf 14027071633) (lf 14027071633)) (node (lf 101167352037526) (lf 136354475212896) (lf 101167352037526) (lf 101167352037526)) (node (lf 6241869901) (lf 6494001599448057430048) (lf 6241869901) (lf 6241869901)) (lf 3375437)) (node (node (lf 6241345557) (lf 837769591886659638) (lf 6241345557) (lf 6241345557)) (node (lf 103366442483872) (lf 5903651734897633214476) (lf 103366442483872) (lf 103366442483872)) (node (lf 13208364209916567371846) (lf 7305757426680649449520) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3391869)) (node (node (lf 1368103) (lf 9371972912422530613306) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 7969660050658608447502) (lf 13758980291) (lf 13758980291)) (lf 958547) (lf 1117004866700378188))) (node (node (node (lf 1253521) (lf 117659287601196) (lf 1253521) (lf 1253521)) (node (lf 131403384938639) (lf 14630469716) (lf 131403384938639) (lf 131403384938639)) (node (lf 12617996333166656897046) (lf 7969876226739257507860) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3293463)) (node (node (lf 98966248267908) (lf 7527109350565335220276) (lf 98966248267908) (lf 98966248267908)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (node (lf 138553499295962) (lf 828750298675085344) (lf 138553499295962) (lf 138553499295962)) (lf 3424599)) (node (node (lf 10478164998020239933452) (lf 1026920777310175286) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 918844288368394372) (lf 7674566187574735667212) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117020816129425576) (lf 990893079400251448) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 810742499852582956)) (node (node (lf 3288670245) (lf 1026932871938080844) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301387) (lf 747675609777618958) (lf 121510062301387) (lf 121510062301387)) (lf 2089209) (lf 14630821978))) (node (node (node (lf 1155085) (lf 139649520484396) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 8265123247394833252438) (lf 3959857203) (lf 3959857203)) (node (lf 103972048137830297584074776) (lf 8117315072439892623382) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3457327)) (node (node (lf 5972893717) (lf 927840484922605620) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 972880880249536572) (lf 4094124085) (lf 4094124085)) (node (lf 6510338137) (lf 936836689732173856) (lf 6510338137) (lf 6510338137)) (lf 3375461)) (node (node (lf 15100813465) (lf 9298194941127789690934) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 792710506539778060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 990906273405468734) (lf 1958091) (lf 1958091)) (lf 98964972666932)) (node (node (lf 1400875) (lf 9298167931624653324364) (lf 1400875) (lf 1400875)) (node (lf 52232238784583) (lf 6936669407425293664276) (lf 52232238784583) (lf 52232238784583)) (lf 13872496542763149099064) (lf 16912539772)))) (node (node (node (node (lf 1597603) (lf 8043600165833586163756) (lf 1597603) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 8486466157483194499150) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858316945) (lf 6789149498030877360148) (lf 114912858316945) (lf 114912858316945)) (lf 8523735103)) (node (node (lf 3288473613) (lf 1135002771931168814) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 9150612001129799385178) (lf 1499191) (lf 1499191)) (node (lf 14765744282) (lf 8117306067439661121562) (lf 14765744282) (lf 14765744282)) (lf 3359035)) (node (node (lf 14698111123) (lf 9298167918430513791028) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705591) (lf 5903624713299868942348) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 8560081975002093977638) (lf 811043) (lf 811043)) (lf 3359091)) (node (node (lf 125905424130211) (lf 8043744288718243676218) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564335817) (lf 8117450174931155845132) (lf 14564335817) (lf 14564335817)) (lf 7449927727) (lf 1008908580038639674))) (node (node (node (lf 1368199) (lf 9150503889449974857772) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 9371981930616901648462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734814781461) (lf 7305757411287486660628) (lf 46734814781461) (lf 46734814781461)) (lf 3547567)) (node (node (lf 10134659219) (lf 138550143057966) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 9372081019704308629600) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321749) (lf 8117315077937450762272) (lf 6510321749) (lf 6510321749)) (lf 3457359)) (node (node (lf 2214764557) (lf 9371783759039157452854) (lf 2214764557) (lf 2214764557)) (node (lf 13624713411) (lf 6936669403027247153164) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 8560136023695180660784) (lf 128108608413863) (lf 128108608413863)) (lf 3506557)) (node (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698537163) (lf 693632412101591054) (lf 14698537163) (lf 14698537163)) (lf 679987) (lf 119855693643860))) (node (node (node (lf 1646745) (lf 119858310889516) (lf 1646745) (lf 1646745)) (node (lf 1071953480082833550) (lf 15033172052) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311441649815) (lf 936830092662407188) (lf 119311441649815) (lf 119311441649815)) (lf 3178785)) (node (node (lf 84023517546404981246148614) (lf 8412553066105004310580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665754) (lf 720652912837263372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034767) (lf 7969840204539308245024) (lf 53332690034767) (lf 53332690034767)) (lf 3277145)) (node (node (lf 10805797007) (lf 117659958689846) (lf 10805797007) (lf 10805797007)) (node (lf 1026932878649892996) (lf 8560009903114404757516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893027) (lf 972880879511126076) (lf 893027) (lf 893027)) (lf 94566926155820)) (node (node (lf 7046897705) (lf 1144026463994544204) (lf 7046897705) (lf 7046897705)) (node (lf 130306960662733) (lf 8560081961807954444302) (lf 130306960662733) (lf 130306960662733)) (lf 2089191) (lf 15033491552))) (node (node (node (lf 81000834017446539126980612) (lf 7527082325669036064814) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691405331) (lf 123159664394326) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930377) (lf 8117396137233185439766) (lf 136904298930377) (lf 136904298930377)) (lf 3260721)) (node (node (lf 12416393367) (lf 9371873829932193398836) (lf 12416393367) (lf 12416393367)) (node (lf 8389107771) (lf 990906273875329104) (lf 8389107771) (lf 8389107771)) (node (lf 6510321697) (lf 8560280130087163756576) (lf 6510321697) (lf 6510321697)) (lf 3506533)) (node (node (lf 15100813465) (lf 9298276005921082507318) (lf 15100813465) (lf 15100813465)) (node (lf 4899528773) (lf 8117396131735627300876) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 1044953867785797694) (lf 1941613) (lf 1941613)) (lf 12080685108)) (node (node (lf 90067113590792198824411146) (lf 9371972922318135263308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644900102929465414) (lf 693635712783958036) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136904835801273) (lf 17046757502))))))
set_option maxRecDepth 524288 in
private def p23444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191c02246c5882e1b140224e558cc605ca729c6fb0e5a1cea728c0ff00c5393e22f816c8dbb1b74329c7310ca52a0e240806294ef1c1c37347218e721c842e046618cc205ca51bc81705f220d250dca1b09ba137c2708a269437286c51b84e91505286e27584ed143528a651484ef14ed393653e84e31461392e27284e71431392639686949c8f174c391c72d0e461702343c7390d0d194639886509c67391c7198a7a9c8f13ac2778a2e9c8b1c1c3524e43863a260a36cc4550db214da326c7330c99390618f8321111538fe17e82f90ead38f60b88336943b13ac2768a1c9c771b242234e399b621a4a362c6470e561b12334c72b0cd138de05680629c6b043403146e989d610ec24986e90dea1a9c3a682e10ace188a719c4ed144938c635486ad0dd51b5e39686d68d831bd43604dc98c12046c25b8dc89c5f1ab435447078e3a1c1a703c609063e381a716cddd0e6938ae21d84dd0921383628d8e0c9c530d9429b4da98982162c03e8da89c4f0e7403146498c92011234ec6f30d3919c621d84568c83190433847158e2a15ba39bc4cf0c2918e631c87369c4b082c1784e2381261032370c7450dc1049e107812705dd388619181bb1a55121e23484568907120c02f84869c3f04942524e1d87820ef4010453b8a3614ea70dcb9b0296358270cc1e703c214b2388c6410e2215ba70bc60d0ade1cd43a287108c7b18f437446e38e721b8a1ddc3bb076e00826cacd950dc51c1638287488d771c7435d4e1589a6371a6fbc5971bed384e21a84af092138462c6852c8cf3024c105825c8c7f18fc33c47058e5a1c12707c1fd049538361b2853a8db31c1c38e86d89c1715bc373871d0e2938262bc82e89b97372c3114e0784f60b72702c1fd04f60b92701c43308a9380624883d10dc21d1435b4dff8dc21d1439a46778e3a19da6fec03f038a16ac6f3469b857e011434d86498e3619226fdc33d06e9020e015822d010537be1c98403085514fe29f83971bdd37e60c481ae9bef08142be4def807e37ba6fac03f03ca018a067c0c1019d37ce0608105019d37c61008597077215f26f7c1c9003e0dda6f6c2311bd137ae6f480850b2e08da6f4c02b0105199e39986669bcb00fc6f24de783c200fc0c481c89bcb072400480629bb700fc0f181ca9baf10940314dd18c06373424a82df0dc216e432087350c193736301869f0d4e190431e87350dd2124c24a85b70ac2183232cc6090756046c32c86410d3e1b846e4c2e30b7e125a32cc6590d6e37440ab4dbf832e0c0415a4da78b1a184a51ec2d105a6018a500c3a100c51af62e6860508661a86350860d0e6a190434f871f05ba15ac2e046a18abe158c2e082dd0ce71c8c39686a28c7704946ea442d817e035215ac4c7069a174403e85190a521bec31d86730d7236bc2b683d282a72b4c2798153154218a456882b5085a134450086a11b4228f421484e7082a35e2350c2b51b42187c3148ad10c562b3c15a842d09a228046eb8605147a1a846e489b9063e369a350c3a70aea15fc2ca858d0c1e21bc56082ed00fa14644dc8da903f61af42b7863d0e2d10b6308857309410ad63148ad1024a10b44dc8dbf0d421884190831f117225d424e812309e61fa43f384d1056a28042148a3d082a359c18b886f010e01f45d346a18c562b3c3508da78bba25d2350c62915a218ac5678125137236fc2168123023e044427986050fd21f9c13d8dcd0d3e1a8432086390cb21b543a38da70c4616642d085a3147a22e424e80931bb610445348a8706c236f6219846908a9369e3148ad11b7e181427d84f5093a055c2688a69140201f46d38dbc9bc716c42084de1823e048c0104ddf9b4212941e183749bbb1d1434f4ddb812616c4206841107260db401082090afa09741ef826d08610ad604985b1081a10441c98dd91bb6018c0bc826d02da0ad412f4ddb837a09ac12f4dd982ea03840b64d958c721d1a216c4f307720efc24d8a01147a130427384151b2a10a6214805b085936a620a83a707a1369e6d4869f0c8219640aa8157019a01f46d34dd7897e29a20a9c15315a53756102830b05d936be2c58dae9ba7165418b823a9b9736cc1704dab8a32174c2c28daa9b6b0c346d1c6130aea0ba20a9cda30c821adc32c84ad09c213cc314862b15a22b3c6e589b91b6a37242ba857f0b2616541768a0110de04441d5807d02a6374628383d09b971234302811b1b961ba431e86a71b7e373413b8927062a373e30986150b2613526dfc2f31b7d373630282df05c60c8418f81fb117225d44378269058e0c5c1974dcb892610d45344da3895a1384302869f0dc2372c4378da313720bec08d81fb05c616fc2494da38c522b4427086051b6a37242ba859305da28040888da29b971b8425684e10c0a29a421a849109260eac08d8a011372165c6e4c6291b6a184c56844a38772128a6e3c5930c2d371618081971b870334609415382ae054c18080c5124e370616682989b7f0bec6dec86f1b7716543094db986a600826dbc3bf093936d6314830d15a136ce3a38db18e721a826d7c07d043d36b613b82dc9b57065c2944da985e60b8416f81fb04ee369e4378319124d36961ce855a9b470eac24a4da1877e12926cfc27b05c536763038435096212423a1c7450e850d061a0837a8aaf138c1d3836507fd15562aa80610aad) (q (ReplayFast.packedGroup 6 0x3b4613d8ed09ddb161c3294eeb8c562b5a774c1ab0a593b9e2c4883c9dcb0c0c3064ee38a361c8a770c6290c5a2b6276ecedd1dbf18b43138aba9dbb2b643148ab68e8b16943a24edb841e0bb276cc20b1d493b5e2e185cd14d53b5633787349da7018402e848a9d23146c7484e3d84c60ae471e44878866121a768c27511c13b3e2b58e909d9b10ec21a8a4c9d9709ec16f4ec99b9a0b7a763cec7125e0bdc4de4ec7860a0bfc4704ec58d1e1702761c1e503953b0645888bd0c5a22fa75fcebf060a0c0443a4ebf925e0c1c4094ebd80ae10c2119c2330af93a662198e989d7706ac75cc5910a653ade0fd827705c53ad60fd82e09d6716c42be4eb18866110a757c20505d13ab61028ea49d5701ac6f44e178772385a754c41d1d4f133428a41578cb6055a1b9c37308113a9618482e89d47175439145259cb61492750c63d09253a7e066830508921834368873e8977160c23485d1086612ec1a68443079a1aec3674e9d8b8a10ec2368dde9d03134c7404e9b860a183274cc46d08a93a5e2c6861086ab163c1aa852a9d2b1c843a34e9384160982748c63d0e2d377e1a68dde9c270e9c7094e8f8846145a104c94712e6208c6df89588393097412f820903913a3622a86d70dc93a2e10582e89d13194c24a4e87808a1a041334d998a8a35962c18d649ab317d42f88d589aab36646aa4ddf895e377c3804e85883a134c28a4e838e8e1b8c38046539bfe183231ac5890c19037e06f86530c693a062c986109cff15cc3084715883a0ed4204426d84da09ac03144ab89560eac38a4e7d8b5e189237fc6d10dfd39ee2c984d10c21155e20a85569ceb07f473a4e79861a369a73bc3bf099e127273ac2ff0c1a38b41704e6d8d7e1b9a733c5930c2536662f98d989caf11cc0668197183138ae21d84b50756124270bc4cd0939384e30181fd05fe385a702c1f10ab1380621a8deb875e1242137c27104de018a6efc4431b931b343724d9f875612526b2c34d0a49300e2c0860c968f07f41724b3f83e2156a3a2c1f90de5102e2bb840a8e730cf41bb47338c6218d2380c3ab0e01196625b86588e6300e46b2472d8c0e3802350c6030d411b6628d86d88e570eac6e446e98c121ba2394c02b1bd51c9e0208dde856b162c15a45578b3a155a29cc51b0a711c960a18b468e3f050459f471d8c12300a38dc51b1cad1c663028e668e2b181c715470d863a3812380c6071c250b8630482e08a4b146429245378a3614da0ccc0270331066e013819a86a300a41a8434f80520d3a03fc02300fd037e01a80de81bb00d406e40db806a036a046c03301191bee3048d9e86d300e41b4436780720d9a365c7390d951be639c86f88cdf1d1433746f58e8a1c02348c7450d21000e38d80028cff1c6c33f46b58e361ad2356c72b0e191a6635686988d1f1ab4347465d8d5a197236dc6f50db51b4637a86d08cb71bd432d46f38e3a1c52344c72d0d111b3639686cc8d631cb437d46ab8d561ac2363c6ab0d8d07fe37981fe8e1f1bcc38746818de61a02335c6f30cd518ce39986328d5f1ccc35746318e6218c2376c7310dd9170639485c08e2f1c9c2e047138e4a1702337c71f0b8115be38c856e8c971c5c2b746458e2615ba0ffc66f03fd011632580448c87191402246358c860112001c635000518de31b80028c6718cc0014dfd869a160c2e883d300ee08f40c885289b970c842d18605023607f46e546a98d521ab43a7862285bb182416e42e58c120b9216fc60905bd0b8e30482e28c1b180c30646238c0a188a24ac6070929126630384988923181c24844938c0e124a24bc607092d149e28c85268a5314642944dbf8b1636fa6fdc1e11bf9020e05880829bf301046fd46798b6219e26f9c1e11bf114fe0168df283cf079c29f40cf805a033a0e2c03f0389071e01f81c6839300fc0e441cd807e07321bbc04106ed0dee020837a86eb01041ba437980820de21a0c0410681072e01f81ca835f00bc0d740878056021a042c02b0109035601680d481a300b4068409580760252216c02d085903ae01e80ea811300ac04440d3805a034a06bc02d01ad06b601781ac836b00bc0da41b1805e06c20d9c02f03650d66018835886af00c41ab435d80620d721adc03106b50d7e018835e9503180c5404d8d8912145a318c6310005359605383810d89337e6b28cdd0a02337a6b2c5070a0a359229cc59b0a71086e2c2819704352a063038605156128d60208464944b28d427384e5144928d651a84ef150134566cd8d150a463632541cb9918a204fc67649f188fe2a0a4eece6d13ba12cc4f84b47825604fc5a34e738902145a738ce710286051c5974e7198ca04fc5d54e6f96aa30240a68cec9af32f946bc83f91ae539b626384b714b139ae16682948d37146c2cf869a8d3f05f419a469b837614e207ac0f50d351906320869e8d2b1a8c3968695055936b634586758e3a19d2646c3af1b39300e0fe8dac969b32345a68133180539a6111857c9ccf10ec275849299cf339c6b146bf8e3a1afa673c5231ab52e7662a8b9d027e33c25c9cc4b19ce04fc5c94e65967e2d4c0998c90967f04ac09f8b3e9cc700b40178e5c9cc318240fe831d05b91bf637e871d0d15397e33b86a48ce719cc2e04e59805a00bc72c4e5d859a0a6a72dc71d0df93966163829a9caf166c29b46478e56) (ReplayFast.packedGroup 6 0x7f419086f30d4a1b9c17285bf092d3fe603e830116c13fce0be83329ee309dc17a8f709d9309a444e4eb18ba61a943518e5b0d12149c2f982889bbf0ae419746af8a361aba396c58f1d91121e25f84868d6b0eac39644758b9a3ac21b4c6b508e903de07b83688b5312e42d44d598ba2377a6aacd591aa93f8e13d8ff2856703fc1594f8385823e0a12fc1ef04bd3ede04f8fb69de30c2c7784fc187361222796c1011fc538a60f98fc08e1b1674714467b89923cb21a7c6090e19023604d8267011a19ea033c067069d3db60f08f6c9fef040c7aa4071815601c21adc39106b537ee0c48dfa9bf30e446fc4df3805e37ca7fac5b1012609827f9c1fb063e0b727f8c13f18610c6618c86129fdf13b424a4fed9c620b8a7f5cd950c453e161608f849fd325ec4de831d117d38d60f78e349fcf0e847f2c1f10ab93f8e23080ea9fc302cc0444fdf873e1222159c2b305aa176c07541d580c2017c0e2801b01d5060e0ea8523030606627eec0b11f913f6e2bc857b08213f6605983e11ea519fe2b88579046d198e33f8662940302b404a407583e22802039c07500e615f27ebc0b903e209ca7eac0b708613f4e7d2828a9c7309ec1578e3905b93ac62628eb09dab3a6c13a8ed484bf07ac193823484b3097c2bc82589fa30804134844104753f3e0d1818e9f9b0bdc16f4fc980d237a27e2c4ad1f893f1e7e38fc894a7294c7e5c4c915313f267e484c902fa297a4eac4cb09922752512ca25157d3f260be8ab89f8f12fc2618a6c9f8b12e42598a609f87018402e84849f5b163c2964f4d872a018a394c0b31f5908fe05983e11e9a1ca211ac2350aea08fa7e0c10d0bfe0b520d8c1ad1f4206c27dfc10d0bfe0e8c244469d815e37a232bc39b09090afe0f9806283bf03bc0ef80db057e1a7432b4fbd80ce02a40424fbb8b5a18927dcc0c11f613e66003800f00c52776002800d00c51abe39087030a7501ae035806d0af90dfe0f08f98869f02a46f4433b86fe0cec1b3834f0d5e1aca4e9c31907c509564ee84c90972132c4e9425184a209542be4fb7842a01fa7dac01f06de071a7d9c02701e200d41c786489f63041c06846478146191a038c07104a20252500c0b914011c7e38f8b1d025e2c9a37cc6f90e0508f6017802b04793ebe07e80bf01a13eb61f080849f57003402380849f53040c06b465181820352046c65101193e9e2a28ab29f4b37743424fa3811e1032514c56d092d26a66e4844693431374330c43b0925041608280d68c8f191c33043a98c36286c51443498b060d241d483d2933f1bac71782de8dbf02e421746b589d613844d04475933e13944d444418ae215d412e436987060cec220836908ea1ad436f4fa18b2214aa7cfc10108be03aa7cec39509110d6e19e835a9f370efc2064f99831206b27cbc0b11bd13d1e1248d1896d310ec7a34b3396d20aa45994f95841a0ba27c9c53303da14aa7c8cc9d16c204cc6094d018b1e0d4c2994c6f9a1234041548c6e819f041c0674d3d816e02e41994d0f971e343c10a8d3c9f1f00f401d816e9f1b0ee426684a09ddb07ac0da4e2b9c5612d47764e298a3638a237ac6f50e69387e70f81250af60bc27c5c12505d53e2618682e89f0f0ee42524f8583563e0e18982969f0305dc23e85169eff17c42214e8f8de61c4a0bdc17b1d1d3df60be85169ef707b40da4f79873a0d7a7bbc2750cdd3dd618a86149ee703641564f7183f60b727b7c5931e093db60c481c49ed70a7414b810501a13da60d58591046d3ba62c88ee882a7054c55a4f678b56096a1f9c5710aee0fb21f5c5590bb215721f3c3f30ae60faa1edc3e707b615f27b2c10301a1103e07f81e505620b521f7c5750af60fba205c40b081d3d8e05c84309ec307c4300485990b211cc238884c90b3214c23488589ebf0b2419643e38b2a18621ecc3d907c615f27aec03b007a05b27adc40501293d6638387129eaf098c19a4f55818203427a9c06901093d4602b842a9e9f04440b44f4d80d602cc0424f4b83d606ba713c0311c4d228627088a0921317442e985c512113d2621d843314b13d1e23884dd08a91c3e13d86a0808b0114387854a92673d1c49985d514e53d1e2e385c912153a7e2e78e9e849b07f4126473987221ce27a2c5430c013d0e1b0845a9e83041c06b4f3f950a36fc42b4f3d94de28244988acb1b7e21da79dc469019a3ce621984469e6f02bc04441ff83fe18da79ac5a30c453cce344828a9e6303341454ef7882a2792243c4690866121c2ea80cd1ded19260ec86489e5f0c341754f2d860e18d62e686348a53160c2944f2b87560f4a794c0cd08913c9e7928a4d08e62a2a792c47108d229aa791c5950622184a790c993082a262278fc57905e13c760c883450a653c6e17b89069e33015c0684f178b2a0c5c3094f1580fa0f4a789c1970ba6149a788c56d05c93c3e3148a5e9dd73b7456d8eeb15713c3631489ae9e170be438e4f0985823c1e18483309d5f0c2c7574f05862a184a781c56305c53c062b1860c9dff080412e4ee78b0e3b9a77ec5810b1221b277dc435092514a61a685289d9308f41f285328b530bfc08d8ec886e710741da85a906e53be62b484909dcb173c2c48ee49def111c365c6cb0da93bd61848e099c121892779c11b0dd13bc613483329d37173c74d4eef8866295a22bc46d08ad))) (q (ReplayFast.packedGroup 6 0x3b744b789ae9df31cec39a87230dc23be24b7c96f11630c7473e88b0a01b419437d4edf8b3a40324b7c18912de0c7c76f8abea177103c12d508d894a423424f4edd831226bc85c896d1572178426482ff0a4629fa4b7cedd12dd42e676f8ab8a16b06ec34d85f305553c066d886391e020b72846c3b909b540be26482ff0a453e9607f80ea9ee707f48544f1384023da276ec62712e11c3e17f870e9ba70ae47b94a29823628a41724dc78d0a0a2a6ccc60903f60e9c81749d38b8e36620c4cedd1b6a06244d7472f88ce1286368844683130624250860707b712cc84e891c84af1c8c31e8569092d01ce039812883133b7418a82c105323ebc14b84a1091a0adc2f381e10312071c39785211be6274c100826909aa374c19683db1fee095c0b7472f9dba0c5485a46ff872610c237ec3151b4d18660828fa9066115260cb8f130dfa0a32250c54921762a5c25086191d5e26ba30cc4a10c3226bc43389f51c3236fc48e461989423b7484689ae8943181476e85c70942165418b86ff123a033417b82770c3227d426385e921711bfe18b82c113a63e0c2f48299094e13440c88a7f018a27d42948433069a1bfa250cedd0b8e219c17d872f123a03346df865d13ea04441dc84a08e5f0b0418a829703220ad46e389f48cbb09dc0fd819705c63e9414645f7832e0c0460945499dba1524179830d062e0c5454b89af1566219c48e858d03f6033473d89f5098e17a453f843308da01f42e384470d9e1b4c36886750cba1cbc6d7903302b6064413181710a5a0cd42a182b90bed42ee2f18aba8a93152455950b98bda29fc241846d15ee42de2e3843308da38ee3378e3aa16b369c55950b18b0a42c2859c6e5092142c613b82f51ee2065c7584f7f869a3dfc6b245499b4e3b7215ec27703f6181428c8585032e1c4c2e08e5b0cea1a3c7178f130436087c14482dd0a92151c04f82bd06423a1a857cdf3056d1bde6ee86f6a15b1b348324edd9dba2ae2855ce0b207542a62d283a70e2141a61d790689dbb17b42f18edca0eb12c421a860320e63734372907505c5429e30685612029427621a85c704ee046c17b909d092e15b42b4867305c54296049816ca1471cec36684469c333ab418482c11db23a942f38f9505d63d2c2ba82991c323ebc15b50a186a60d0a359c59b0a7518ce160833086cf18cc3598366a13f37fc772509d84ee171c84dc6eb0c7a38bc171856b0e2d42660f18272a12f021411a43198b2a0c6284ac125093d424e017802d053942461b084109d3b13ac74e4dc789a2371a847c1bb0a7538062768e008c33134430c508d87720494250c4d1094141de3048db120ed419609890648dd3046c25986e89b2b36546f5508b82da05a403780949f973f147e55077a0ee1c82844c11120e5421e1da83eca10b052c59b50838dca3bea840c86d0a8a21ba83dc4a920f5357e6ad8d5f20ff0e6c1af423b886a08ea83ec031005e14ca83dc4df1c01356621a8d58a07f10cc81f44578866115a627cb9719d604fc627452384f6173429150798b9a180c2198ee2a0ef15ac2de82dca0eb15ac391452388661a821a8c52306a141ce2588efaa02b12c480a507182662d6a837c12505d941b62d8840ca037107480d506b874e1bca709c5870b4a384a834c5a50de5419e08d903aa0cb04ac223503b886a40ea297c5910a5d418e2c7852aa0c300940148448a0bf0efc250505d8da21a3232ac3bf15c1000e0018654a0b7110c82cc6d10e2d415e28d859d0de5415608d8cdb20a738c41704f2b895e3caa828c0e902d1413e00f835315d941362d883bf0af901a60348128a09737743644cdb8236409261eccdb027e30f2824cc2720322c9a37fc6ff08913fb67f69024a08f0d1422450458dc2125a821d03d20831a8c809c4970ad21c8a358c435023608ee81e9024846f080411d90131bf608da335c4331519191635886448c6f19ac31b503f88da111a81ec6090dca1bac3918e2f0ad60b92812c4af204940ee1d78496a06312bc1d590308343080c0d05039805e00ac11a43578a660d5c296439d9d763ba41abc39d06ad40de346865b02b140d6033816aa06701f42c5821ca063382c8124ca79852329c0998b70971b31145c6813f19c140be2c586f2a05b167c56a502b829605346705029875e1262813cad7159215145685025886a4082811c141028a2cc2810c3ab092d407e0358084a03b05040a28b24a0370ed4570501981620222737c5710aee0fa219fc33f06b936e60668c3a95eb163c2958db90a5906b657681ad06ad2a0e5418e6f0286051c594437180820dc40104af395ea2bcc3375017898e12cc4f9423b84763ef412c5015886a125a809c23b1f7a3bfa808c0cd12613e4e7c9855b0a55403e2448101021a0ada0d6caed00c20e740d64e199c32071a0d6c1ad0a59403628d83650d5e1c5c15486db08b5402e0c885309c47024c0b54db9834a36e2576c5331f2606b2570c5b11c451cae5708f6b15d915be1d5856f0de638bc373872aa01318f424a4f6b80d2021a7a5cf6b01820a747a582989ed73dac0d7805d03d6034414c469783fa09ec0dd82ab049619dc34b5007811e102a802c0d902cd07060e0818ea0070f0c24e41a18342063a6ebc4271bad40064cc811b14ad3ffe2ca88509d13151434d44b5875612d47444ffd8b0627627fdc6050b46) (q (ReplayFast.packedGroup 6 0x188c2b28498846b0af411a862714d91f2625b811b07561f242dd8496857b08d418a82bd0b92241a610ce9712450af618b862b046a0af46108a5e986312dc3e4c11b03f618241d5858b0f91308618a82351842241a3e4c7c90add308615d823505e609ec4288a571fc61a9435188630d761a2453282890b1a3a5c0c88e81094e14cc4ec83450756162c78a47c98c3a12523e2c4b720410af618b862b046a0c5415e85bb14be08d417984cf1cee3a5c4838c2110a2133c74b85a1046a0bcc13d8fe310c61a946cc8e1713ad0af6315823514be0bcc18a8235099e3a5c53287c90f8a214415e8906984309ec4248a3910c63f8a292c7130be21492577c4350236404a431c1970b0a3ac211ac2350c56062211ac2f30b8e189c18f827b0c1208d45778c2106262aa421a8863023612cc8214c2195de08d4313860920b641944974863863e3b2c7f1811b10c52bc6259906695df08d41798317062a216a48ac5a109da188a42dc5c704f6182442d86a30d4e1a2431e8691122e10d408d84b32025216e18f8ecb1fc61fd608d885e8fe342ec0b447278a3215ac48a905511dd08d631382350ccf133c321ce7f093908fe28985151bde0e7c02b8e7b085508d62e382f3063e09ec11a823f0c861d243a3868920ee1c9c219831310b5190e5468a430a3f16842778622847f0bcc18f817d1d52147c189823e8a3f08d42e382f304f6182416b831b05061fc43fa8a8d140e21d4219846d098e40f40fd90c51fc601f42c586a50d461aec33a86cd0e4636bc54c84430ad2147c0eb819b01960d2c1e88667014e190a42dc69112211c9e18f827b1b6241dc7f1843310b51a462e3827b1f950ab60fd8f69217908d60be82f3063e08d411fc5c704f624bc15d8f7f0d0a1a446ee82ad1d9603647a742359c2e0c4c43a90c51c2e281c1898875217a1a943518e4904c60c4c43a831f04f60cd415c82ad0556179406c8ad102da146c2cd81bb1b3222fc0498a4282ff189c11f817f063e08d4082892f0cd70bdc6dc423584f618142e3892f05760bdc7bf8af10d1e19ac2e0417f847e416c0c4817f046a3ea41958c30846b385c14f85ed0662041415c81ef0d2e2bbc16a805f08fa03fc28b84650856179439384051ea630847e8887482ff08fc82d818902fe0cca0abc1570d4d05fe7d4817f1c2e0a7c2f68c3105720b5457781eb03ca08d42f28c20846b09647de823510e930c6618892e98430a7c7618ad1125e22fc76380cd03763082577c27b0b8e42f43518689125e0bd4798469780b2015c16a423fa0b6062434b8fdf047e385c577831f04f618142e38a8d086611b445f8a071eee131c81e851b15922b447df87f70fe621d4774854f04dd3efe02e8057059609cc0d5829695df05f470b8fdf15dd3da63209032847f06247ef827b0c0a17b485f82cb02fa37bc26690ad094e171c5468875140e10cc236903d15923ba47b481ab1f7e081c11a823f0a2d42b60c485ed1bde1334577c211063e18142e38a8d117e281c219846d217a0bec7bb807d0d462bbc856872a9fbf17b47f9826304d205f419882cb1bde133486288749bdf144c7ef85148d2f416c0c490c12186431c131831f0fee1fcc45f88750b4637bc15c86970bca2b426f7c27102fa37bc13784790a2e0e4c2328faf053137be70b805f08fa038c7c084651bde10ac14b83bf04570884115857ca18f098c70b90c583f6281c2c5807d217a0bec320821ca1873fcc0c450c19c2e0c7c7f98269140e21d480c82fb00fa2e0a85fc17d066d425e1348ff2a0b7189c5544f598a363d6434d504189b2144a81fc4670a2d40f628c834d20b540c628f827d0cdd08de2c8823681fb03f40754c318576033417b8c30945312cc81e904114513cce2e38f328d8707f455a44178872029c1d383ad0c621b0c20b4fcb85763dfe06682f705153dde0fe827b0b8e10cc39186a3069e0b7409e8135216d1be674486f913a538b62e38f7e95e7038c16a4ab585ba0f6e716860c83130f6c0c44a998b8e40fa1edc3db0b8e36d481882f306122ad448f82bb04ea033414586851eee135c7e58a990c0e10d45794f779c3e0f6a55acf770bbe0f6c30190310612178448e827509922ad2818c3db1c123dda7e9c05704e53dde1ed8db521712bce7bb8af3020a2baa7d3c58b20613cce15d8275060a3cc2789c36d06853696018802b07e125be799873a87b70f6c0c4c18912d922c61348f1287b725bc4d788b107b6163478285e11d2e129c2ef827b0c122ad655a8a7f1b4a24721edc3db15753696066851b216d35fe2ca823691630f6c4d785ed1576177c2f08555156a120c53f8fa708da22c46bf43db83120f6c4b64d5f82da06dc06c82ae87b7357c4d7860912de2a5c6d2831507b536964b78da7135e357c54b860912de2acc6d2886706320f6a6d2c43504f6171c30485190e461a8c85e4d5f831225b44d7896f0b8e09ec6af858d1b4e3c5c78282f310ce247485e82bb019a3f4a6afc9af063e25bc5598d5f062e0c5443390b11239357e4b78d5f1e2e219a6afc9af063e2acc4b785c7217a0bec3528e7b1cb627d46b2834d0be2357a1cecebb073a3ba40d58da5003201640f89096a17b0bec7f1423784d208da2a4c5450b0a152284ec1bb0d46392415550658966427276ec7490c45371e066866f1b8d02de02b80b705aa0cd24b7c18912da) (ReplayFast.packedGroup 6 0x189418a8577094a044437d86a50d461c1c34486911d11149602c84a91cfa240c2ef831710de20f443686f9100d01660bf80590a4a2b6a345c2f705f6205a292c189046e12a40bf827b0c1212fc504887f1e2e21dc0fd852512621a4434586850d7637746d4890505c51496504887700fa0c547828da70ae62b2c29288b708662a3a45bc5ed0bca12940a985551ed615145c8487f85ee0bec498831910ed216e066869120ba2a6202cc05902fe2b6a05bce7119fa303c0a68b5c80b308dc267817d0a2614541cf8f75095217b414f8db70856016405c80b6908309ec84e87d48693400c24f8357034a378211bc4a90b8e08dc3058255069221044f782ff0b0e183439a8ddd0faa39f44544841869205fc5554349846e3c5413d817f0b8e12a411b8a0905fe22da11bc34915520d2411b88410866178453c4841869208dc254827b0c1227bc2638525153a369c18a8917019a1a4434686d10bc22a6453c47c990760c64475434984f6171c3e488b7046e12a450384a904f60d2418e860920ca18942b885af1e0a21fa3e4c2f3086a08dc2e3827b0c121f24257852520ca336c17d86e50bbe3b8c481887112522b0c458885a8f930bcc11b84a90c12419417d87c9120621023e4c5df086a12a450384a90b8e0a7c6d383191afe23c212bcf050ae2189211bc17f155608dc3e485c704f6095c45bc4350c12046c66d8ecf1fd9095e21a84a90b8e05fc13d8609108607ec80b811b04ad08de0bf8aab095205fc30488b7046e0c4c18b9065126922de3048a0d0632419447a47c982fe1f2417d88768f930bcc254817f04223a4411b8ab105ee1f2211bc4a902fe09ec304829f086a12bc2928349063a22dc11b8d7f159922de4638da7116d3a46506831905ee23d2730c0eb002a02526f8c09502d514962e38519207a0d342c18524920718942b886128b8310d42588ef90c1a157c2b087230dca3672254c903095218b478a81890bbe39f42f08e171be112a625489030bbe17842e08e7d1cf637c63048aa11152398453c4903920605fc2548adb02fe39ec55544a989521c3e304906489533b24254862d03121c3c78a8e17122d12a638784a9122e39ec49744a98e1e171c7648f1b0312177c2f084a9086a09ec304890f124e3a446f84f1b9d921c3c13d8e7d06920c7474088829d931c3c0bf89308e1f171c764862d0312240c73e8f150bc2385c2648a79115210cc3874f159cfa171c13d85e10c4a16b417f834902360c7483a88a309d22262788c31d0a45240e481862d031205fc70b8aaa920712c421a862d0312171c0bf827b0c12240c80d82ff0236291484d90669d933b242f08f6f0e27177c2e0c5c704f6182416b829f15a22a3428d84330b821c4c73e86990e0e3fa485a88be9d9305fc7b78ada84af1bec35182570d4d216e13d885b11753a2649188811d12249a478c27b0c1223bc4788ec910fd3bfe26384b311d5398628d8e609d9315147ac4ec391463ac617f87d49d07017c7a84e61863a3dda722c1e9066d38b6348890e9bfb098c8194df189ba046c77d470f863a1c3a6f1c2ff2019365601c803508b10e76189839c986339141a74aef8b1a41f252ec6411b5d29564e985e515a50e762f2839c9453024c6f1490582223684522490382fe09ec460885b863a0d223fac6a305c51f6671782e28fab09ec73042dd83fa0b721acc35910bd1f26432831912350d6618c8916867b0cf41ac44999b621b8c24c473789b6417a393c135088d185e2d58df08a8f046c7e644999e221262293c58720d5105e28c85830c12168c0fe86f287a73c746d74349823618242e38435145108d67418622832724542768d9482ff064c313862b02fe0624530417f8326189c11a831f04f605fc554811b0692281c1e986270d4a1a8c71782bd0e0e39243a78a8d122a290c1b98ad1216a406c45f43498236064c313823506920f4e85e834f10ea425c45f43498c4e064c353863d19b629b20bfc1930c4e18ac11a82d7091a05fc536423b8b8a160c293419386923c140c9823b05f63ffa11dc3491e0a164c11a862b0e6e3c5c0c9831f04f6171c17d883d10be1fd411d4349832618ac1a4818905ee240a1a4c1931e3608d40c982ad0b2a185c2678e15063e09ec2e382f711e61ac448b42ad85f60bdc4094193846a3ac43938f051e2e185425385930afe08d46d3831f04f6064c436885f107a1fd47ff85c50475064e7f186a70c7a064c52b87c913b1064e2e38fe30d4e18f4351827b0c122bbc2e38fe30d461b3435286bb1cb618ac4f787d5153a1f641a682b5055a01f46b28e2d03260d241e983d50a8e105a393c62b1cfe216c75882351b4e38543938fff0c2e129c16b8a5710a229944ec90010a323ff41d58ffb1d923fca393c72710b63ac44828e070ada07dc18f8ecb046a38546d3869102361a2c72d86bb10be27bc54e8595098e37f2393c907046a38547588da7063e09ec30485c70e4e2954765811b122d29563518723086a245a42dc2351b4e18ac13d8fe314ba3f8c353863d1d6208d46d3827b1c2a216c4318c3113ae1f2452a4c319fc6241635186890d21216e7f186a70c7a216c48288e712021464618485b8422216a758c2350c561cde39b8e7f8312297a52eca5d10c606244814a5d831229726ccc09304d216c477f456582fa388a15ece2f0e9e1a9c31e843b09d6)))) (q (q (ReplayFast.packedGroup 6 0x5f47978d7f20a205a456b892d1516036425c85cf1dca13ac715873b140a1b5c20e903f0ce1123e13e817d1d5e21cc247836795ae0c3431983671259123e13e8eaf10e605f408885e315b20b9455384b90b12123c54587190c7a1cfc7848e9b1259123e2f4827c876709f42f18ad905ca2a9c7458e2502220c3476c8eaf15ae24b431f887284fb09f41d98e7d15b10ece13e8e8b1b6a2b5c1728aa7097225e413e83b3125a05f413a820b061621cc77287350dc2123c3f68a411c0229aa3f7c39308551fb649682e5154e0c2c4398589060a05f42e7901b1c46281408886210969123e39a87430e7639241728aa7122a29040498d5f1fe90ece76c827c8763181c21a85d51b8d0d9e1868da71c2a2b1c5358dbf140909f613f827d055736d456b427f85562b6213eced705ca2a9c25c88bd12f20c8c2d186070fde1fb43f889150c4613ac5458eaf10e616240fc86430e7a1cec38385e5159e146c34d81bb091e1bcc29d827d04fe0ec41d9838506cd1fc625c87470c72190c75788728c871624183860c85cb387c32184cf15ae26ec17f82e5099a28142c38ed7094e183439a8ddd1bde25e485e83570faa381c4398111117a07dc1349097094a05f419a83130aee1fc26f7c643099e2b5c4dd82ff05ca133450285871dae129c30687351bba1cf433a8e5b14d637f445e83211e1624b40be8dee9bfb190c2678ad7099a28142c38ed7094e26ec17f860d0e761a2439e86751cb629ac0be8def125a09dc7bf82b906620cd4134831a9bdf37bc1608873066a07ec6fe42e58c86133c56b84cd140a161c76b84a70c1a1cd46ee82e515b137be7c28f831f462b1a321ce170c85377e18f85228c87127c09289bb0222377c56c8a051bde190c56b858709962b5c76b83571cdb17a44bc4c59819a31626f7cdb702fa144c28a8def073e3d426efc49d0aee1892385c3af071639b42004699a1161be434b83348c7f12e477287350dc21c642f48a8a893304fc5c142e58bc6387c4bc89bb1cfa1f5445e42bd89d610ec15e849905ca1d1c2b3c5670c450aae2ef8acf1cfa18942f188bd0aee16642d685e112f2290454581bb1c1a1c0c3858db10c7218fc34c82ab137636d477a8eaf15ae24b44398ee50972129c24e8aa685570c7413d8e0f0faa0aac13182f31bbd40ae2f08a8aa05310ec8144b97972e13dc5cd5021972a18845d3501787260dda716c3131c593a8e7b88db30a3d16fe21a8ea2892b162417e81fb092e12542db85bf0c422ad21eac5bb0b6a16f435043cf87aa15841e746b394521acc7fa501385fa3f8a806c2fd0b1207ec353873f0972046c30685b905c53ff62dc860c8c9714642c183a70c95397e18e87d50376397c1254ff383e60b527f7cf6d038a079414b4feb83da06ba7f4c20d05e1123e28d8ee3091e1bca7efc4db15053f762e783010cf6033439d8689051d31c610a8c7096fb2df4619813f19a138362ce8e0c9fa30f0c1a14fcd875e3fba7e5c5d5019a0a327dfc65105dd3e9626585871d353e8e0c884a887c70c5c1f146a98b7e0c843548b46957b3b3c55e846915253e2e0b4806f02d93dde017802d05353dce20f8fa29c9b286c7264a2f89ba138c51749a5934a25827acc97b046e26f24d2c23713493d3e2df84929e7318247b943e98af60fa278ec3130c653c6e1d790aa932325f411b89be80b3270c02c8982929f253c0bf8990932f05fc4b44955932e05fc4aa4f15814e028410e4f1192f605fc4de4ed582fe2562767c47303110f6e3808d590dce17c472d83da9d93385c4c44ec38b462272448c4691e712226444831f11212e7e03e8b9e991b323425886529ba312e417f8dd0888710cc2214eb3886a0d34257844899cf339c684444388d2110a748c4db1b6d0d5e17f831f06ad3a26302827b0ce6381a738c3091f1538b6160832e9c27132c7094de3817210aa262c4c507b6394c3064d7f86120baa359c361036e1aca6b2c4eb1fd61c62566c05f00ba15643004ac385e6370225dc415074e12ea52ac39506ed0afe1d082be8d6b12dc35a49a9877e28a2482c17d0a251ad62c5807d0d6923c625c838a916f41ec0668435135122c60858063072a0e7c2054017802e006c0944893845a3f7243fcb51029a3012250c4a10d19034e00a805701a51c4e1058eb2871710ec2748dea86a30e2c1a84691827e40aa294c58f209d149618988b08953174429443db8ba235921cec5cf1da908de2e38525046e177c1ce84c905fe39f41ed85870c1a1cec39a8ddd0faa09ec761907911710f6e2548525046e0e7426482ff1cfa27947888892873b178411b435787b63b2a11bc52502fe12a4264862d0312171c13d860914120bfc2c3860d0e761cd43668ddd02fa08dc547843308da2a64391856b0df6378c088813302d63ef456f423782fe149417f85c70952132450485870c1a1cd46ee82370e761a2434889310e7a19d472d85ed14aa2b2c1ce887703f636bc37d8191022212942b983c306ad149643f85250e26016243fc5e100b1216e73e85e10c4a05f42bb85ad06660cc4252811f1f4a1be684580ab02d9149611b8667031212fc2928da705e60c5c18a86f903f6016411b84a90bc2177c31285770b5a129408886fb0d4a1a8c35f86890d2238b447988fd0aae249a37cc0591026216c2f088568a4b149417d81fb046e016473e89030bbe) (q (ReplayFast.packedGroup 6 0x3e4021407b819a3e9439f865b02b201e403d81550e761b3439e8e5b0b9a161c1a684c509523a7c22581d9071e065421b8439030d03e603e882f0246047c7d2873d0b0e18143d487a503ee15e41008203111e37842d180f9068a0f241a186f306e2146c4dc40f99f4a1cf438386770e6a161c3028e9f0b7642a42f489931276179419183671371010e226833f099a26244cc88e1019a129c2b18ec7137a3e9439f865b0222056403c807b02aa1e943d4849b0e761b3439e8e5b0b9a161c3d387a30afa03e46f08181008626d41a684c509523a7c22581d9086e10e41c7818781f61cca07cc33f093615f426689891332238406684a70ac63b1c4de8fa50e7e196c088815900fa20bc03c80770e761a2439e85cd0b0e123c4df86050f4e1e8c19c80f913260e9c2f289b90b66415c120819903220a340c3827903fd0666134823881f3113419f84cd1312266447080cd094e158c76389bd1f4a1cfc32d811102b201ec24d873b1c921a24366873d0e0e1734279848f137e12341fa85e5209a0db427889b9111e17a41a186f112760d1476883230d3606ec225828d1f660aba021c521067e13344c4899911c2033425385631d8e26f47d2873f0cb6056403e882f00f601dc0aa873b0d121734279848f091a06040d1823904d207042d983f509e21bbc37686690cbe05cc02180f903320a3a0e0c999038224ec2ec8f3305550cfe2b189bd0f521e9424789bf1b6e264c27789a31d92127470b849f0ae6132c19f89990692238432880cd0c42314219fce17093a26d44cc833f069a17942ed89b9055615542a28d8e8b070d345cf45638cce123c4df89af09ce264c6d08e7b1312158c27c86211e2e20bc7b5807d172e2d54810839f1fa9158e27d89ae896b18ac155448f9c3e178424789a30bbe387c4dc84e3135e385c3338989137a161c26585d70556178c73e85c31276216c44782f30376183437a8e0c891f18942bb85ad094a04944c943ef80823d3205cc57b0aea3692058c0b101720fba155c48f13760aac70f8aa6892b123c4dd82ab0c762a9a247c2ab154e09fc1728ad9092a158c273848f09f613d473d8a4114d628146d0811102ae21cc18c8317125a1944335415785f601f40ab84b48ac712541558aa70ac639ec502456394d612541558aa7078e158c6d0858310e63dac17d807d171e0c544968651019a2cba2c1c2ab154e158c6d0849514d60c6418b892d0ca2033417b8c468ac7125453583c704fe13cc5208429082a158c4398319062e24b406682f718823ea47a08cde8ac729041d3827f082a0b9456c85a1078e13cc214860903f6162c6d486b716021c42247c2e515b2158c247449585ca12522b1c31f1cd9123e1728ad904fe2a2c27284f309063c9424782e5092a158c18a83191ad20bec439456394d624b43288562892b2b6424a827e891f0aac553827f1e4a123c2524563819a318a247c2ab154e09fc1df83b9148228141d9c4f307ea138c20a84291b250d9e2cf81bb049e14ec045909085cb0aac55385e312f2177c5678e7d117a06ec2f08625151615dc2d684a5148204446188e0c85570aac1728db51376046c2c1848f0dd638bc338890285cb2b5c1d9863d0e7e0aac31f82e513760d9c70442e5951610ec1d9863d0e7e1bac71786e5055609fc256860702360bfc80688730bbe2b3c28d82e51dae158c2c087230df62b1c13b89791f0a24b231fc5e10555160e155858304fd0ece155827f0766160e26e902a87670aac2c189bb091e04446ea8fe910e60c1c71285e30bbe22f44bc8acf039a06ec693830906ce24b439d85cf0765160e155827f095a046c2f089a115150aae15589bb023609fc56c84e11dc22b5c24786eb1c5e160c190861f117a18fc338c2f3062e0c544398eb7125918fe08d86071b4e2b1c28c863f10e60bec0fd858505c615bc13b8a051ede24b231fcda7158e146418c8269125a0cbc53582f704ee0ae41d84583823612d44398319125a151e13b8546896b0bec75a42ab84fe3b8415544958c522b5a247c27f095a3bec53543d594ee38321d9c6070bbe2b3c2f085e3151625e413a843b1dc50d9e179830d06120c2c56b892d10e616242e784b90c190b9676b860c85bf167c72f427f956e09f613f82e5154e09f44dd811b06ce21cc16f8a05075612dc1d98ad705fe161c1ea88bd1b3209a452084ed1ba212d42e7831f125a38b44bc43d586420f547fd43b385ca2a9c1d5827d13760c5c6d39097158e22f428c85831ff50b7e1b3887305be2b5c18b8e1485bf0d9c43982e5154e09f44dd811b09720bfc16f831f064225e445e901b04d229042768fcd1b9a18f439f8e2d125a09dc7818e9a85bf09f44dd83b30dd618f4717873f05c20b7c2b18ffc87670b94553827d13763f345208d99117a07f41708e2f0e8229ac76b90a686cf0b94553827d1376046c1b38ad709721624806863d1f9a29041d98a05203622f41908ed71ce90ece806863d0972046c1d5849486cf07ec17d821105ca2a9c08d86071d0228142c5807d06ce24b418a872b14d615bc30f905486cf3a0450281fb05f60b94553811b04ee3fb4535427d85ca2a9c13e85e315b20ecc45e848f148205f4757887306ce3abc43981f909da181c25c85891e1224b4772873d0e6a41a437085bb1bd5123e13e85e315b20b94553848f05e20bac10282f310e6) (ReplayFast.packedGroup 6 0x1fc43bd8495061a1e8483287d30b070ee426883f0892b060c19f8aef0f62385457788010fc50cfe24a833f0b06200470a90930ee9160e19f802d005e17dc06687c6867f0cfc18a8549832e1dfa19fc3150efe0c3424a87a505e61714379817f04ee0cfc3d78789019a15242f387b2867f0c3417985c50de600ac0038005005e00c42c986ed0b060cfc1f887650772053409b812916710cfe269833e8ecb00ac0038005005e00c41f88b65077204cc0948c9e8b0700b4015802f0dea197459085830f7d1bb62e286f30c0a00b4015802f019a419432e8b210276306c26887d6892b00b4015802f0f961edc2e88f6f0f02065c24a82f3061a1eac06686f50cba2c843ed85838276134460d44959ede1e0418087cb005a00bc6e141838de60d1c24a87c703060d3411e85830ed21e4c3768ed9062a1eac18f82fb0062356a376cdbf0f01160e11e87c7069a1254028802d005e00c402985830eb208dc3ad8ed9061a0b543ab82bb186a341c1438d488b0712543c787c7046e160c76c87a48b071f1c1a6849500a2014c16a877f005e00c415d858283070d1c3e3849515de014402987e30f1a1bb476c818305aa1dec3b282bb005a00ac03e80cd1649160e0cb8d06895f1e940c18766892b1f1c0298051009e015403f84950fe212bc3eb84c700a60144027805500fe2bbc38086e50d9a160c3bd80cd153217a43e6458380a60144027805500fe1c0437286cd0dce396c2e389d31d6603342f3877c895f2bbc3f187810fb617441a684350e0212bc37286cd1e51125624a84c70b05125657784cf0fe220043f187811b7e12543b44801867e1bca2c1c5830fe30c54849458395de08f401580310fe21d5c2c1877a8fe300b401887f1069a31623f8c02d00561d9403e80cd16590d1e40083470de51fb62758e2a8387082c0e18ff48f830c5473547a98a32391a3d3c1971ff11e8e10b8d048f2b15fc2c0907d0fc11cce6058b5902663252395c30b0c9d1c6e4cf84928e2330348388c968deb0c0408d865c8de739f43fd46f1964e301c0968bf68ddf0d9470146ed862208dc355c7a115de1eb2188c78d15de1e520c1c311030519b601780310afe14cc77e40b9817205f423d8512817301fc2f28de51fea15ec05c843115c101fe2f4807e8cd3163c83e407f80fe018c2f187fb0cd21f3c27587d68cd301fc03185e700160ddc4d487cf0bc601fc03187fb09de1eea327c26920710d461608f76847b0c5c0c1c2010b2a08f203fc03f007600f412c82b7065605b2000c09f042a060c33686690d56193c1a8800100fd1b3e05590988ce302b4338433d87220cf2362c11d1c4919c61c984050855144623384130a210f6e27683da8cd7136c7c384d68cbf197c6c483f91b09197e1fe83fb1b0505be7e4806702dd0d2e1a58fc514a518fe085854c8c6f17cc15545ad85fa1832224c4330891077e15281de8753392c1d4456380be03422a6c39f09090236123808c8a730f847f044f182b22b22262c5811595126e13d81fb1569123e098812b043911d618282f71385016602c8a7488df11bc53184c9157d11be26184bf14e90a2656582891261111e2238ada889f252c4ef8a0b046e2632223ca3706060bf4472443983d206ba144c19710ed086e13b85d303f6065c10d8dad05110e9e1d38ab6886f404453743c9926a033453a427f94de09fc5558adb10ee17c421a84b3214619ea1d6c30d1dd50e9e0c48a62871f083c09082f086e3146c2ce8f1a86cf0e7c71b434b89863f1425f8a588693062455b43478c4e1fca19fc62b067306243e0428f897e22da13cc5910a9a14b2132c7070a7108764b7860c83ff107420541d995c2405c51441c1838213942758a96838329fc2708a7883370d345c241958bb60aaa0c3c0cd164d06162679094818f1ef43dd80208087387c021407b869a3a7a021c48f137e158c4de8f0d0ac626f419f89990b9a13344c48587094e123c4df804300f6268c21986271376031c4da834d030a396c2548191030e183439d86cd0892031472e418785e603e20c2c5cd0b0e1b3c39e84490c1a031456140c7891e26fc2b189bd067e129c26689891332010c31389bb0b9a161c063873d0cf6183441782f3030306ac07cc2cd052d031e24789bf0ac626f4279833f094e13344c48999008601ec4d184ef0c4e26ec2c386050d7619d438381850e76031c235844f08de03e4774882f060e01f40c083d1079e15b41a2900b1b5d06162e685870cf6183441782f31dd23e1484b85430a9a24ec447869b1371031e33a86bb0a4210cc14185cd0b0e1e9c3d186cd08ea111c1a283470696031c0658ebb105e0c1c03e818107a215b42b483ad1b5e087439181d7030a18dc0cd418193261e9c3d184130caa223c0fc821d1e2a0994362407b8ac626f424789bf0bb60562021c563137a0cfc4cc84cd131223847d2873b0d12010c03d89a282b3189c155407b91c217a449d8f330bb626ea021c043091e26fc2778da11325010e2b189bd067e13344c488e11f4a1cfc32d873b0d9a1cf43838999019a3b1c2e68587094e1e9c3d1848f137e04440ac807d105e01ec4da85910086268c2198a991d3e111c4dd8345089e14ac07cc5430a9a1c6c4dc4043867e13344c4899911c2033425385631d8e26f47d2873f0cb604440ac807d105e1e8c3d3807b136a164424d848f137e))) (q (q (ReplayFast.packedGroup 6 0x15401883fb07f2178c2ef81c50f1e0dd43f381bb1a5d00c61a38495009e015403f83c708561574002807b012a00ac00580310bbe0dd413e83cb16360fdc58b44958aba01fc03d80090016014c02a83fb07f209242ef81c706ea34ba1a3c005009e01ec03f8095005600c45f183cb162901fe03f8fbb0ff50a0e31682aa8337066c3f8877e833715742eb82830aba0144029819b0bc60b520cdc19b0c261654027807b00a609cc197419b862a066a16fc1fd05bd0b963d282e50f1e08dc3e3419b83360ce62eb855c8337066c0288055062e122c6da860b005a00bc19c86ab0f3e1e6c3d587731cae1d6a19ccaef068e0ce43bd87810eee1de411b84950ee21dd42f4854886730d1c0cd805100aa0c5c2e284a7091636d400380050cd20ce432f8129092a160a19cc2770c12066c19c87c7019a129c18b855d005a00ac017847318322ba4595812d18160ca461585e1042a42dc3b0466995de1f8c3e587690fb636fc24a87b68cbf09dc18b865f0336014402a848b05e62bbc01682e30d4e196c33480cd02aa2fec7678505156d19a63e187cb10c61d7a1a3c31715de1dfc1a387e30f961da448480cd0de90d1e57785c90f8e1f841a386f50ecd197e03d81fd03f61d522e2c3170b89193e06684bf08e631822e2c6110b261dfc2c1caef0fc21f1c3d7876684fb197c5f48beb07ee2f9a0cdc07f0ff6175c3d9827d0f8e066c2aec07f0ff5066e740819b0bc2015402884890aba11b43e7455d80a60154577855d0062362c2ef856f8a8a1f9a2a4c055069a0144016803109120d1c3e7846d18ad0c0e303856e83371f1c1a687b480ff01fc3f9819b1e2e1d9a0cdcaef0fc21f1c0cd802d005e17443da8f6f092a1dfc1a387d70bee1bd418687a4847b12cc700419b847a07e4577830306421f8417d807d005600c4188877f062a066c3e3431185f6065c52e8f70860701f403f830306221dfc015802f032e36fc7fc830d0f350c46577802d00561f0c355877b019a0c34188443f819a0c461808b26860702e43d2423d80f61db2108cc2916e204fc6624201819a2a6203fc07f0f8d06662658ab480ff01fc3c781838bba056203fc15900f61db42d1832300fe00b401781830e6a1d0c6ee8623008609ec78582dd0efe0bcc735418383060bcc2e684c90cf618343b385810eca1f820c1c02d005e132433d87670eca1f842c08e9b1cd61dfa05cc02d005e0c2414e407f8fae01fc05c82750efd02e603f877f096210d42e6860501723b943b387650fc214642c0839c8173181439d8ef91dc613ac3e785e50fcd01fe2e68e6300fe162405c817f093612c43ed40b9a1260c2431387aa80ff00b401782ab02fe0a7418983090eb501ee37987c7047a173403f8ed90f2a01ec10082110f4901fe03d823d0efe0c0c05c83c703321f1c379860500a2013c02980550fae171421a84b10a321d8c0cb8ee50e761cd434487a90dc21df413b878f0f4a01fc8448e24817315243e3823d0172060c3da843f05e61dac32787010dca1bcc18884350c0a160c3ab82750f5115263e3823d0172060c3da8307087d0c461008183017208f43e383110f6a10fe25885cd0b0e194c3804311847a0bcc3278e8b1c7e1e920c1c1990fad02e60298051009e01540cc823d0c16060c37987d709da13ac3dd87cf09b202e20ccc31103321f1c1a3c0cd0efd0c463e3823d0b9a060c379802d005e3b641668295062608043b387a50cda0846264849a8403060c72c878e83330d1c03d8311047a0bf416b87c70306066472c84c9047a16243e385cd0de6126c3c74199842208f4305831b0cd215242e2407b847a1f1c015802f0ece08043278313033215fc2cb843f0f9e160c3da877f099210cc03d443f8bb6060a1a3c3470ece193c18587a4868f0c441a38197087e1712334c02d005601f459345c58fc212be33487b4887f00b4015804300fa2cba188c02d005e1bcc60a8621183908f63f987b9047a0b5c25787c71db21cac18686130b260c443bf8dbf0f8d0c46016802f0eea37143ae423d8f8e060c379860506221aac3d685190ba208f42e2875b0ee6065c37b878704ea0c040668dbf051a1e6434284950cde10d43ce43118fe610fc11e83110dee1d62188c43f030617143e386f706221dc42e880cd1b7e1bd43c484950f151bde2ee8182887f1bcc18f878d0f421d9c3e387b90ba214643b586f3005a00bc0fd87b10f060bd40cb8e890dee10fc60947b18ed61f1c01780310c26164c3bf87b505ea065c1a68d0a8f431e843d887b98fe61ece57787e08f630bcc3798fe30d4609ec3e386050a32174439184350fe61f1c0c185c50fae12543bf87af9b7e1ed23d0c6f3063e1e343b34793886a064a3b5c183005a00bc73546f78ed61e0c7f186f71b551e363e3802d005600bc0188201047a193c13487650fca0c4c11c8783019a165c3dc834d18951df62ea860504ea19bc21f828c8ecb00bc0188eb889370c7c17e849a8ec73b947298daa8ddb07ec74445c5805a00bc3e04583805e00c43f085330b221d9a1a3c7a51db21dfa19fc4130d69060e0c181590de5060e19f8347030608f43b44183868e0cfc0c1823d0eba160c3f887568b0708f43af86f30c0a160c1058f888b0712543b190650eb50cfe19f87f2892b164c01580310b050cfe57781830de618140158031067e1f0c3f187b10b26) (ReplayFast.packedGroup 6 0x86e0668a64842f21b4180892283bf0b5c537831f0435074641788e10f4e262205dc0bb03bd03de02d806104e5015630985d70aea399c30a832f06660b1c02a81d10a1a10a43d082e901ee26fa0e8c613065e0ccc16381d102be1104733817d00aa175c30a879b0f1603da0e8c0550706399c78b86131b4e15d417680310bae20bc0e888e5131a1e9c4db41d1866605f42ba82ed065e0b1c31080f70f4203c468785c11a8903de4478323127503c679089ae80ab0ccc0be861300aa11041998dcf0ae603c206fcb8f195604cc623405585ae0cbc16383831cce3c5c01885d70f321e9402a81d107d603dc06f879e81ef3c5c2eb832f058e1e943bc83831cce00c410b80f687d734f421842179cce3c5c01883830bae0cbc16384f90f3d07463d282d70f321de41cf879f01be13e407bcd0d042a2e2206fc4f91a71015630985d7065e0b1c6e782d105720ccc1c18e671e2e00c42b98da700aa1e3c1be87a51f5203dc06f80f182be129206fc2d70f321de410b8d0316de31ec68c8d3b184e2f643ce8027012e00d405d80f103a20aa423480de81ef057425240559e2e175c19782c70f4a1de41998fa905a20e0c73380311b4e17b41af817906721e3c02a804107d603dc01d821681ef34dc63d8d191a76309c69a8d3f08a214d407b46ff9a7a1bfa10bc217048e221c637821516651e9617d8778842f085c5e7821516251e8604984408f3f1de417d8d0e8707369c78b879f036a0b441c1479f9b4e3c5c166832f066207a40d7801b1eca0a623c0c2fb0f011e7610d8a6f063e266210dc93712ae207410d88ca8f3736d44df477b900a0c8c40c47798ef21dea3ccc799136625c418e88b48f331e64446832312711e66190831f11091e563ca8d6709f633723cac4f90a0e338a3c7c5d903951e366ed818e86ff0dfc0da826b04b51e2e09284d48e37137421d871a8f0f1e0c3c389f51ee21a8c36689d905ea176c4f2478982363f323c3cdb513111e0e78b883c8ce713ec27b8cea8a8f1464304880d106e20ec13b85d3086a19cc2a343a994360ea2293c9dd1f3204a21d4c3a90a4e2a6a3c0c1fb0b160c0a3bfc93f04ea23923bec11b0ade1fd23bdc825063a20223bcc321063e200a147c5d5051d1dde18a86328933126461d477583fa0c841704773860220d23b8c1af059239123b6c11d05d51dae2cf908e8ed330240a28b288ecf052c5a84765899e3dd229dce3908a614ea3b1c05f1d79194e0f681f30535002618e8008837f07642bd8653037e3fd236ec2770f5111de1018fce8833029c20c407f81e211dc36e807e8ec31d5c2708ea08ebf044438c45918b2214b222dc2a908b51d761908f348eb70eac25b84908eb30cbc0f482968eaf1384279861b0e9a1c2c31581530bb20aaa2b3c11b0e9a1a9c2b34755861a0c54470472b89e6135a385c59b0c45159e2b382e08e0b0c3470a46f7a0a640ea29ec08f02f205b21e9c53d1bcd0f3e03e86bb0cea0f4c1e746f582f205d403146f3876e0d0a36cc0870112005478c40298046009c014802518362c841f28c168d9f0bd42ea843320b11b0e2cd836509de1b622e2c17d02f6145c210833886cf0c8c2e2428d851a36b410f4005800a0d9a1f7c00507dd1aae00288b08d5300146f0466d800a2bd2334c0051bad197e0028e3480eb001403a426d800a09b2137c00504dd197600289f08ca7001470e43bb800a0eea324c0051be90086002802080c7001403145cb8b4635922e2c1bb0b59085e10b82131619170610b821316c516fe4448323064224f22dbc5cb180516b670687050a3d160e0bb8e7287670f1c1d945818c0617022b7c6070b7d15ae2e986f48937162424d431183f60c42004c277001115760ac8a6c8a9313a4385452789e639320c4c18912a90d462e68c8c85eb12fc1a8421b85ea086a281c5890b5912be2d186a8892b0ed47b9445f8ba23aca225c31d10810fe62ea83f887970bd41e54053872a014a222c2530d9d06f613581bd04b10e76301839c87fb181c77c43fb8c06149a1fcc2771efd0fde2ea8f308797174c32e438d89923a7a1c1c1e9065d0dde2b6856b0c0e10d42df90b286a3175479d4347990e0fe46444339800a28f215fc005057d02e61c18039014a140c05c8e5485f30f2c7db42e586ca2da2143c0930b623a4a142cf8d1f7909f61c3838d1b0d081e26584c1157d066e00c801d025103760568f5a8103165c1038081047102e6013864880ff03c406e407b889616dc2224055800a00f4728405388be3e7c00e837680a335dc5cc83cb1add013e2e684b10ca64052018cf3720320cca002c00506a20ce42ae82e501720012017cb11027e2ec2016c249196d00ae5e682451985002e5ef8d430492347a004c5cf009d001e27485a8800b001401887e10aba177c2b785d7055500160cd87f300621f842c08009000a001c03f800b018e157402980550bbe0dd42ac87e7005617843e7402b8efe173c016802b005e1c341b28703174631746898639050e0534306404f85f21b0a018c4af006201fc3dd403180f61db4027805500fe0f1c215800500f602543bf802d005e00c413e8bd1176a0a145f0855d0bc6157402880530bae0b5213ec031009e015403f83c70856157403f807b0012002c02980550bc6177c0e2878f06ea1f9c0dd8d2d07fa34c2018c55d00fe01ec004800b00a6)) (q (ReplayFast.packedGroup 6 0x17645344563863e293438584e509d6297c73b8a568a8f215c7f18a8e8a6b201c411844b10dd02e62d880b88a0f046c1718e310e3113565fc8c93027e2d0224cc4eb0e01114636882f4889303340cb8c1a887f33b4628812b19590dde3bc8376876304c40958c64870709dc13d88d486fb018421843778ef620d21afc9a709ba26b21aec133025a302219ec51b0f01043e0ba810e85df02ac03142b385662eac597813716910ace1598cb1029a2ffa159c1330276319210bc27b0d2a3b2a06bc4cf0a2502e604981c880ab3b147e540199e2e015400c88130172006478b885081733c5c00c80d70172056e13a81278bba208a06bc0191e2e18143048db506bd02e62ed80cd0c2a02e4267801905663c5c6d3886d069a174c28c84a706ba215a00cc0190172035c093815b0c2a133c733878706220e0a0adc0551cce23cc09380d70c2a02e426780550032369c78b88e102b6241c15682b50bae0a2410b84e50bb6243a10bc2170e160bb62ec8152842f1d1c6d890bd030f1774468415b923a36fc52f41278172015400c86130aea399c78b8fbf05ae010c0938087030d035e02a8da71246184c06b857500aa3efc00c8da71e2e085c6dc8a6481af185402a8019094e369c7338f17124626d410b89fb14ca07ec7b8807d019a1a9435186a70cea1a2432d903307f238f40ad40b985da369c54e8377067a0bb406b80b90032184c2ba831105de26aa1bbc2ed1e2e217a1aec43320b21122176c0b90c2615d4176835d01ae0cf41bb837d070736fc4cc437d86ba0ddc6d389b486ef006419e8f710d4e18f406b8da70622336c532435d8c2a129c00c833d01ae0eac1ae837706fa046c17b90090acd0df6275833d04ee3c5c6d3886d0ba6035c00c85db0d6221321bbcf17105d0d7678b835d06bf175c41a435d8bae3c5c42a833d04ee369c43685d301ae0064358433d867a015478b8812867b015448b80b90c2615d417680d700aa006478b890711c207ec156905481af015473388f31b4e184c02a833d01ae3c5c1ae80b9003215d4733835f10da0bbc2a3882681af041406b85d915990d7e180835f1b72275a1afc301032e17dc64e8f9102563cdc659435d836a3dec1688600867b02e473389ef00aa399c78b833d06ba0d7c23d8f4106ee046c41388d7130a261c18080cd09d6311a1bbc6130aea0bb21afc0550032399c3c388f286bb36d473385d70236263219ec0551b4e399c78b833d1b6a175c47a89ff1086263453780cd07950cf602a80190c2a129c733833d0f0e23b43b0843511cd0cf602a86151cce3c5c285847b0902035c479833d09d63264655814117fd0cf641c89d1060203345fb40b98c2a399c26a861501723ee47338f171ed6006428581d08567015400c8e671e2e1e1c406428b82960514607421b82be0cca10cc4230842018a109c5730ae200ec020841083bf343c0ef821304322dda0efc7a316cd061e70d8c528173399c78b8f6b00aa02e429f8019030e07460e88b5519b2052c60441d1893205043b4418782fa373a05ec5070a0a364a05cc6150c0202e41d08e671efa135205ccda70c021764702832e80ab0b346d386151e2e03e414c80550bb218047f581ed0ab2006c2b1405581f23ec4083801b0bb606bc3b880610a16121200cc38301f20062018c6410df500662eb801912623c5c6d385d71cce006453786190062015443689ff00fa10fa02acf170bae399c00c8a6f0c320e0c02a8dc50f05015643b8dbf14dd006630985750c2a399c00c84d520de177402a807f91c20c7c46840558c2615d430a8e670032135483785dd07063c5c0188da704120c7c0e889b4803b2e3c623813f19c500660be85dd00aa098c30985d70aea369c78b83310572006400e81df0a6a0c0417488d8803b00642ee8615099e184c2eb8575094e369c7338f1700fe0074436830111dd007628c80b9017a203417d801c817b0bdc18088271036210c17682750c4204442b79082817320ec18088ea80ff006430a84cf1e2e184c2eb857f00fe02e46da80bd101e0bec46d40bd817a1c0466d862111c902f61a686e70dca1aec3668f2b0296117a05cc07f0032177430a84cf0c26175c2bf84a71e2e368c17b83011056206441a83ab04ea10d430385d10a32187c310837680ff00646d38f17042d00662ee86130bae15d46d3818700322494467831f05d2237a00cce670c26175c2ee81870aea006447a88c9063e007617488d680333c5c30a8e670c2600c40c3890706620b4426784f30c320e0c2ba8da70bda0d3405c8c3d067a41fc1af835d06fa006400e82e9056604a47328bef188630fc5fb80bd08a201fa05ccb61164e2d4c5c280f31ef20cf483f835f17222e1c5c5839901722e220c3c3310572177430a84cf0c32015413183831cce3c5c01886130bae15d42538da7030e174c10d82750b82301c60990490516065c34286e1076221544278837025a18846cf43b18ba60a2c34686d10a321e2c1d8883a8f17117c42f45c1819a17021bbc3771d1d170619882b904c600c40ef8535032e32cc09f8b608a6b0ba4414421b843603344a087a71039086e6098197104a207440f881b0c42117c6e48700830f177430c8e671e2e00c46d3886d0436255c4a2807d030d086e78b8da710da0cc415c8615099e186402a82631cce09d410d8ae7209201f44eb83b113d9) (ReplayFast.packedGroup 6 0x13ec67c44f589ea13f227fcd970a0a33f227ec4fd09fe33ea3e9c4ab0c7a1d5a3e7c99114dd0676164819c8f9b05fc11b8a6e8f97231c72189c28f8f32bc629813317351f0e05b8fc9026d1f06616813f16ed1efe5b68c25027e32fa3ddcc51195a04cc5cc47b9898612b455447b793f201f443547b583122aea3d6c7ad181e2d740998c988f67282420a8a448f631ec40a7c14f0486091c587414f829e2c523d8c61902661ebe3d78243048e2eea3d7cbbf048a328a30cc619184609145d947ad8f5a2ffc0968b2e8f5b04fc0958b488f570aec22547a985860cd23d3c03b0082102a3d2c21519891e8e264867b0b6e21b23d0c3230f251e7e6d9875c8f3b09d41fb478f93560c7c4b2478b937a0c7c4bd4787937a0c8445f47838fbe1ffc31487f68917006424540738c1e01ca036c06d09491dfe727840a87070e0c3bf43b7876e428207ac55301e91df61de8f12891f173c247477b9d0210aa2dfc6071f4d0dc63038370843b173c10e459198e22cd22b5c6971f9113860b68f5d01860082230cab703120e9a1d8c46102d908565aa82151969096e12d84e709c2225a12dc8af09be226a0d3c2a5054631da0a7c24516d505361da8e6f081105262df814913820c744c041498b7e231209ec9f913d613ac4f1412f8ae215d412d40fd829a03f409e8c0d025e2ff209ec149027a2fc207ec14d029e050407e414d829a301c0a48c44829b053c670812b195104de0a681a7193204dc60741a78762050c5ff414d996231940958cfc826315ac09881a7166e05345f841a7827604dc58f40f5834e1642012c02501e91de62f180be8ed30b3419b476187462cfa3acc5d709051c964d882f7123d194e1858e088b1b016c84543818b1a33fc1c08c10859f00546f841f59e3e1892051c653059e06a40fa409981460262358c50908511a56358812d02562c92320c33111260cd20e2c69519d1053e0a78149026e32420c6c18d038916062e6858082631c942b58131028e2c72051c0a30c81165e2cb8203047108a6114852e8eab3eac13790188e3f09bc18d47118bb2379a2b5c56b0e2105260a1814902622fda34acb95027e3132348cfe90399163634a8c67027e2eb20a5c691029507c60f88c01027e2d2a09acf950eda163207ec135192d02fe05f80fc8df7018437d405b80b6015c24447018746156c37dc05d09111bc6080861e8d6708bc734456b8e4a2ff40968b2c8aab043416a41398ad6155409c908517e11ac659e813f17e91a468118b91027e31220f8c12b025a2cc20a8c1f1014905160a286b10d222c7c0a88c0c828b1acc0a2814102922cb2359cb8d0286051c5934691829e1a445ad46b196a61a44603414b99ca30440a58b5e8d4f30445af8133193508ce1ca8378844b089411946958286051c5984381829a2d7a053c5190a362b12050cc7d1a8e0aa4690409f80360732000c0011615009e01380a30141009e05080a7013e2d5a011c025004e008c590427d870209f2346c2a50552348a1f4c2a5055232e2177c57507d100de01a80368393177c2d785e3039100e61518c68806f00e401b8c74817b13ec05e40a580760bba050c0a1013a02945b940a1969e0284663409981322f1404b8b4e833b067414d468583d207bc14d4099813a0264588439180820e44031466f9bce0a7232bc21510d9190604d809f1615187e06180ea8c33090c1238bae8c272adc141897e8bef042c32b45d389c2139c4a78a2c8b830b243ac4033806e00cc5e141d399ae074c660459384a6078c0e2458d9db600821a4c34914bd15be02181c08ad715540a2871e8acf0c5c84b4139826a04e458f45559cca1bc2000cbc517822f345e18001178d043e071810e872f15541cb8df91f25158e16683308a6b04a47e880208a6710ec746838a896312c48398dff0c69001601d80048a4302b401d810d057d1286085848488a314d441742bd80ba3f4a104c277019a12847e540198bae00620c3c11b0579049e240807b84da1a7a00cc07b003217744ac401980f6006418a818700f63c5c09382090a42175429982770c1201ec2ed801905e607ec2ee897d12be25cc21985071d2e17644b28975099e146c4b680db88a21c5a001c00301b5148625384c70c223a5c2c989fa841314cc03d8f17019a17742908823041215ac73d89648a6701ec00c830d0bba24ea03dc5db00320c5418682f31e2e3b4403d879b13321d544d1882f0c0a03342ea84330bb226e428d866f0d0a1b247e58191032e26d42c68e970a66129c823407b80320c3418a8ed10bb60bcc78b860900f6241c4988813121e0c7c7f186e90d4638bc48b874f0ac61764493456388663b8c38585d109ca3084267891c80f7006418683151da2176c1798f170ac6159c42b8a8f0a8e033418f86a31c5e1b34344874f1f9606440cb8a850b1a3a5c2ec8533094e2a1c1a2851b0e1601ec2b784f714f2133c53f45679e2e006417985db061a0c5476885630ace21dc0fd85c10bb22b4a2e0c4330baa182428d8ee30cde1df435186c915560b8c17a81111576133c24f45679e2e006417985db061a0c5476885630866175418f90770e061d1c28f85d90ace146c3858e8909d607dc0fd81fd10be212440383bf0d65159e18f843310de054c37481fb15423a2426785191d2e2b022b1ca4d10a229bc7f1831f1c5e3a8c3a78a150ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x9e224ec4e9099506660fe858703310fc61f8829f0bb2127428e80588ad310ec08d84e90a62132a28ec9bd02fe0aaa24ec5d907e2056414f87ce87e30fc42f3897a86bb0bdc1ae443d8876046c27484d509950fc62ec81590bce25f21c6c0cd216d0bbe13d831f093a0bbc52b42f186621c7c19a42ef89d616a20f6c4b9021710ec27483651bd614cc37387070be21c32059c51d087a1c8a028c0511cfe175c55b40918b9e0c14306839d0e6a15a482240519576200c048805101663abc0f640b394fe024416b85f71572297c2b7891d10ce162426484331dca0e3439a83450dc2387c26b8a97021641cc6ce8111074a0bc42ba857905de02cc1f845f79d5e02420f6ceeb059a18041848ed9052e3c1c19781ed0a9b05e413940919006024229ec43b09aa1c62298c2770b921356304909a8997046c81442658a86099439e449d89921af220fc5f10be6353a048c0911dd5101e04582588123177455c89af05fe024205cc2d1058e024c05c832b02a90fbe3548da080a30144241414d8d2a05321f3c1fb04ee141a1d1c27b0e450d76190879f0e39042e08587350dc22a5c3ad89f48217042c4fa40cf819e147a145c75d1b66107a028c5d700a100767dc801c836313541ae8b5502562ca20a7c6f1211505366028b510266323a094c275054a0fda083c7c1199503065d38c5f027e33da00ec0c10039033e6d9877481830a2c5ae8141165d024655c8a5f09922042041c5190ba21bb2028c5dd01820534028801901060e7c7b183b501220404083816d214a101420382bd0d6637dc3cc812881231534041c5fd0182053402880830122040485282bd06160cc2048c08301820534028809102d6375404980f70909024602880830bba03040a686f1214a14f47e18eaf04e5020e06085dd029a01440418101020e05a485283310f320064179889307462a0a041c0c10bba053402880cf02d205ac05f80910105033e2ee80c1029a014400c86f102da429429e87991f8612147aa827307de0e6c06781298fe61c946b08c81187635742298806819f224c11790870361020e19880190106033a060c051029a04a406082cd020a0c9400c814f040f19ac07e414f80a2053409480c1059a055408280ab064a00643f386f904d205bc3f88051003a132c0e84129873e1b7a060c14d00a200642ee80c102d205ac08080eb017e02ac00a809504d2019c067c66b026103062ee814d00a200643788f8b02da1be405582691f92053c1d480c11e0e033c26b87c2818304a40608530829f014419882f3029a1774378816d01561be41348fc904d6006470f83e7014a041c0a7849d0f860ee4103881087cf0064179839b1022129c1f387388a63135c05b44cb8c422aea0a6c5fd02990e8e253880c83633ef47ef415582d61f9c0b6414f894e20420a6c051066904f630c813f029d014624185d700a20b4416682c700320c9c2ff85f71f8e04f47ca8e1f0362135c2988ab31012345209ec7251021042e7d2891c80a318fc02840bb848e092468e40518eb20e8c241813d00a2387c085814d02ba02ea0a6c019027a014470f8dd51afe29fc54b8ab910ce247425c843b0b9e3b941fe82750bba25b2028c051090504f60aa87a702f204f46d0880880a305543d3817900a23f0c0a6815f0d55053600c81791f863f1c33586ab1b02024c265405182aa1e9c0bc8051027b057c7e186aa80a305546d080190f4e05e42508fc30bee3f1c33583950d5605340498091010a04f402884cb8bba1e620aac483103a055409283a902ba042c05dc0190bda3d547e384d71b02366c6ab8c8b017631920aac1550905081e51282070996278c27789ca82ab00642f6881d02ba1ec40858f5502aa0a643928d611ada352c64180bb188d055600c8fc7103a042c7aa81110f6205c4512881f065e177414c880d0f3209a44008a5f0c6a1cfc32d8155100e033447d84ef1241207e14c8724900f201c52547b18f622074775881f0bba0494185830907522a5c53f8ab912da219c48e84b9087609d42e783fd1dc9207e7758fc705e61774408481d8f6220746ea8d7f1c3e2a5c53f8ab91466247443384b9213e0e2a40ecfc70cd6127c1d48a97135e046c658481b86ca14ca32bc6571a65206618f8ef290232aec53f8ab914be25b46ef89ae901f2a6c08d89b287470e8c250480d94fe2ae44d7896d0a46297a3d8c019090514063d88ca683bb15cc2bb83b9203d076e0ed81dd1a9913e602f8057085d02f627c80bd0a0113e605e8cfb09f233d2405c80b10fa18b443d480b8c5618a443c465799ce342432b8b828317062c21c45018a0213dc67b480983822aea3f9c7f30531201e066890c900b42e455b475b88761d6a401c01906911fc63f88305060e2042392c72505fe0c1446e480190d6208418f882c8ff722d431388b28feb0b048578296840f081c4fc47f39b820b0423047f190d20c0448f473993aa27dc2638a6086d3176439c40b381660da47f043d9848e090c5ea43699d560f621afc36906bd1f9e07f82c70c3d107e1908b468837107c20d83388f9f1f3c155447588ea239417f89348fcb01d430047e381663d4a3f0c2cd1dd50df63b1869706fa0b523efc39907260d0a0c6c1e50319016602c8adc8fb70b1416180628faf0c1c40546dd8c121b7227fcabd14a213f6238846914e513d627a84ff09ee) (q (ReplayFast.packedGroup 6 0xbc40ff8685017e05a20ffc33705e62b6c54685071551014e047900700a6059a0cec31d0a2e11fc3d3811103360d3c52a86a50e2a07fc80386770b32022c19c8f570499028e028817d0145057e285905f2006057c52a840a830305ac0b48faf050a06c2051c00700a2015c22d82d10a2e11fc75485830bba1e9c2ec8da11eaa11ac0c0819d0532073417986850536028c0c88a6d140e2b2415a887488d71e9c178445b80a2001c28b85830bba1e9c32e808f0879116617b82fb102910f60b6861f02d50f3e4c18a0d006221f21abc3571559066645f8aa915b6046c1908a8d0332281a1abc99715610b6e13d88c7114a0b6c45642ef92c2260c4458969064205da0ccc4b70b9505de08d85ca80af001c7dd805681c303840bb816880af001c028843d00ae26fc17f897d151e05f43e78a6f205e0c744608093203636642b28155141221dc088869f04c600c20c0c31304de1da2018c1fb006240ca07cc5170c023f5c19a4057887a001c028817d00ae24ec4d180f9111e024c80d8d9902da262441780d9060e26642e684330cf61fb439d89ab0dae010c7a189a881f3268c0be85a3064626642e684c9086603e44d584eb0b96188c11a87490e8e262436686e30c72107424885170ac2119c393860c81f3266426485cd02fa010c311874b0e8e396c31c867b105e06641798ec702b23aa407c81811312064425489b4833318342c38ea91311015e0be82ff00ae257c0bf831f055606644518093203636640aa89e5066a215c2a3826303f63da20ccc27b05fe05f40fe8a4d0b9a13243508ab51d9a161c53c8ea913c9015e17f817d0332024c80d8d990aca05b405f861f00ae0d5c17784d912ca13ac3e14357833215940be809302da187c02e805f01fe1bc4088901b1b320bfc4d48655082605642898601094e079c2ec8ff50ab207dc2ba83570b72173417189d910a20f3c35243579dce0bfc1ab860d128e208c1e7873c83330bfc1fd815908b2066417789590dd2259222cc3fb0b9a3b0c4ac889d03fa1f542ec86a51c5e29a4383874f037614ec311419982fa3aa41fd82ff08b209ec817889d0332276222cc17d1d520fec4438959128e13242c38e75022236821fdc32107f510f621e8183137d10f600380510bba179c0ac82ff0c0605f42038ad3151e29bc15588c10a3613240fe814f12620b043198313066a21dc07b8263057a19ec244873d0a2e19d420e90331411101e0be8f5d012616c420381bd1bb208647cd440782fa3d742b290a50336030c0df440182fa18ca1eac5bb0b7a135424b438d94e205fc4ad42a1911605fc461423382fe2a420f6ca0b13be08dc4a541b98c4e288a067c321019d053e13b838c800f01440dc8007137a053c5218a8d155212743758e2f03da39f445f41ed82360d3c2f1897a800f01440dc8007029e268c2eb8a79055607b473e88a283db170c25c82ff0bbe178c543895f04f60c7478086930e0642d2003c0510372001c0a78e7d0bbe178c4dc89ab1326223c49d84b9071606ec1ea400780a206e42eb823305fe05f431285a70b5e178c15585c303da09ec150800707e210f445443f185be112c13182b90669001e45c831d000d0a8613d82ff1456226421d84b9063a1a820f6c96512ea07b44a8423380a206e40a7c5d702fa189411985770b5e178c02d814f094908ce0be86250a26145c2bb85af0bc613342528123140205b4741861e800f2a844ba827b000d06e60dc8a8f03722a340dc83f100a205644d1823314f2288454384b909da1e2431e874d0bba1c2c18f895e8467268c17f8a870a36288452685cd099205f42ee895f04f60c7c24d8f0110ae1a4c70b89e50b0e384c1ab88a3022209a40b48dd30d3d06e61198adb07e208cc0dc82ab137e0bfc569851b148a180c53787cf09920a8433d85b710ee2b2c7c28931086e09dc85b42a194de11b421983650e7a1cec38386cd0dae383454c8459036e10dc06c82c1056d06e65378433099217342f689bf05fe291456983650b3a146c30185dd0c5e25f43a9827b205e1ab483c87170e421abc154873b0db61c0c0dc84590b6e1c34235854a84670fc402882a1080226f4155817f12f6290c568836509de05f4119855d086611b474c86c30daa17cc34383f91aa60b04497440180a2290c568836509de05f42ee82330f1635ca1b3c43304ea175476f42db863e061a0c0c31303010a860ac83f105b626e415083671356264c49d843b097213ac1b288f103261b9c37287070dae0dee22d8e0c86cf26ac4c984b909d60d9447885330dce119c38382c71e8a1c32150c3f105b6181402885dd127626e44c98365008605f411989991ae617342198edf1da20a841668d5285b70fc402882db0bba0bfc1bd85a106ce100425c88f11de61b9c31e831f0e0e40344ba8e0d10460d940db8269080e1522200c4ef0b422a844b2878f06ca16b428f81b70e961d1c35f8db12026381c42f856d04d2101c200436789de0bfc1b384b91b963bcc1fdc31f110d0d9e550896506ce22a21bdc2ff1456254425c8818868328ac50a889906421ba216dc5dd0a3a13bc2d082ff02fa08cc1a085cd0992377c4ba851b06ca364426689470b0e183439e873b07f641e416d8d72868313bc4ac8a69063e0d946b9423384660dec1a083790fbe145a28ec951142a0c7c81744cb93ce05fc4a141ab8356) (ReplayFast.packedGroup 6 0xc4d18051000e000c00c80e11332264c11e86e50d9a12cc1558a99019a238474086fd13123a744da4029899e127c328802881c303844d5402982fa0f8c7b580b68007001c02880030bc6177c73e866702fa189400c85710b32240c1558f0505e60c5c7408611094e04ec11b80290e1e234209dc9d914ae214419e8a68822f00641558a15046e2542014c029046e22ac1f88aa280531824466896712c6045c4ae4003800e014400180290032049e3e780cb82fa1dda014c0e1000600640148a4d14423dbc37e8a7905562a141ed89e48053000c0708019005213bc02a805782fa0c547b786fd055618cc0bf846d128e25cc6ac896480ab05f418a82ab0c663b52014c019142a3dbc37e8a2b0556273474e8a388007000c070801900aa00a45288a9314fa1c3c48940299266044c01485670d162aac08d84b315e20ebc1ea86eb1c5e24c43048277029e0b8c0fd887a80ab038400c80550196293453c811b086a2bc402b890e80ab038400c8055120e245c259811b0e321b9436b84eb055623f40bf8e9911a20d942f3892680ab000c070801905ee09dc09385d5028210cc06686090ace055474b805502ee09dc17b885f153a07ec2c28197079604ec146417788da42dc5758f411605055617b8277024e17540a08a2b0ace129c17b82770baa0504066860910be0aac75190b70f1e146c2f38aa08283046c259853c824f09dc17b8567142a295c08d849d0ad21bac42981fb0fb1045e28d814e8227242c5398a5b142e033e17b856880ab218454f8519032e0152065ca0f11f2288c3878a188007038400188c1113a05f444c88a9047a032c4408019062a0aac3e68633110d032e21a811b00af0bdc13b85d509a9000e07080031d02015a014c0291461015e53781fd148a1694304817d00322aac578863d00ae0bcc17b8da702aa192c56540579556046c00c80571fda16f413b83030afe3c144984029948e1c3c47f40039d02038400184a71d2e0c841f18f750052033c15680ca819f12cc77f84c713c23a8c41d40cb8642060408d8a4912023a8c4274029805212cc26389c8805323dc509884506222712001c0e10b460c8400c800305e60bdc17d8da7024e032c06780290f2629e2014c02906b1033e2d183211456046c1d59025046a287420b86e681970c840bb81410236064c27684ae8007057c0c381990006032c08d8a7881970c840fe86f714f1000e2e3817f064210cc06784ef08da147c08b81130e921d1c36686d720ee2a648308e9908ae365414080cb06c6000a0ccc32103fa0d040cc419d819a1c748258a988333286482a89c6830f05dc800818186421dd40678e2f14921d3c48a4177864228440bb8a0e82bf0064155415583da100447a405783da282c4f4877700ad05064808319109d049e093832102fa1f2408d84b30b9623a431984ca824f239c18c883681c3133c0be8019047d028e2da83d480af273c4f9856911e9001e02b8007137900a62758234800f00a47dd800680b3409c5ce403195222694527402980ae001c028802900b2057c0be901b006213640498513090210f2018c9a900820d8405184212036024c0be8d990aca17640aa81110d3e049c198860104c60bcc2a181e71fea07dc1e780310b3614dc3818db11c0e25ea018c977140600c443840a381262b8432a83bd078205f42b2801709c1022e0be8e7308790166003802900a2014e2f384068053015c029815f000e0144014841d00ae0664028817d00a2001c014805700b222fc1908ada80b310842118f5d0fb60cc42f382f30302044445f81fd05c21a9433b80590b4640b202cc1fd0842108c7ae87db066a098c125824d036e022c15b8dd91f5e086417881e9053500a60298057014600a41ab819d00b2046c150838d0b4612cc1778d65046500a6028817d00a2001c02985170df6028c28a84d90bce073438a802907e60e6c0708fc080530144051800700ae145426c80530bce145c0e687150b321c0425383f5030e0f9403380290f0e2b745588a750e1e3c7449a4029878e050411883130a5e3d048138aa91ae235d462a811b00520cec6b283c8828318cc1998f410452409c6788d6302823152014c231045a0c4c2978f41204e31540148d7b1aea34446a180cb03ae1cc20e6c6fb072a29547da900e838f05a47d781b0830f05b40b580e500d1038680780e1002e071a051c05300ae028c0afc97b0f9a0aaa051c05102fa0144003805700a6145c2f3815f1d4e028c6d040fd8c421eb2051c05b02223d4c7dc80a30f0e2b6a051c1d105e622fc0fe82e10d461a24051833505720b0453683f9125d028e17986fb00b60efc13182730d6616640fe82e10d4a19dc707824d036e022c80783950815014e028800700ae17640298423083a028c12a84d90bba0674177827b05b6061c0fe81bb120a143c24081ff01fa034400d8015039a329465f812d010a2db207ec0fd02620bcc7de90051c7107fe00b87e31eaa07343df40a380a205f402b8051000e014c2ee819d0bb2028c0ff86010a86368419888bf05e604440fe82e10d4a1c1c4bd869b15a107fe15c85c5059a1dbc3cb87eb0f0a0bdc225419d9c821f2a051c5091b6d014e028800700ae028c0be85d90bba145425382ef00a60b6a0c3ca8915aa061c552405383fa09ec28a84d90a2e11fc25385830f4e067402983390cba))) (q (ReplayFast.packedGroup 6 0x15ec2bc8eaf1db23fbc2f58f5d06de15042088409011e3f5c1a18f5f065a0b2c713407380e200a402880730116028c02880710052387c039808b071e3abc56d85dd012205f45468aa910ea10ec27582bd01ee3634209841d0d6a281a048c17d1eba0cd43d482c50432145c28a8fc101c213647ce8de907e61c52045ce1f02fa022c80d80c32081022e56d8e1f1502022c4978a81117e168c55482ab12f62a342e48275064610ec275862315f63a52045ce1f02fa3d7407f80b308fe120421e808f0672197419a81e30bb2022c48888d31106246449484eb1c41022e233808b114a222c45688bb113e10ec13a851b0966033407c408b81163b340488a8c811729ec4b48aa514b23d2404540a38386028a07cc5d51c7502ce0be8f5d01f10246302897b15a229b4045c5d5021501ce014808b0bba05645478e1f0bba056455584b9055624c40aa86d100e5022e0288029011605645478e1f02b22aac0be843b055624c44be82bb1d5e09d418284b910ee16241ce8091043a123c088813302d6019c56f408b80a200a40388e1f0c0603fc0598ebf011629e4487895f10ae12e42e782751dca1cec2ec8a871d9a3b8a05cc42d02d1022e07f8e1f0172245c40984b909d610ec2ec81150126406c045833f11e50456493859b09d6234444083230376359469581110d2102e607f817d0b9e02e427587ed087612e42e7811504ea251c4ac841d027603343978516822b173c2c083fd1dca214205cc5cf1c3e180c4b285d915420454143901b0172030c0db89ef0c0209947d2411591523bbc085c1bb0646166c28d827502821c84357869308a60aba059c051005201c407f85ed1c3e180c3178aab151e1ff449887f910ee25f43a884b90876173c2c48ee504ea1cec39a9031012202cc08c81150c6103e62e280f881ff05f47ae830b06620ccc2e2827108fe197a051c17d1eba028a061c17d0aca1bc485240a38d8a024c33c85b1037e09ac6ec83bd04321032039c437153229ba038c0711cfa014401480711dea387c2eb81f500e607d409085e30bae05f475780a30a2e1bc42c640a382fa178c2138a01211610f415e80ff066901ce2f1817d20821bc434c407180e22b6c01480a31db201c4546807100e6049c0398071091a38cc01480a300a202c4521838b0dca1a2421d8193018624bc75f82ab02162b442f3897b05761e7453640c38c0e1774497897b14da17641b38ad0814701c4039802900a2030c56d815b096e129c503817d1d4a0c2475785c101460cca0adca8d0876290c0c988bf064605f4784897a818701c456d8071151a01cc03880c3024f12cc53640c380e610ec03880c30716064c37286cd024e24bc15582010ab9049e45f80cb864617744bd40c3948601c601480711db200a4038807300a2030c5228a8f097223c431e873f0162055440b867b1215030e039807102b605dc06584ed0972181c21d88f103261b9c372863d0e0e1b5c0ac85dd0e7e049c77288d10bb2030c49341279046204c13a812682ef01cc038815b005205dc0dc84b911f2211c772873b0b9e17744a688f904ea181c50785d9086a3b8c50f4177897205dc4248ee511f905de39a86e10e320444712415b80520144058c17d1de101c60148051016205f475283091e123c1c1998071059610f2058c073005202c454784b9148a23c431e893102ab1cfc7728eaf10ed05062d1832304ea3b8c76e40b180e600a40588a211d5e032e48784ed060a215c2c48351149902c621d80cb11e21b9c31e873f09720ebc30381591d5e04ec40980b1110104ee39f84b90c0e3b940ad81278e7e173c74d855f0e2d032e275843b09723abc47e88490b9e3b941fe827503062542058c5890162190a061c36506f502c62da874480e700a40398e1f155101ce014805100e602c473887dd02fa3a941848ed91afe3abc7848f070aea15ec107820d0b821db4199886512d60b2c0c680211f2e0c1c07580c300fa27cc33483ed06a63d2a061cb33170502c6039802900a205f4184856302b1028e058827280e700a40398e1f155501ce01480731c3e3abc301815914f2217c2ee89650146245c27787350e86147c2ec8aa106ce295a051c67b14ad01ce0148e1f1455015649a830110f9014e2d5825c8053000c7dd800780aa26fc02a89a300a2001c00180290b62024c0be856500a6429421e86f1018603fc2898331099e01ca014c051000e000c02a817d1d0a00643028f1701c2022401489ab111e26644c4882f09d60eac24c85a303f201f42c58ae51c1500a60be8e850eca010c014405580063eec001800700aa014202bc3ab0f020bec0514055803204ec02a82ab00ae049c387893080af006415582370966046c3878057121e032c4af40579e2e00641558237091a13ac38c80570dd60ab44688e2f0eea014c4404055827629bc00c82ab02fa3a1408d81411d9a276402a87c5120e0ab429841419b320f8c44e8ec3094e29341908d64827705f47428019027639dc5558a7913de0aac26387cd12ca014c06588a9122e0c8417b819c8277295c2678e7b0c223ffc53784cf1d2e299400c876500520aac48386212161038602d817a8007001c028800301c239f42ef85e3137204ec4c989a3111e24ec2ce8365075e13a421d81bb1c1a1c0c38486e30d821b6c1c583ff08aa129c288413b8cce26aa070c003137e) (q (ReplayFast.packedGroup 6 0x11c4583862b1b6a042c13b80fd0225007e02a80190556015400c807109e6120c0048117003e134407a864f14dd007e23884f30852032c3d98afd003e036a08bc62b00e103f62348b050d9d022e02a808b001236d42f18117132503d632884a28117002402a8071003212d45224071805236d402ac055011624ba02ac05501162a3202ac055001201c407e808b0bbe049407a86e50dae175c08c412580e2175c09282ab0bbe2b444de8ec70bc639f44bd87ab117d04962ef84e31c3e2a941b2808714b1046656882e5055503f60048a4301170154004807100c7175c141405580aa24bc004805500e218a4498405580aa0024099807080ab018c02a800901f901560318055001201c4314808b137a09dc272860509e60d2c26b8a6d16121b3a045c00900e201540318629023200240388125011629b2092c07109ca26f41ae88bf024a185c43a8ea30bce1e2a092c071137a09dc30284f30852281c20a8a07098213cc53684db15fe1b3a08cc00900e2018c3148a4280c7018c547410b933a26b4234828e80c72b6c004807100aa018c30189bf04ee13cc0a98a6f0a361b3a031c00900e2018c53785cf09860bd443b86cd0e76190a031c00900e2015423a85cf098626fc537846908660bd410486cd03221cec13c85b715950156004805500c603f607e807081eb12b41c5408b89ca021c1b28ad080c7022c08580f500e22aa43dc8063071504561c9842e821701c407a85a10c76022c75f8a6d09ca0bd424386c90da61d0c34785dd0c4604a44bd40f59486022e314807080ab2a3c56d800900e2130c02a408785ea1b2c6de40099f760024043808b096a24c206ac2fb03f601f42c58658810f00240458087096a2a3a043c009011612d4004810b01aa0c04043813b011636d407a85c901b62aac256811481eb2abc25680f481ab021c09d808b096a36d4092886510f620d425680d4810f04ec04584f31c3e120c08c84b51cf613f406580db003e10dc5048ae900fa021c5714119811613cc241885910ee181431584e510a620c458281188277022c099c4f31dd5049e17f87d681eb2abc4e080f510f5045621d827702360452092c68b0ee5042e004808b096a002404584f31dd62a3c1f18317090613fc253893101b60bdc57b801e81b713cc3cd8eea81ab10ec26e811b0a62124a065c4bf0982277a00fc6090556053c53740098012022c08580db003e00240458125003218a443a8aa9125e3afc3dc80cb01aa0f9c4de40d58b62006404587b9125e21d41da84f30e26082c362858f06fe035426b8a6d08922b22065c019155224bc45f8a6d00320bd436880cb0ead0496045800909ca00646cc8629125e22fc1ae8eaf1379042e00c80fc81b7007c73d80db0032042c045800909ca181470f831b1d7e2be431489bd14da24bc08cc2770d9d042e00f8e7b01160024272863b1b3218a445f89bd06ba24ba07cc0f308b2238a079c30105ee0c14419401f8032022c00480fd003e022c00480f30c522aa450384ab00c71b9436682f514d9007e00480630032022c27987370222049418d80f9003e03f63148a8c803f007c07940f993521bfc32a406380320024045806301e718a449740638012018c06dca8d001218a404540639b32022c2798737024a044400fc4e50c5226f445f827705150026079808b0012018c547801901fa036c555801f11ca24d40858816803f0064555801f01fa03e44df88770217403408d863d134103e64e1887d01eb09dc0fd811b05c638c44d040db803203f45558adb1262055431e89a102220baa031ca8f00320c6c04580fd15b624c402ac1550da20bd4537401f80aa0c1c1828816801303cc54780191c3e0c6c04584f30012024c2d889a90caa01041c983eb092a007c6ec81bd00c5007e00489a9011613cc00c8e1f063619541c983eb06d2111c1df83830bb2076400f900307be2bb453780a70866036c07c873b0f4500262ee80191c3e111c18d808b09e603d423787ff001203fc08c84f305a20b4c20d86f50215046608c84a10dea3d84197411989e60cdc3ca82bd090a1f92085c48519bd03fe2a8835481eb006408540f380322a3c04580f301ea36642ee80fe822b13544d040ff81fa11d41c180ff137e2aac460897d0faa046c26e8dcc81ff03f44e18ab10236270c3e5871b156103d62ee8db7011603cc6cc810b09e611bc00480f50ffe36841df811501fe1aa41a983b71a023e841b585fb0bf21bd419b80bd080608aa08ac0f30bb23664045810b09e611bc00480f503961ffc08a847707dd04561df8353076e3404112823108060fca085c08b09e63a4206dca750866036a07fc20303461cb2004cadb098a26fc56d8931118200244be40db938624d453a860904ee036a07cc0f9126a242c83c892a81f31b3417a899d0dba299a079cf2301e5036e2ea80da81e7022c31d810b01f203f40798dd50222268437286cd01fe24c2085c63b0616022c07e8aab151e13743958d6a81ff0c1417a8a7481fb130c2568ab081f32a54182891281e72ac4182891a81a703cc0b94087810e034c04440e181c230dc66a813f16fd038643f8143028e2c92045c08b018736d401440b381fa06c2051c85700fa2792048cb7b1fe2333a047c1610819022e0398fbb00e101ce0288071005201cc0be8f0902fa3d74184876d1d4a083c10680210ac6) (ReplayFast.packedGroup 6 0x2e4088853f01b207bc2078259019a0f741e3833300c2039c34b80f101020c2c0168ab70ff605ec000813d0422002c01785f10301020618d8597010214d4270836d085d033619982f3017a0eb40a340b9801201a4027816b0076033428b80ad0172045c0b480e3057e06742f88194819b00242ed8069009e002405c87ad022e059455b81690be203a40718ff3033901a603485170a263f641f08fbd02d501a6004806900ce03340b18f170bb6178407084f5156e0e9c2f48125031103862f08fd909ae02f470f85e908c1033603480a900ce00242f080e100ee013c15c8dd5025a052c00c82c70cd6081c1a584f5026e0bcc21f86210706298c40780cd1241052e0348fbd00ce00242f0814b07c20f8c27a8804829701a40338dd50012178405e8169156e002407487b480d3002402785e900d205ac7e485db0d2d01a600485db00d1051e4d7896d15760c7c10b4069801217a400481471c3e01a20a3c04f0012051c2f08460828f13d405e8fd907c2051c1be402d901605dc000813d0a0a08440c08bda800300043d28247005904560bb87fb156d043e2f8814882171e640a4862b0c5a1f2a070c105009d028605687ee81230ba41028eaa809f00242f081b7009e05f41948091003217a40d18e1f1b9d0246027817d039901b60ad80a119020a9c692404f8012176c15581bd001201b423e8479036e06fc2ed804f01220c5c7ae810b021e142403a818501c1043e0db8009037a06fc036847908fa176c0278091062e042c0878f5d04da0c342f08515099e134c3078017033617a40d68fe50f9e022c08a85f3173a03e619180f8822b021c3108b7c821f05340b585f302a20672085c641206902466d38e151fca1d540a585f3012101b600481b7037a06fc2ed804f0bc2043c28b851300da042c1868f5d0bd201d415587cf1aaa188420f8b9c821700240db81bd037e176c02785170a2601b46d38fe7012218dc0a5406d9e2e14e2027c06d001206dc0de81bf0662224c7ae810b08fa013c28a80e100ea18dc1c0404f836e0cc47ae81bd001201b4085847d08f20bc470f84d90a12129c090811d05ce17a4136826f11260bcc08881bf0bc20aac02783730efe376c0b180a503d2063c010877d06a604543b08058822b25f4498843702a901660ac84f100b2409c43a892f032e345a027c11515b629bc5228877155616241d7804e822b15740ac8a43117e25ec3d08aa88217042c289406d801206dc0de81bf0bc201b423d847908fa3d74828816b04de05442228067033a04540a681c701660a8c2f9898080db178408785170a2601b408b814d0bea3d74828816b038e02cc03a860113020a8c08a859304a63fa40a441bd839a006400485e1037a0cc20e6c0090bc2070e2ed8eea80b3056431080588287066c0b68465080a0e4c0a1410b82fa3d7432885e10a2e043c0858e1f05ce136420e842507ae0f7c136857d0bca16ca085c651021e05f47ae85170bd2224c18d82f104d2088c1178227084a0e4c1cc84d9023e048c2f2810b0a69044e08980bc837f10b43288168836f00242f0833502fa06dc00c832f037b0c342f481a28373067c15540d581aa2aaa0dbc0090bb60cd40be818c822f045c39941b18bc2068a06ac0d51411069e4d584ed1325068e15587b5033f18ac3e7406d87c21ca403684d8833b07c435341998bc2064e15587cf02b2028a0c6c009030f178477541858be60e020c1c13f1751055615d81548303092468d4177830205dc46141818c5618b4463417b90d6189c43441778c5223120b2c4fb09ee1cca0adc0a1054a0a8c63940f58d1a069c63f40918122407407a415597da307c1548c32810f021c61c40f581ea333a067c243019d053e1518c78828f03a40b241438bca0dd20a0cba1027e316a09dc5e90aa904ce615813f16e904b60ee84a4822b04545a640699d5e01a2089c0ad02c6044a095c5290042067c7d6411382261192094c0e902d9049e769855480d305b40b580e700d104960b68eaf00cd04660b5818f09c2118c1a14117822e2cac0968bfa822f04fc0958b44822b0454591812d17e5045609f812b167503e649d83fb12f903ce07c80f3024d044e202811482171e3411c40fd96322f2409f8bb6807300e463540f58ece3012078c04b00920b52067c24717a50336066903707ed032e3d98aba81473d64536408b911e227411b8886810f335c09f8b8080e33e5400b40559e8e2f6200fc3931fa9002600f8055001201c402880031cf21c14791890f13ca3cfc526407180aa00641558055003201c400f80091b6a021c47c8a0f14321c3c4c74087921e3c9c526828f14f101c6045808700e1022e02a800900a206140014087803e0154004808712060c5c3128e7b0aee12947b580a301163bdc510408b89e610a42f684830115028e2398a4c8117028c5d24087803e18ac547401f803e01c60af8054803f01c4238801f00aa006404584e309e6021c2ef8483019e032c48b881b124d033e2388e7b076623ca043c071003e021a065c4ad097e2402043c62b1261007e02a815f00aa007c2ef80710116002406584711b6a138c067828f01e2021a067ca57019e2662078c3651541032e2388db50032138c27986251cf6120c2b884290c222c1c1d98b051b26129c078814f13b1007e02a8019011601c4004801f055613cc00c848309c6)))) (q (q (ReplayFast.packedGroup 6 0xd943f440a189f6334a03fc4dd00fd027613d828a80af12dc02b4097868e2ee2041c09d012e2f2a03fc11b095a198203ec0170a2501ee01e8a3480e313cc014406985fe37340fd900d05c618f47a74065818a0a6202fcf6d052d013e05f8298802f013c00384f300be0002003c01700ca13cc2f4800680cb38640004017809e133c00b806500e2021200bc04f09e6000400b805f80be0c3c70440178002013c18c804f09a601c42798007002e01a403d8435000200642f486fd0116262c41f894913fa0bec041407b89e6001c00c85e9089d01a64ef8985003217a44ed817f1281005e000804f0632005c038804f09a6129c000851708263f841d58f05062a1bf42bf807b0d721adc36686e1204a336c088806908be26d203dc3cd07a20d3403e886c80bb01fc1554017809e019425384cf09a601c4279800700020c6428b8fe1062a005c09c8faf02ce19c4232401780021bf418a84f3000e17a428b8319002e016402e807b014202567d7829c80bb29bc761807f00b901c66da804e80cb0064027405d9336015c429404f8a2e013c02e84f300bf1784014405d8bc639f42ef8e090bae17840fa82e71f760484500843d00be017474183790ab6072c1ee86f320c601940c78ef50ca606d2027c04f00e202542668aa8809f01c40278095099a176c0ac8aaa81431194050816c812b013c26c85db0bd2387c0c9407b8842025485280e300f502a60a08cf281470c24199407180e213cc03985db0bd2064a038c5170146107424684f300e6176c03840a3891a136204cc5c104e5025616482cb0431021604282aa80e300046bf83090bca0ba4756811d00e204840168f4b0aea0edc1cb866c80af046c02b409187861292016cf95005902360c882b48117251c0bf8988810b2aac4b2817f1355020627985d700e501fe4ac87cd133101e61df906c80df0b0414c400b80162e6a035c221031501a6062813880cb13840b540598ee206ca02ac39f0ef5013e2798072806f01340238430806b0b0414b402f81460aaa013c61312f618b44b64023862a3baa004c3130001001666882a71975000600485db009e000419380050c2a008a002c0090bd20014000804f064e368c00485e1000205f40d14005801217a4000804f065605f419380090bc2001408480f105aa097c0f981e503d63b4c33584db09ae057410d81231c3e047c2328259025603cc1ad8026805b04d409080208057033c02a40278216195a002c001015e0024011800501d23c5c0b7400580121784000817d009e0c9c00281a280470024000817d030d001605780908003013c000810d0012008c0348515004e0b0c0028128804f00b40118027037e051418680090bc202dc541862100321f3a013c02d0002013c02c8008804700242f48009009e00040168019005601a4284810d09a601ac013847909e63d042f082b90d2e38a416a8649039e07ac15580231c2241fc03282f3062e0c3479e80b300de00bc0b1808104821794133845d0cfa1a0c01b864d0d8e00d4310807f018209f4743841901922cbc60e8c5b00f20be201acb9d006a4202040c08b0bca114407c8035804616440e28b93042a00d407683870c8d01be066821080d700647de81290d2e0b54044808503d60c5c2ca867f00d501a600485e9005a00040278019024d0196004804f000200b400c802b0665016600c802b06660c5c0339035025215aa016c0090bb6013c000810d001217840c684f3020a00bc01685150a42001416180590702051405b8a830326188470f830b12660192016c0090bd201640008009009e00ac0c68509005e00ec08284790bc2043434b8e2905aa19240f583330326387c18584d900d201bc08e82e7031e0eec0108081012a04bc7b3802d07d902060278009031a04142f083730efa00b61a9802c80d30aac0278009031a041427985e1033a02cc2f78065886e09fa02cc0010012013c015818d005e00ec23c85e10152019c3ed83330616064a017c00107620022015c1ef0275000600485db0002144c28b80b9001200ac0b1806f08ca03741c98405005e378c1ef83d704a100be05c802b02c6000428b8009043600bc06b830d028500be01580b90002058c004851708ca10141c980ad0a2610ac1ef85e5072e00ac00480b902c61194000851700de037428980ad080a0e4c027853f08560f7c70b81430bca02c41ee85e100d214ac016c04f1dda0ae402c8a6f12622b6c43b82891fb900ae02780090bd200ac0f78af302d900ae000802d0012013c2f4869701e2145c27980b90a7e1784034809902da0ccc071840f061a0b5415f8259039e00bc15580650056022a017c211005e043c040402d809e00242f480010a26145c05c816d01c6103c16a81ef03d60ccc0168e1f02420b9c06984d8805717c4046802a81a70f741eb8118811b04f407d81730cc6099a032c0fd189e0f64046826700ca1a045958b590cca034a066c621020d02060998cc8805f2de4617813f199900b600485e90331000600485db001202e400081130691000600085db0011002e629813f19dd0006004804f017214fc2f08069000213d405b8a830c420e9a000c04f001217a405c81110bc20ae40b680d901c60b540f780cd06fa013c00485e10bd205b407182d503de0ccc000830d0345000602780090bd205b407182d503e607ac15c80690bc2) (q (ReplayFast.packedGroup 6 0x224253802b0046203c3db89f9136600d4435879902ad00d62208093043600e40658b428047008c43b403182fa36d4775402b855618ac3da402381aa036a00ac17d00fa0002006c17d004e05740b08031009a096400680e9002a17840008d7f062a176c0854015807a05740008d7f001a03a40b08027009a0964018817d059a1784085817d02ba35fc0b08027009a096400680e9006217843cc82cd002a399c78285710ae6129400f808f0ba6096c04f831d01b5005600680e902c2009c0268259006205740be817900ea00046bf888f002a00f416685e10216399c6dd837701120bec0ef829101bd00560ae8161004e013412c8031000235fc00680e902fa0c542ed85e102150036006800100460584013804d04b200c400a8075000200340be85dd0bc6013c01a4015802a178c0294015801a000400a8023817e0a74193829a802b05f4000800d0bba008c01a400d80c20054072817d00a20584013804d04b200c40ae80011afe178c2ee85e700be00341af806905b2008c01540698f5e32841248bbc801b00040c88091094a36841d283c5077200340d081a500d22794036832109ce263a036c85d014e269c513858b1e721adc6d4406989ca138c0538a3b147e265452389cf109616142cf85450c1207f4322823a80bf017c6d08069114e138c44d406989ca139c44a4061802a00041608061052600f2030c015009a05840138259006201d400085dd0bc605f4037804f862a045200ac161004e013412c803102ba05f40ba817900a601d400080eb002a02fc0278ded062a19ac159404f81d6006c05f804f1b820b247608da71b7606ba029c00102ba02fc0be805102c2009c026803100a637040348fbb12060182034cd7f00a209640cf814880a705746bf817d00a20584013804d00620c5402985d700d2368401b406982ba175c0be908d0751014e02880531f760186846806880a70964085404d82c205740be802702ea05e4026832700c201ec0008313012a02fc075801b053607847b68dfb1bce06bc38880130882014c2a7852b0af60e441cd84a508220ea40364095809a000418a817500c201ec0be81c280f739f42ef85e1012d0186000817d009a177418a85e31dd5013602682b100790136026817502f201ec03086490bb6075203dcf6d00c2025420740619eda3ebc14a8000809b05d40bc804d0c9200f2026c03d02c2009c030844102fa05d404c8001059a0724775403182fa000405682cd069200c400080ad02ba35fc03d82cd05823ebc33785df037100c600080ad059a0b040ae8d7f00f605840be802704b20d240dc85e112063eec846828300623b04517804c815b01ec01e409f8ba625ac26f89528133006478282d480f701ec0004097813e03aa03dc09701320ee40bc81dd02fa057418a84db1f5e01ea04cc15d094a025e1898315064e05840ae817d004e05d404b80990bc6175c3128e7d0ef203ac14d80151bf61a742808ec0813305d404b817d00a20c4c193816102ba009c04c85dd017e03ac14d80150e221a7412c850100be1f1a04cc17d0045025e0be807d8bc20c540e1407581762f5c1218bdc80bf017c27288a080db3554155401f803e1044214406b951e2a343148a7e80d301a451584dd144101a627184df14f1017e45784dd114d00ee23d803a809b34ac6a0824517c9012e30483a28087010c0d34049897201a2003c509000d00f61978331004f00040be80270bc6177477583190652009c01a8da71e0a1fd4035857102c20122013c03d02fa009c00c85d712f625b4314897c804f00f40be8027009625b4155862b12f9012e194890280930ca46d381e91be6098403a403d809605f401e800106520cac14f826900be0c6403e8faf1f8e19ac024404b812e00f4000829f06520cac0268019052e1c44025806c809b02640be803d02060004194832b009a3baa04cce7d01321532036cfaf00d9026619485c10001025e05a800106523b64756809880fb3fdc01ec329065600f203dcfc70f75012607a804880eb3c5c2a6404d9b4e013202ac55d14dd013614c80d1003610e414b404b80960bfc17d8874809720bc18389bc809334a407a8c85054e3542023c2c91c8a0a5a020c3dd002e3d8a01fc5db00a100f614c8000807705f4001403988521ac400340218eda0082003c50d000d00de27981c115561374547402d8aa606a42964003800601f2003c003000d005e00180168043000c016401380061bd2008c00300e9003e001826e801b000c0104005801a0fa4002400d807231b2005c00b010e0a940a740038076010401b840b001e00340088013018e011c00180b900a1000e001803f09c600f201fc0470fa1000e00180470172014400c8049055500f601d8041006e102c3de803d012e011c01f85df0bc602b43c88d2f055235e2001c0010076010401b840b008e012c0018ef500e5012e3fb84f30506175c3c140478172011a024c62b0ffd011e02385e10f05011e03d8049009a122a01bc049008e012c02680b700aa10bc01b8e7b1f1e02cc2934055818202dc06180550a1201ea061c0c10a1e01ea060c0b7000203047b78036818313cc06140b7816e02e60be8f5c816f011c026842f1f761e0a059c041007600047ed8ea480d3046c03440ad8fa202b43de40b199f6060c63140af8c56200a02ac513008e18441098054815b) (ReplayFast.packedGroup 5 0x2c4df4005807a001419a400b935e18a401c4005804e00142f08e7d0bc63eec00486f901160af40558e60800b025419280270012003c0b681691126004422282b70036001427d8fb90015006e4be862900ad0046013800f02da002404a8325017a019c008400f811a02541928027001e224c0b1806d09ea02f400d8001008e17b42ee86011f5e0e8414d83d30082009428284fb01610096019808f010e02a40588b5d1982303c0e983890546020c012408f89ee18840508cbd054625f2036c0910de1003e0048095004e05ac0078101017a019e04784f8801f023404880bf001e009c0b5802700ce01b4098400f84d2003c00480f6812b023402840918bba011a047c093057900460088601008d02362ed8046811717842f182bd087902265378f0f00450206166808080d313cc03480728033146400c40858bd201ca040c3090079016e73e85e11f76175c2f1817d0006016c84586f1059e3cb203ecef5000101ee16083130079005e3148017137d017e02286291181001e003805e80ab001c02a402f800e00ba03ac007010101ce003807280df001c39b406d800e19aa035c007157101660038a8c80af001c4bd404f800e2b22025c0071485011600388be8087001c56d4039800e26f201ac007155100c60038ad08057001c5034029800e21d2011c00714d900760038192803719cc67785051af9006621985d10095005e3148063002e130c279860b12fa0c74141801905e6176c035852314dd00663148063002e000426184f30c161f844be831d04f61ff43fc82830c5a07f417f82dd0d4a38bc33b87070e8216dc2ec81530b3e06ec00c82df08961dac71c824f0a86076c1c280ef0136011200cc69b0e0636c475840178bba0a0a003c039005600047ba8007002e13cc6da8030800f008c7ba850b000e3a0418c806f00da13cc00c815f1b6a3c1418a80290ae215cc3198f810036117430e804f0812022c02b80428037142c00d8f6b0039006e279802908f2142c31980750db23ec401a801b009e01640ef4075a06a1eb2037cdb509e600047ba84cf005200642f4808480db369c18a800080d317a402940619e0e028c16480a50761017e7888ada80a7178470f805f08f6014a02fc0150005014e00087650325013e1558851105e08dc411404d859a011e775803982be02bc01140359f723ebc0b38047014900c600a8028804700ac0118f1710ed008e011802b1b6a00644df82fb0f9e29bc00083150dfa0b0414b808d1595008e011802b84ae0002011ca091ede000200ac17d002a176c2f48e1f036100562ed85e1002a05f4013817902e200c477580011ede3dd42f483191e0a))) (q (q (ReplayFast.packedGroup 4 0x87c50480770772163c83183ed0742004a006c0030b9a001c25e85030e760b5c21984f30c0625f43e7827b1dc60bb2003c00d001e000c02d800100e6021403485db00223ab41848d7f1d160ba401085e5022207dc2bc800715562b4c43b88c10a36167c2c485bf06e22824522836d0e2900462ed805b0039003e01f8348801b1324001400782b2000e001800f0085000e001800d0c360232001c0030bd20032001c00d00760aac0078007001a05f4001847908fa003400a80610001003e2f0800d801e0034039400f801a13cc007809100ad003600785e300ad00161608073056e13cc0068004801f0044021807d001d00460078059002200d400c806b0036011419187570c7a0004256875f1afd006e0078ed90001006630d84f300e5004670f800f80b20a7c01c800f0086001c18f82ab002200ac00c806b09ca1f4c01a801b009601bc1df8111013a011404985b100f2007c3b1843c803700ac000851f0e961aec35f8da90aae00a401881ab009e12ec0114019853e003c0038075055500460078073053e003c00382ab008600e402c84e5004611a4008804b003600643518749217a1d740148d990089006e279800f053e001c1558001009a013c2c780ff005a004e009800480230c7c28f87490dae1bbc2ec8030801f0a7c2eb802e8017) (ReplayFast.packedGroup 3 0x17a44ac4007800e00460028a56801f00140444007800a001c00785e30111003e279800d80b601ca003c0011ce201c44b680030c5a18a415585d712f90016001800700c6000c00386290002000c00384bd0b9a001475689bf05fe003439d860d002e017c29284c4801b003c54780050626000c00682cd000e12f42e686cd00ca2242007c5db001b0014756807b0f9d00160028a8f000e13cc046400590ee001c001844d000a26fc7388d7f006e2aac088830709610016003844d000621dc2c484bd09e6173417e81fb0a061cf439d87350cea1b343708891088603141a2807f155600341608005053607846f981911b5e)) (q (ReplayFast.packedGroup 2 0xec02a4001800200142f0808880030004001806300a100060038051091a00dc00186290506001c000804d0102002c0248877001200f2003c00f000e0a7c00280130022016c02e4013801e000c002828314bd004670f8010801f003c00285d700ea0222007c00514ae001c2f0829f00a6003a003c007000a) (ReplayFast.packedGroup 0 0x109e60034000800500b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23444 : (runProg 6 (evenMask 217) (s23444,get4 s23444 0) p23444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h56 h64 h78 h79 h95 h96 h106 h111 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23444 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),(R (R Z5698 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2003,Z7066,Z2003,Z2003⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z264,(R (R Z5204 u56 56) u120 120),Z264,Z264⟩,⟨(R u57 Z1253 57),Z5800,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2287,(R Z7248 u95 95),Z2287,Z2287⟩,Z3550⟩,⟨⟨(R u68 Z581 68),(R Z5374 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1517 14),(R Z6661 u111 111),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u64 Z2471 64),Z7491,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3784⟩,⟨⟨Z811,Z5507,Z811,Z811⟩,⟨(R u4 Z1825 4),(R Z6836 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),(R (R Z7791 u95 95) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5095,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R (R Z5721 u56 56) u120 120),Z1103,Z1103⟩,⟨Z2061,Z7097,Z2061,Z2061⟩,(R u64 Z3221 64)⟩,⟨⟨(R u4 Z347 4),Z5277,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1342,(R (R Z5828 u56 56) u120 120),Z1342,Z1342⟩,⟨(R (R Z2345 u111 111) u125 125),Z7320,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3591⟩,⟨⟨(R u79 Z639 79),Z5402,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1568,Z6734,Z1568,Z1568⟩,⟨Z2560,Z7578,Z2560,Z2560⟩,Z3835⟩,⟨⟨Z895,Z5552,Z895,Z895⟩,⟨(R u68 Z1863 68),(R Z6860 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2820 53),Z4398⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5136,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R (R Z5747 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2151,Z7131,Z2151,Z2151⟩,Z3341⟩,⟨⟨(R u65 Z418 65),(R (R Z5309 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1421 96),(R (R Z5853 u56 56) u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u14 Z2363 14),(R Z7420 u111 111),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3686⟩,⟨⟨(R u14 Z664 14),(R Z5444 u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1698 65),(R Z6770 u95 95),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2662 u113 113),(R (R Z7657 u95 95) u111 111),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3879⟩,⟨⟨Z958,Z5585,Z958,Z958⟩,⟨(R u117 Z1913 117),Z6932,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R u57 Z2929 57) u59 59),(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5169,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1181 u95 95),(R Z5772 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u123 Z2225 123),Z7163,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3471⟩,⟨⟨(R u79 Z525 79),(R (R Z5336 u56 56) u120 120),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1471,Z5989,Z1471,Z1471⟩,⟨Z2404,Z7449,Z2404,Z2404⟩,Z3733⟩,⟨⟨(R u79 Z736 79),Z5479,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1765,Z6796,Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R (R Z7738 u95 95) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z4154⟩,⟨⟨(R u68 Z999 68),Z5672,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,Z6986,Z1965,Z1965⟩,(R u123 (R u121 Z3037 121) 123),(R (R Z4678 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5072,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R (R Z5704 u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2024 u111 111),(R Z7073 u95 95),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z280 u78 78),Z5219,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1310,Z5809,Z1310,Z1310⟩,⟨(R Z2292 u106 106),(R Z7280 u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3566⟩,⟨⟨(R u68 Z589 68),(R Z5379 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1527 96),(R Z6689 u111 111),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2491,(R Z7522 u95 95),Z2491,Z2491⟩,Z3791⟩,⟨⟨(R u65 Z840 65),(R (R Z5528 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),Z6842,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),(R Z7805 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4322⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5105 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,Z5725,Z1114,Z1114⟩,⟨(R Z2077 u120 120),(R Z7109 u95 95),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u68 Z361 68),(R (R Z5288 u56 56) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,(R (R Z5833 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2349,Z7358,Z2349,Z2349⟩,Z3596⟩,⟨⟨(R Z650 u78 78),Z5410,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1646 96),(R Z6739 u95 95),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2585,(R Z7601 u95 95),Z2585,Z2585⟩,Z3841⟩,⟨⟨Z905,Z5559,Z905,Z905⟩,⟨(R u53 Z1877 53),(R Z6875 u111 111),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2844 117),(R (R Z4408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5144 u56 56) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R Z5753 u106 106),Z1146,Z1146⟩,⟨Z2161,Z7135,Z2161,Z2161⟩,Z3355⟩,⟨⟨(R u14 Z452 14),Z5315,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u96 Z1431 96),(R (R Z5858 u56 56) u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u14 Z2367 14),Z7429,(R u14 Z2367 14),(R u14 Z2367 14)⟩,Z3707⟩,⟨⟨(R u14 Z668 14),Z5451,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1718,(R Z6776 u111 111),Z1718,Z1718⟩,⟨Z2681,Z7689,Z2681,Z2681⟩,Z3883⟩,⟨⟨Z967,Z5655,Z967,Z967⟩,⟨Z1931,Z6941,Z1931,Z1931⟩,(R u57 Z2950 57),(R (R (R Z4575 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5176,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1210 96),(R (R (R Z5779 u56 56) u106 106) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2243,Z7189,Z2243,Z2243⟩,Z3491⟩,⟨⟨(R u79 Z538 79),Z5354,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),Z6149,(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩,⟨Z2412,(R Z7455 u95 95),Z2412,Z2412⟩,Z3739⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z5486,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1789,Z6808,Z1789,Z1789⟩,⟨(R u53 Z2731 53),(R Z7760 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z4178⟩,⟨⟨(R u68 Z1008 68),Z5679,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1971,Z7010,Z1971,Z1971⟩,(R u123 (R u121 Z3041 121) 123),(R (R Z4696 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5081,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R Z5709 u106 106),Z1076,Z1076⟩,⟨(R Z2029 u111 111),Z7080,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u79 Z322 79),Z5232,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1328,Z5814,Z1328,Z1328⟩,⟨Z2316,Z7297,Z2316,Z2316⟩,Z3572⟩,⟨⟨Z599,Z5388,Z599,Z599⟩,⟨Z1535,Z6719,Z1535,Z1535⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z7537 u95 95),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3801⟩,⟨⟨Z864,Z5534,Z864,Z864⟩,⟨(R u68 Z1848 68),Z6846,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2786 117),(R Z7827 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5112,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,Z5731,Z1119,Z1119⟩,⟨(R Z2082 u120 120),Z7118,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3317⟩,⟨⟨(R u68 Z372 68),(R (R Z5294 u56 56) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1375,Z5837,Z1375,Z1375⟩,⟨Z2354,(R Z7392 u111 111),Z2354,Z2354⟩,Z3641⟩,⟨⟨(R u14 Z656 14),(R (R Z5414 u56 56) u120 120),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6746,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7620 u111 111),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3866⟩,⟨⟨Z914,Z5570,Z914,Z914⟩,⟨(R u53 Z1888 53),Z6889,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2848 117),Z4490⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5153 u56 56) u106 106) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,(R Z5760 u106 106),Z1158,Z1158⟩,⟨Z2198,(R Z7141 u95 95),Z2198,Z2198⟩,Z3382⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5323 u56 56) u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1438 96),(R (R Z5864 u56 56) u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2382,(R Z7435 u95 95),Z2382,Z2382⟩,Z3713⟩,⟨⟨(R u14 Z672 14),(R (R Z5460 u56 56) u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1735,Z6782,Z1735,Z1735⟩,⟨Z2706,(R Z7701 u95 95),Z2706,Z2706⟩,Z3887⟩,⟨⟨(R u4 Z973 4),(R Z5663 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1948,Z6953,Z1948,Z1948⟩,(R u57 Z2954 57),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5185,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1222 96),(R Z5786 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2248,(R Z7206 u95 95),Z2248,Z2248⟩,Z3527⟩,⟨⟨(R u4 Z555 4),Z5358,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z6493,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,⟨(R Z2423 u15 15),(R Z7459 u95 95),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3754⟩,⟨⟨Z758,Z5493,Z758,Z758⟩,⟨Z1805,(R Z6820 u95 95),Z1805,Z1805⟩,⟨(R u117 Z2737 117),(R Z7774 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z4254⟩,⟨⟨(R u68 Z1015 68),Z5685,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1975,Z7053,Z1975,Z1975⟩,(R u64 Z3069 64),(R (R Z4713 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5088,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,Z5717,Z1093,Z1093⟩,⟨(R Z2056 u56 56),Z7090,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u4 Z339 4),(R (R Z5264 u56 56) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1337 u89 89) u122 122),Z5821,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2321,(R Z7304 u111 111),Z2321,Z2321⟩,Z3579⟩,⟨⟨(R u14 Z608 14),Z5395,(R u14 Z608 14),(R u14 Z608 14)⟩,⟨Z1544,Z6726,Z1544,Z1544⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7568,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3809⟩,⟨⟨Z887,(R (R (R Z5547 u56 56) u106 106) u120 120),Z887,Z887⟩,⟨(R u68 Z1857 68),(R Z6852 u95 95),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,(R Z7846 u111 111),Z2806,Z2806⟩,Z4374⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5129,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1125,(R (R Z5739 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u57 Z2093 57),(R Z7125 u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3331⟩,⟨⟨(R u68 Z379 68),(R (R Z5303 u56 56) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,(R (R Z5848 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u14 Z2358 14),Z7412,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3674⟩,⟨⟨(R u14 Z660 14),Z5424,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1659,Z6765,Z1659,Z1659⟩,⟨(R Z2635 u59 59),Z7646,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3875⟩,⟨⟨Z926,(R (R Z5577 u56 56) u120 120),Z926,Z926⟩,⟨(R u117 Z1905 117),(R Z6914 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2918 57),Z4506⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5162,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1176 u95 95),(R Z5766 u106 106),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2213 u59 59),Z7148,(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3451⟩,⟨⟨Z493,(R Z5330 u106 106),Z493,Z493⟩,⟨Z1450,(R (R Z5870 u56 56) u120 120),Z1450,Z1450⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7444 u95 95),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3721⟩,⟨⟨(R u14 Z677 14),(R (R (R Z5469 u56 56) u106 106) u120 120),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1761,Z6788,Z1761,Z1761⟩,⟨(R Z2715 u120 120),(R Z7730 u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z4130⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5668 u56 56) u106 106) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z6972,Z1954,Z1954⟩,(R u123 (R u121 Z3027 121) 123),(R (R Z4635 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z237 14),Z5190,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u57 Z1245 57),(R (R Z5792 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2273,(R Z7224 u111 111),Z2273,Z2273⟩,Z3543⟩,⟨⟨(R u4 Z563 4),Z5364,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,(R Z6557 u111 111),Z1507,Z1507⟩,⟨(R u64 Z2462 64),Z7479,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3776⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5503 u56 56) u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1816,Z6827,Z1816,Z1816⟩,⟨(R u117 Z2745 117),(R (R Z7784 u95 95) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4282⟩,⟨⟨(R u53 Z1027 53),Z5692,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,(R Z7059 u95 95),Z1984,Z1984⟩,(R u123 Z3086 123),(R (R Z4717 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5058,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),Z5700,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2009,Z7069,Z2009,Z2009⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z275 u78 78),Z5206,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1288,Z5801,Z1288,Z1288⟩,⟨(R Z2289 u106 106),(R Z7254 u111 111),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3551⟩,⟨⟨(R u68 Z583 68),(R Z5375 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1518,Z6673,Z1518,Z1518⟩,⟨Z2472,Z7502,Z2472,Z2472⟩,Z3786⟩,⟨⟨(R u1 Z814 1),Z5508,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),(R Z6839 u95 95),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),Z7797,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5098 u56 56) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1104,Z5722,Z1104,Z1104⟩,⟨Z2065,(R Z7098 u95 95),Z2065,Z2065⟩,(R Z3237 u59 59)⟩,⟨⟨(R u4 Z351 4),(R (R Z5281 u56 56) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,Z5829,Z1346,Z1346⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7323 u95 95),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3593⟩,⟨⟨(R u79 Z640 79),(R (R Z5404 u56 56) u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1571,Z6735,Z1571,Z1571⟩,⟨Z2576,Z7584,Z2576,Z2576⟩,Z3837⟩,⟨⟨Z897,(R (R Z5555 u56 56) u120 120),Z897,Z897⟩,⟨(R u68 Z1864 68),Z6867,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2821 53),(R (R Z4405 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5137,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1134,(R (R Z5748 u56 56) u120 120),Z1134,Z1134⟩,⟨Z2157,Z7132,Z2157,Z2157⟩,Z3351⟩,⟨⟨(R u65 Z424 65),Z5310,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1425 96),Z5855,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u14 Z2364 14),Z7421,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3689⟩,⟨⟨(R u14 Z665 14),Z5445,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6773,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2666,(R Z7658 u95 95),Z2666,Z2666⟩,Z3880⟩,⟨⟨Z961,Z5586,Z961,Z961⟩,⟨(R u117 Z1914 117),Z6933,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2947 57),(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5170,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z5773 u106 106),Z1182,Z1182⟩,⟨(R u123 Z2235 123),(R Z7164 u111 111),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3472⟩,⟨⟨(R u79 Z526 79),Z5338,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1472,Z6009,Z1472,Z1472⟩,⟨Z2406,(R Z7450 u111 111),Z2406,Z2406⟩,Z3735⟩,⟨⟨(R u79 Z742 79),Z5483,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1776,Z6800,Z1776,Z1776⟩,⟨(R u53 Z2725 53),(R Z7739 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4158⟩,⟨⟨(R u68 Z1002 68),Z5673,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,(R Z7001 u95 95),Z1966,Z1966⟩,(R u123 (R u121 Z3038 121) 123),Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5074,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),Z5706,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2025 u111 111),Z7077,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3158⟩,⟨⟨Z281,Z5220,Z281,Z281⟩,⟨Z1311,(R (R Z5811 u56 56) u120 120),Z1311,Z1311⟩,⟨(R Z2294 u106 106),(R Z7287 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3568⟩,⟨⟨(R u68 Z590 68),(R Z5381 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1528 96),Z6716,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2493,Z7523,Z2493,Z2493⟩,Z3792⟩,⟨⟨(R u65 Z843 65),Z5529,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),Z6843,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),Z7810,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4338⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5107,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1115,(R (R Z5728 u56 56) u120 120),Z1115,Z1115⟩,⟨(R Z2079 u120 120),Z7113,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u68 Z366 68),Z5289,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1363 u59 59),(R (R Z5834 u56 56) u120 120),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2350,(R Z7359 u111 111),Z2350,Z2350⟩,Z3613⟩,⟨⟨(R u14 Z653 14),Z5411,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1649 96),Z6743,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z7602 u95 95) u111 111),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3854⟩,⟨⟨Z908,(R (R Z5562 u56 56) u120 120),Z908,Z908⟩,⟨(R u53 Z1879 53),(R Z6878 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2845 117),Z4410⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5147,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,(R Z5754 u106 106),Z1151,Z1151⟩,⟨Z2162,(R Z7137 u95 95),Z2162,Z2162⟩,Z3357⟩,⟨⟨(R u14 Z453 14),(R Z5317 u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u96 Z1432 96),(R (R Z5859 u56 56) u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u14 Z2368 14),(R Z7431 u111 111),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3708⟩,⟨⟨(R u14 Z669 14),Z5453,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1723,Z6777,Z1723,Z1723⟩,⟨(R Z2692 u56 56),(R Z7694 u111 111),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3884⟩,⟨⟨Z968,Z5656,Z968,Z968⟩,⟨Z1937,(R Z6943 u111 111),Z1937,Z1937⟩,(R u57 Z2951 57),(R Z4578 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5177,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z5783 u56 56) u106 106) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2244,Z7191,Z2244,Z2244⟩,Z3495⟩,⟨⟨Z543,Z5355,Z543,Z543⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z6153,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨Z2413,(R Z7456 u95 95),Z2413,Z2413⟩,Z3741⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z5487,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1792,(R Z6809 u95 95),Z1792,Z1792⟩,⟨(R u53 Z2732 53),(R Z7763 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z4182⟩,⟨⟨(R u68 Z1010 68),Z5680,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1972,(R Z7013 u111 111),Z1972,Z1972⟩,(R u123 Z3050 123),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5084 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1087,(R Z5711 u106 106),Z1087,Z1087⟩,⟨Z2030,Z7085,Z2030,Z2030⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u79 Z327 79),(R (R Z5254 u56 56) u120 120),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1331,Z5815,Z1331,Z1331⟩,⟨Z2318,(R Z7298 u95 95),Z2318,Z2318⟩,Z3574⟩,⟨⟨(R u14 Z605 14),Z5389,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u96 Z1537 96),Z6721,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7550,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3805⟩,⟨⟨Z871,(R (R Z5538 u56 56) u120 120),Z871,Z871⟩,⟨(R u68 Z1851 68),(R Z6848 u95 95),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),(R Z7834 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4358⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5113,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1120,(R (R Z5734 u56 56) u120 120),Z1120,Z1120⟩,⟨(R u57 Z2086 57),(R Z7119 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3319⟩,⟨⟨(R u68 Z373 68),Z5296,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u123 Z1377 123),(R (R Z5839 u56 56) u120 120),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨(R u14 Z2355 14),Z7401,(R u14 Z2355 14),(R u14 Z2355 14)⟩,Z3644⟩,⟨⟨(R u14 Z657 14),Z5416,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6754,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z7643 u95 95),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3868⟩,⟨⟨Z915,Z5571,Z915,Z915⟩,⟨(R u53 Z1891 53),(R Z6892 u95 95),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R Z2857 u120 120),Z4494⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5154 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R Z5761 u106 106),Z1161,Z1161⟩,⟨Z2207,(R (R Z7142 u95 95) u111 111),Z2207,Z2207⟩,Z3422⟩,⟨⟨(R Z490 u106 106),Z5325,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1439 96),(R (R Z5865 u56 56) u120 120),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2388,Z7439,Z2388,Z2388⟩,Z3715⟩,⟨⟨(R u14 Z674 14),Z5463,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1744,Z6783,Z1744,Z1744⟩,⟨Z2707,(R Z7715 u111 111),Z2707,Z2707⟩,Z3889⟩,⟨⟨(R u4 Z978 4),(R Z5664 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1949,Z6961,Z1949,Z1949⟩,(R u57 Z2955 57),Z4626⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5187 u56 56) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1231 u120 120),(R Z5787 u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2254,Z7217,Z2254,Z2254⟩,Z3530⟩,⟨⟨(R u4 Z557 4),(R (R Z5359 u56 56) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1500,Z6517,Z1500,Z1500⟩,⟨Z2454,(R Z7465 u111 111),Z2454,Z2454⟩,Z3756⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5495 u56 56) u120 120),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1808,Z6823,Z1808,Z1808⟩,⟨(R u117 Z2740 117),(R (R Z7779 u95 95) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z4258⟩,⟨⟨(R u68 Z1016 68),Z5686,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1976,Z7055,Z1976,Z1976⟩,(R u64 Z3070 64),(R (R Z4714 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5090,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,Z5718,Z1098,Z1098⟩,⟨Z2057,Z7091,Z2057,Z2057⟩,Z3211⟩,⟨⟨(R u4 Z340 4),Z5267,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1338 u89 89) u122 122),Z5822,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2330,Z7305,Z2330,Z2330⟩,Z3585⟩,⟨⟨(R u14 Z609 14),Z5396,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1551 u78 78),(R Z6728 u111 111),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7573,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3823⟩,⟨⟨Z888,(R Z5548 u106 106),Z888,Z888⟩,⟨(R u68 Z1859 68),(R (R Z6853 u95 95) u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),(R Z7849 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5130,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1126,Z5742,Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R Z7128 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3333⟩,⟨⟨(R u1 Z389 1),Z5305,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1398,(R (R Z5849 u56 56) u120 120),Z1398,Z1398⟩,⟨Z2359,(R Z7414 u95 95),Z2359,Z2359⟩,Z3675⟩,⟨⟨(R u14 Z661 14),(R (R Z5427 u56 56) u120 120),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u1 Z1663 1),Z6766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2639 u59 59),Z7647,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3876⟩,⟨⟨Z935,(R (R Z5581 u56 56) u120 120),Z935,Z935⟩,⟨(R u117 Z1907 117),Z6919,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2926 57),(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5163,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1177 u95 95),(R Z5767 u106 106),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2215 u59 59),(R Z7149 u111 111),(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3456⟩,⟨⟨(R Z514 u15 15),Z5332,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1458,(R (R Z5871 u56 56) u120 120),Z1458,Z1458⟩,⟨(R (R Z2400 u78 78) u106 106),Z7445,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3722⟩,⟨⟨(R u14 Z678 14),(R Z5471 u106 106),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R Z1762 u106 106),Z6789,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2717 u120 120),(R Z7733 u95 95),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z4134⟩,⟨⟨(R u4 Z987 4),(R Z5669 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1959,Z6977,Z1959,Z1959⟩,(R u123 (R u121 Z3028 121) 123),Z4638⟩⟩,⟨⟨⟨(R u14 Z243 14),Z5191,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u57 Z1248 57),Z5794,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2274,Z7228,Z2274,Z2274⟩,Z3545⟩,⟨⟨(R u4 Z564 4),Z5366,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u14 Z1508 14),(R (R Z6589 u95 95) u111 111),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u64 Z2464 64),(R Z7480 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3778⟩,⟨⟨(R u79 Z793 79),(R (R Z5504 u56 56) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,Z6829,Z1817,Z1817⟩,⟨(R u117 Z2751 117),(R Z7785 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4290⟩,⟨⟨(R u53 Z1032 53),(R (R Z5694 u56 56) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,Z7063,Z1986,Z1986⟩,(R u123 Z3087 123),(R (R Z4718 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5059,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),(R (R Z5702 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2010,Z7071,Z2010,Z2010⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z276 u78 78),Z5215,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1302,(R (R Z5803 u56 56) u120 120),Z1302,Z1302⟩,⟨(R Z2290 u106 106),(R Z7261 u95 95),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3563⟩,⟨⟨(R u68 Z586 68),(R Z5376 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1519 14),(R Z6677 u111 111),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u64 Z2473 64),(R Z7509 u111 111),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3787⟩,⟨⟨(R u1 Z819 1),(R Z5522 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1828 4),Z6840,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),(R Z7800 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4308⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5101,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1107,Z5723,Z1107,Z1107⟩,⟨Z2067,Z7103,Z2067,Z2067⟩,(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128)⟩,⟨⟨(R u4 Z352 4),Z5283,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,Z5830,Z1347,Z1347⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z7328,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3594⟩,⟨⟨(R u79 Z641 79),Z5407,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1643 96),Z6737,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2581,(R Z7588 u95 95),Z2581,Z2581⟩,Z3839⟩,⟨⟨Z899,Z5557,Z899,Z899⟩,⟨Z1871,Z6869,Z1871,Z1871⟩,(R u53 Z2822 53),(R (R Z4406 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5138 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R (R Z5749 u56 56) u120 120),Z1135,Z1135⟩,⟨Z2158,Z7133,Z2158,Z2158⟩,Z3352⟩,⟨⟨Z440,Z5311,Z440,Z440⟩,⟨(R u96 Z1426 96),Z5856,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2365,(R Z7425 u95 95),Z2365,Z2365⟩,Z3691⟩,⟨⟨(R u14 Z666 14),Z5448,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1712,Z6774,Z1712,Z1712⟩,⟨Z2668,(R Z7675 u111 111),Z2668,Z2668⟩,Z3881⟩,⟨⟨Z964,(R Z5653 u106 106),Z964,Z964⟩,⟨(R u117 Z1917 117),Z6934,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2948 57),(R (R (R Z4573 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5171,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1183,(R (R (R Z5775 u56 56) u106 106) u120 120),Z1183,Z1183⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z7167 u111 111),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3473⟩,⟨⟨(R u79 Z531 79),Z5339,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1473,(R Z6017 u111 111),Z1473,Z1473⟩,⟨Z2407,Z7451,Z2407,Z2407⟩,Z3737⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R Z5484 u56 56) u120 120),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1782,Z6802,Z1782,Z1782⟩,⟨(R u53 Z2728 53),Z7754,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z4166⟩,⟨⟨(R u68 Z1004 68),(R (R Z5676 u56 56) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,(R (R Z7006 u95 95) u111 111),Z1968,Z1968⟩,(R u123 (R u121 Z3039 121) 123),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5076,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),Z5707,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2027 u111 111),Z7078,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3183⟩,⟨⟨(R Z302 u15 15),Z5228,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1313,(R (R Z5812 u56 56) u120 120),Z1313,Z1313⟩,⟨Z2295,Z7294,Z2295,Z2295⟩,Z3569⟩,⟨⟨(R u68 Z592 68),Z5383,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1530 96),Z6717,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2495,Z7525,Z2495,Z2495⟩,Z3795⟩,⟨⟨(R u65 Z849 65),Z5531,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),Z6844,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2784 117),(R Z7812 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4346⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5108,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,Z5729,Z1116,Z1116⟩,⟨(R Z2080 u120 120),(R Z7115 u111 111),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u68 Z367 68),Z5290,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1364 u59 59),Z5835,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u14 Z2352 14),(R Z7366 u95 95),(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3620⟩,⟨⟨(R u14 Z654 14),(R (R Z5412 u56 56) u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6744,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7612,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3861⟩,⟨⟨Z911,Z5565,Z911,Z911⟩,⟨(R u53 Z1881 53),Z6879,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u117 Z2846 117),Z4414⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5148 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,(R (R (R Z5757 u56 56) u106 106) u120 120),Z1153,Z1153⟩,⟨Z2189,(R Z7139 u95 95),Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u14 Z459 14),Z5319,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u96 Z1433 96),Z5862,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2376,Z7432,Z2376,Z2376⟩,Z3710⟩,⟨⟨(R u14 Z670 14),Z5455,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1729,Z6780,Z1729,Z1729⟩,⟨Z2694,Z7695,Z2694,Z2694⟩,Z3885⟩,⟨⟨Z969,(R (R Z5659 u56 56) u120 120),Z969,Z969⟩,⟨Z1945,Z6944,Z1945,Z1945⟩,(R u57 Z2952 57),Z4598⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5179 u56 56) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1216 96),(R (R (R Z5784 u56 56) u106 106) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2245,(R Z7193 u95 95),Z2245,Z2245⟩,Z3496⟩,⟨⟨(R u4 Z551 4),Z5356,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6253,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2415,(R Z7457 u95 95),Z2415,Z2415⟩,Z3750⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),(R (R Z5490 u56 56) u120 120),(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨Z1802,Z6814,Z1802,Z1802⟩,⟨(R u53 Z2735 53),(R Z7766 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4238 u56 56) u120 120)⟩,⟨⟨(R u68 Z1012 68),Z5681,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1973,Z7042,Z1973,Z1973⟩,Z3052,(R (R Z4709 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5086,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R (R (R Z5713 u56 56) u106 106) u120 120),Z1088,Z1088⟩,⟨Z2032,(R Z7086 u95 95),Z2032,Z2032⟩,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z330,Z5259,Z330,Z330⟩,⟨(R Z1335 u89 89),Z5816,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2319,Z7302,Z2319,Z2319⟩,Z3575⟩,⟨⟨(R u14 Z606 14),Z5391,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u96 Z1539 96),(R Z6722 u95 95),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z7561 u111 111),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3806⟩,⟨⟨Z873,Z5541,Z873,Z873⟩,⟨(R u68 Z1853 68),(R Z6850 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),(R Z7837 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4362⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5114,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1123,Z5736,Z1123,Z1123⟩,⟨(R u57 Z2089 57),Z7120,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323⟩,⟨⟨(R u68 Z377 68),Z5297,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u123 Z1387 123),(R (R Z5843 u56 56) u120 120),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2356,(R Z7402 u95 95),Z2356,Z2356⟩,Z3647⟩,⟨⟨(R u14 Z658 14),Z5417,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z6755 u95 95),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2623,Z7644,Z2623,Z2623⟩,Z3873⟩,⟨⟨Z916,(R (R Z5573 u56 56) u120 120),Z916,Z916⟩,⟨(R u117 Z1900 117),Z6895,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2916 57),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5156 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,(R Z5762 u106 106),Z1165,Z1165⟩,⟨(R Z2210 u59 59),(R Z7143 u95 95),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3427⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5326,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1444,Z5868,Z1444,Z1444⟩,⟨(R (R Z2396 u78 78) u106 106),Z7440,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3718⟩,⟨⟨(R u14 Z675 14),(R Z5466 u106 106),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1750,(R Z6784 u95 95),Z1750,Z1750⟩,⟨(R Z2713 u120 120),(R Z7724 u111 111),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4122⟩,⟨⟨(R u4 Z980 4),(R Z5665 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1950,Z6966,Z1950,Z1950⟩,(R u57 Z2956 57),(R (R Z4633 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5188 u56 56) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),(R Z5788 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2266,Z7220,Z2266,Z2266⟩,Z3531⟩,⟨⟨(R u4 Z560 4),Z5362,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1505,Z6519,Z1505,Z1505⟩,⟨(R u64 Z2457 64),Z7474,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3763⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5499 u56 56) u120 120),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1814,Z6824,Z1814,Z1814⟩,⟨(R u117 Z2741 117),(R Z7780 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z4266⟩,⟨⟨Z1018,(R (R Z5689 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1977,Z7057,Z1977,Z1977⟩,(R u64 Z3071 64),(R (R Z4715 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5092 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,Z5719,Z1100,Z1100⟩,⟨Z2058,(R Z7092 u111 111),Z2058,Z2058⟩,(R u64 Z3219 64)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5273 u56 56) u106 106) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5824 u56 56) u120 120),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z7310,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3586⟩,⟨⟨(R u79 Z637 79),(R (R Z5399 u56 56) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1564,Z6732,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7575 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3830⟩,⟨⟨Z892,(R Z5550 u106 106),Z892,Z892⟩,⟨(R u68 Z1860 68),(R Z6854 u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2818 53),Z4390⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5134 u56 56) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,(R (R Z5743 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u57 Z2097 57),Z7129,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3337⟩,⟨⟨(R u1 Z398 1),(R (R Z5307 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1410,Z5851,Z1410,Z1410⟩,⟨Z2360,Z7418,Z2360,Z2360⟩,Z3677⟩,⟨⟨(R u14 Z662 14),Z5428,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u65 Z1689 65),Z6768,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u123 Z2648 123),(R Z7649 u111 111),(R u123 Z2648 123),(R u123 Z2648 123)⟩,Z3877⟩,⟨⟨Z948,(R (R Z5582 u56 56) u120 120),Z948,Z948⟩,⟨(R u117 Z1909 117),Z6920,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2927 57),(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5164,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1179 u95 95),(R Z5768 u106 106),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u123 Z2223 123),Z7156,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3458⟩,⟨⟨(R Z515 u15 15),Z5333,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1469,Z5872,Z1469,Z1469⟩,⟨Z2402,Z7447,Z2402,Z2402⟩,Z3725⟩,⟨⟨(R u79 Z732 79),Z5473,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1763 u106 106),(R Z6790 u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2718 u120 120),(R Z7734 u95 95),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z4142⟩,⟨⟨(R u4 Z989 4),(R Z5670 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,(R Z6979 u111 111),Z1961,Z1961⟩,(R u123 (R u121 Z3029 121) 123),Z4648⟩⟩,⟨⟨⟨(R u14 Z248 14),Z5192,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u57 Z1250 57),Z5795,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2275,Z7238,Z2275,Z2275⟩,Z3546⟩,⟨⟨(R u68 Z574 68),(R (R Z5369 u56 56) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,Z6653,Z1509,Z1509⟩,⟨(R u64 Z2466 64),(R Z7483 u111 111),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3780⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5505 u56 56) u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1818,(R Z6830 u95 95),Z1818,Z1818⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z7788 u95 95) u111 111),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z4294⟩,⟨⟨(R u53 Z1038 53),Z5695,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1995,Z7064,Z1995,Z1995⟩,(R u123 Z3088 123),(R (R Z4719 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5069 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1059 117),(R (R Z5703 u56 56) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2013,Z7072,Z2013,Z2013⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z279 u78 78),(R (R Z5218 u56 56) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1305,(R (R Z5807 u56 56) u120 120),Z1305,Z1305⟩,⟨(R Z2291 u106 106),(R Z7275 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3564⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5378 u56 56) u106 106) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1520 14),(R Z6679 u111 111),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u64 Z2474 64),Z7514,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3789⟩,⟨⟨(R u1 Z828 1),Z5523,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u4 Z1831 4),Z6841,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),Z7801,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4314⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5103,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,Z5724,Z1113,Z1113⟩,⟨Z2071,Z7108,Z2071,Z2071⟩,(R u64 Z3265 64)⟩,⟨⟨(R u4 Z353 4),Z5284,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,(R (R Z5832 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2348,(R Z7334 u95 95),Z2348,Z2348⟩,Z3595⟩,⟨⟨Z645,(R (R Z5408 u56 56) u120 120),Z645,Z645⟩,⟨(R u96 Z1644 96),Z6738,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2582,(R Z7594 u111 111),Z2582,Z2582⟩,Z3840⟩,⟨⟨Z903,Z5558,Z903,Z903⟩,⟨(R u53 Z1874 53),(R Z6871 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2843 117),(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5139,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,Z5751,Z1137,Z1137⟩,⟨Z2159,(R Z7134 u111 111),Z2159,Z2159⟩,Z3353⟩,⟨⟨(R u14 Z447 14),Z5312,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u96 Z1427 96),(R (R Z5857 u56 56) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u14 Z2366 14),Z7428,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3696⟩,⟨⟨(R u14 Z667 14),(R (R Z5450 u56 56) u120 120),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1717,Z6775,Z1717,Z1717⟩,⟨Z2680,(R Z7688 u95 95),Z2680,Z2680⟩,Z3882⟩,⟨⟨Z966,Z5654,Z966,Z966⟩,⟨Z1924,Z6938,Z1924,Z1924⟩,(R u57 Z2949 57),(R (R (R Z4574 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5174 u56 56) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5778 u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2242,Z7168,Z2242,Z2242⟩,Z3489⟩,⟨⟨(R u79 Z532 79),(R Z5353 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1481,Z6129,Z1481,Z1481⟩,⟨Z2409,(R Z7453 u95 95),Z2409,Z2409⟩,Z3738⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5485,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1787,(R Z6803 u111 111),Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R Z7756 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u68 Z1006 68),Z5677,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1970,Z7009,Z1970,Z1970⟩,(R u123 (R u121 Z3040 121) 123),(R (R Z4694 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5080,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R Z5708 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2028 u111 111),(R Z7079 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3204⟩,⟨⟨(R u79 Z316 79),(R (R Z5231 u56 56) u120 120),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1314,(R (R Z5813 u56 56) u120 120),Z1314,Z1314⟩,⟨Z2306,Z7296,Z2306,Z2306⟩,Z3570⟩,⟨⟨Z595,(R (R Z5386 u56 56) u120 120),Z595,Z595⟩,⟨Z1533,Z6718,Z1533,Z1533⟩,⟨Z2498,(R Z7528 u111 111),Z2498,Z2498⟩,Z3799⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5533,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u4 Z1838 4),(R Z6845 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),Z7813,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5111 u56 56) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1117,Z5730,Z1117,Z1117⟩,⟨(R Z2081 u120 120),Z7116,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩,⟨⟨(R u68 Z371 68),Z5291,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1367 u59 59),Z5836,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2353,(R (R Z7367 u95 95) u111 111),Z2353,Z2353⟩,Z3633⟩,⟨⟨(R u14 Z655 14),(R (R Z5413 u56 56) u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z6745 u111 111),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R Z2609 u113 113),(R Z7615 u111 111),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3863⟩,⟨⟨Z913,(R (R Z5568 u56 56) u120 120),Z913,Z913⟩,⟨(R u53 Z1885 53),Z6888,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2847 117),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5149 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,(R Z5759 u106 106),Z1155,Z1155⟩,⟨Z2194,(R Z7140 u95 95),Z2194,Z2194⟩,Z3375⟩,⟨⟨(R Z487 u78 78),Z5321,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1435,(R (R Z5863 u56 56) u120 120),Z1435,Z1435⟩,⟨Z2377,Z7434,Z2377,Z2377⟩,Z3712⟩,⟨⟨(R u14 Z671 14),Z5456,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1734,Z6781,Z1734,Z1734⟩,⟨Z2695,(R Z7700 u95 95),Z2695,Z2695⟩,Z3886⟩,⟨⟨Z970,Z5662,Z970,Z970⟩,⟨Z1946,Z6949,Z1946,Z1946⟩,(R u57 Z2953 57),(R (R Z4606 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5183 u56 56) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1219 96),(R (R (R Z5785 u56 56) u106 106) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2246,Z7205,Z2246,Z2246⟩,Z3524⟩,⟨⟨(R u4 Z554 4),Z5357,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1498 u89 89) u125 125),Z6309,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2418,(R (R Z7458 u95 95) u111 111),Z2418,Z2418⟩,Z3753⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5492,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1803,Z6819,Z1803,Z1803⟩,⟨(R u53 Z2736 53),(R Z7772 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z4248⟩,⟨⟨(R u68 Z1013 68),(R (R Z5683 u56 56) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1974,Z7043,Z1974,Z1974⟩,(R u64 Z3063 64),(R (R Z4711 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5087,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,(R Z5716 u106 106),Z1090,Z1090⟩,⟨(R Z2055 u56 56),Z7087,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u4 Z335 4),Z5260,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z5819 u56 56) u120 120),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2320,Z7303,Z2320,Z2320⟩,Z3577⟩,⟨⟨(R u14 Z607 14),(R (R Z5393 u56 56) u120 120),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u96 Z1541 96),Z6724,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z7564 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3808⟩,⟨⟨Z882,(R Z5544 u106 106),Z882,Z882⟩,⟨(R u68 Z1854 68),(R Z6851 u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),(R Z7843 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4364⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5128 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1124,Z5737,Z1124,Z1124⟩,⟨(R u57 Z2091 57),Z7124,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3325⟩,⟨⟨(R u68 Z378 68),Z5302,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1388 u89 89) u95 95),(R (R Z5847 u56 56) u120 120),(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨(R u14 Z2357 14),Z7411,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3671⟩,⟨⟨(R u14 Z659 14),(R Z5421 u106 106),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6764,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2634 u59 59),Z7645,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3874⟩,⟨⟨Z917,Z5576,Z917,Z917⟩,⟨(R u117 Z1903 117),Z6896,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2917 57),Z4502⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5161 u56 56) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1174,(R (R (R Z5764 u56 56) u106 106) u120 120),Z1174,Z1174⟩,⟨(R Z2212 u59 59),Z7147,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3428⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5328,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1447,(R (R Z5869 u56 56) u120 120),Z1447,Z1447⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7441 u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3719⟩,⟨⟨(R u14 Z676 14),(R Z5467 u106 106),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1760 u106 106),Z6787,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2714 u120 120),(R Z7727 u111 111),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z4126⟩,⟨⟨(R u4 Z982 4),(R Z5666 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1952,(R Z6968 u111 111),Z1952,Z1952⟩,(R u123 (R u121 Z3026 121) 123),(R (R Z4634 u56 56) u120 120)⟩⟩,⟨⟨⟨Z228,(R (R Z5189 u56 56) u120 120),Z228,Z228⟩,⟨(R u57 Z1242 57),Z5789,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2267,Z7223,Z2267,Z2267⟩,Z3540⟩,⟨⟨(R u4 Z561 4),(R Z5363 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u14 Z1506 14),Z6549,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u64 Z2460 64),(R Z7476 u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3775⟩,⟨⟨(R u79 Z791 79),Z5501,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1815,(R Z6826 u111 111),Z1815,Z1815⟩,⟨(R u117 Z2744 117),(R Z7783 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4274 u106 106)⟩,⟨⟨Z1023,Z5691,Z1023,Z1023⟩,⟨Z1982,Z7058,Z1982,Z1982⟩,(R Z3076 u59 59),(R (R Z4716 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5094,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1101,Z5720,Z1101,Z1101⟩,⟨Z2060,Z7096,Z2060,Z2060⟩,(R u64 Z3220 64)⟩,⟨⟨(R u4 Z346 4),(R Z5275 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1341,Z5825,Z1341,Z1341⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z7316,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3589⟩,⟨⟨(R u79 Z638 79),Z5401,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1566,Z6733,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7576,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3833⟩,⟨⟨Z894,Z5551,Z894,Z894⟩,⟨(R u68 Z1862 68),Z6859,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2819 53),Z4394⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5135,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1128,Z5746,Z1128,Z1128⟩,⟨Z2145,Z7130,Z2145,Z2145⟩,Z3339⟩,⟨⟨(R u65 Z415 65),(R (R Z5308 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1419 u32 32),Z5852,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u14 Z2361 14),Z7419,(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3684⟩,⟨⟨(R u14 Z663 14),Z5430,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1692 65),Z6769,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z7650,Z2649,Z2649⟩,Z3878⟩,⟨⟨Z954,(R (R Z5583 u56 56) u120 120),Z954,Z954⟩,⟨(R u117 Z1911 117),(R Z6923 u95 95),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2928 57),(R Z4558 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5168 u56 56) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1180 u95 95),(R (R (R Z5770 u56 56) u106 106) u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2224,(R Z7160 u111 111),Z2224,Z2224⟩,Z3469⟩,⟨⟨Z517,Z5334,Z517,Z517⟩,⟨Z1470,Z5969,Z1470,Z1470⟩,⟨Z2403,Z7448,Z2403,Z2403⟩,Z3729⟩,⟨⟨(R u79 Z733 79),(R (R Z5477 u56 56) u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1764 u106 106),Z6791,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2722 53),(R Z7736 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4150 u106 106)⟩,⟨⟨(R u4 Z990 4),(R Z5671 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1964,Z6980,Z1964,Z1964⟩,(R u123 (R u121 Z3036 121) 123),(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨Z251,Z5196,Z251,Z251⟩,⟨(R u57 Z1251 57),(R (R Z5798 u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2285,Z7244,Z2285,Z2285⟩,Z3548⟩,⟨⟨(R u68 Z580 68),Z5372,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1510 14),Z6657,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u64 Z2470 64),Z7484,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3782⟩,⟨⟨(R u96 Z803 96),Z5506,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1822 4),Z6835,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R Z7789 u95 95),Z2753,Z2753⟩,(R (R Z4298 u56 56) u120 120)⟩,⟨⟨Z1044,Z5697,Z1044,Z1044⟩,⟨Z1998,(R Z7065 u111 111),Z1998,Z1998⟩,Z3098,(R (R Z4720 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23444 ok23444)
