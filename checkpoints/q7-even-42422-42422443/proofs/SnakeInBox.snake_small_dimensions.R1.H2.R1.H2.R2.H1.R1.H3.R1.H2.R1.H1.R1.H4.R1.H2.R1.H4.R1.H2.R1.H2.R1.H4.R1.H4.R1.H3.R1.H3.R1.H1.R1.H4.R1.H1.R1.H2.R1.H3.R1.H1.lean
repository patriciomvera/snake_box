import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s41315 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9187586568371679461560) (lf 6789077440436839301140) (lf 90117)) (node (lf 1351717) (lf 927836090164428844) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 8855419034664868462636) (lf 127008023044291) (lf 127008023044291)) (node (lf 1585320401054597152) (lf 1022408384273760268) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1006739467) (lf 3211543) (lf 127553416003606) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 1116994970222804997) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306960629901) (lf 139650460008506) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528037642343) (lf 1022420480244023328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3375437) (lf 990888686185218086) (lf 1204243)) (node (lf 62125695672361) (lf 1135039055815114757) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556881) (lf 8412643141396086767674) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389501029) (lf 15235334214) (lf 8389501029) (lf 8389501029))) (node (node (lf 10404369013426366930962) (lf 3359091) (lf 990906280384790596) (lf 10404369013426366930962)) (node (lf 103916399583387) (lf 1144027563506122780) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509769) (lf 9371981930616901648462) (lf 123709622509769) (lf 123709622509769)) (node (lf 974931) (lf 91268860657676) (lf 974931) (lf 974931)))) (node (node (node (lf 1335435) (lf 14020088513050675347516) (lf 7969714097152671875092) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1116988373152940039) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 138550143057966) (lf 7047094345) (lf 7047094345)) (node (lf 8302034753247350751392) (lf 1022425976594284558) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 24740957888523) (lf 3244321) (lf 114359544709146) (lf 24740957888523)) (node (lf 103915728511147) (lf 1080977167783411717) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 136353267253326) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789404873) (lf 1022435873675477028) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 3490133) (lf 1044931877553029168) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1116987273641295900) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 9298140900131284402234) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 2056412) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 3441021) (lf 122060556337232) (lf 18143888187405)) (node (lf 138551150198956) (lf 1035951066443415580) (lf 138551150198956) (lf 138551150198956)) (node (lf 1558312547386998810) (lf 9298185951520720978006) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2056403) (lf 7674728317161321299980) (lf 2056403) (lf 2056403)))) (node (node (node (lf 188423) (lf 140204511772910) (lf 990895282047123476) (lf 188423)) (node (lf 7046766631) (lf 14630821978) (lf 7046766631) (lf 7046766631)) (node (lf 6107521091) (lf 8486430111093989425198) (lf 6107521091) (lf 6107521091)) (node (lf 107598678076773038304280612) (lf 1022435872601735188) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961448974183116652550) (lf 3522861) (lf 10737926176) (lf 9961448974183116652550)) (node (lf 8707655931444491223180) (lf 1035945571099918422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 139652607492186) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9150666052578913616040) (lf 1022431476434206768) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429642899) (lf 3375457) (lf 107764488110136) (lf 14429642899)) (node (lf 12013854871) (lf 15301640220) (lf 12013854871) (lf 12013854871)) (node (lf 103367511405016791359471638) (lf 9150512914241415659596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16040911055) (lf 7231790286609372577804) (lf 16040911055) (lf 16040911055))) (node (node (lf 87971266216078) (lf 94566925828124) (lf 87971266216078) (lf 87971266216078)) (node (lf 13356277955) (lf 1135043453861691420) (lf 13356277955) (lf 13356277955)) (node (lf 139103053766861) (lf 9371972930014716657754) (lf 139103053766861) (lf 139103053766861)) (node (lf 138555110105316) (lf 6051207674188580175886) (lf 138555110105316) (lf 138555110105316)))) (node (node (node (lf 1106053) (lf 3293449) (lf 14899380244) (lf 1106053)) (node (lf 15637881001) (lf 16107233392) (lf 15637881001) (lf 15637881001)) (node (lf 12248998395249496195084) (lf 9150611976940543574062) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 108203214782563297027211302) (lf 15234940950) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 3391803) (lf 990893084097576996) (lf 3288473613)) (node (lf 97318524510375) (lf 1144034161046044762) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 138554572243056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941707) (lf 1022435875286089788) (lf 1941707) (lf 1941707))) (node (node (lf 10805780629) (lf 3178857) (lf 122060556173372) (lf 10805780629)) (node (lf 2039993) (lf 927853678659469340) (lf 2039993) (lf 2039993)) (node (lf 135804116066455) (lf 8486466157483194499150) (lf 135804116066455) (lf 135804116066455)) (node (lf 13577312605488510795824) (lf 999883789067042828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15100813465) (lf 126452897726492) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878649892996) (lf 138550008840236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101321423) (lf 9298240002412830916708) (lf 15101321423) (lf 15101321423)) (node (lf 2023655) (lf 103363622961166) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 548875) (lf 1040507) (lf 5903651739295679725588) (lf 548875)) (node (lf 10773348921001831055364) (lf 1035922481221517356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 9150620983040286703660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1585320401054597152) (lf 1022435872064864268) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 2885804043) (lf 3326231) (lf 7674566195271317061658) (lf 2885804043)) (node (lf 33538124898341) (lf 981896877879017548) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 123158993305676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454227529) (lf 124809335013408) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5570207763) (lf 3490125) (lf 103365233573926) (lf 5570207763)) (node (lf 11216124826914660876304) (lf 1144046255204073479) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906966728) (lf 9371873833230728282170) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8389500973) (lf 124809469624400) (lf 8389500973) (lf 8389500973))) (node (node (lf 12550627467) (lf 3252619) (lf 14765555780) (lf 12550627467)) (node (lf 1126003273486385306) (lf 1035945568885194780) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 136903762043033) (lf 9372062995410194464846) (lf 136903762043033) (lf 136903762043033)) (node (lf 679987) (lf 8560081960708442816524) (lf 679987) (lf 679987)))) (node (node (node (lf 1597603) (lf 1139548161054703836) (lf 87970862596116) (lf 1597603)) (node (lf 11745435815) (lf 13690830853) (lf 11745435815) (lf 11745435815)) (node (lf 14564270279) (lf 8264979110216524578862) (lf 14564270279) (lf 14564270279)) (node (lf 1013430876934635680) (lf 1044959917650018318) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 80999653353768227677749252) (lf 3195173) (lf 127553684439066) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 1117005965339246599) (lf 103915460059277) (lf 103915460059277)) (node (lf 131406606508239) (lf 123159664394326) (lf 131406606508239) (lf 131406606508239)) (node (lf 136905372803301) (lf 1022413883576811558) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 83572884127876) (lf 3473751) (lf 108863462883376) (lf 83572884127876)) (node (lf 1466419) (lf 963865983540641820) (lf 1466419) (lf 1466419)) (node (lf 5973368901) (lf 9371954898024021098554) (lf 5973368901) (lf 5973368901)) (node (lf 7584210991) (lf 5534662810227242549260) (lf 7584210991) (lf 7584210991))) (node (node (lf 10478020865789331144716) (lf 3359103) (lf 122060556402776) (lf 10478020865789331144716)) (node (lf 12685090993) (lf 1035953265466703900) (lf 12685090993) (lf 12685090993)) (node (lf 122610379350171) (lf 9371981935014948159574) (lf 122610379350171) (lf 122610379350171)) (node (lf 1728691) (lf 108861046964236) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1237127) (lf 3195139) (lf 882786895388983316) (lf 1237127)) (node (lf 3825606697) (lf 15033475168) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 9371873826633658515502) (lf 14698520779) (lf 14698520779)) (node (lf 134705812644005) (lf 16845537300) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11745239183) (lf 3457327) (lf 990906277968871456) (lf 11745239183)) (node (lf 1433647) (lf 1135024762163740677) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 136354475212896) (lf 53331750412361) (lf 53331750412361)) (node (lf 892971) (lf 1044931878828441648) (lf 892971) (lf 892971))) (node (node (lf 2214797335) (lf 3490145) (lf 118759604551736) (lf 2214797335)) (node (lf 135252279705750) (lf 16912449564) (lf 135252279705750) (lf 135252279705750)) (node (lf 119311441748167) (lf 8486466156383682871372) (lf 119311441748167) (lf 119311441748167)) (node (lf 16040714415) (lf 8559955859918876213260) (lf 16040714415) (lf 16040714415))) (node (node (lf 122056529330318) (lf 229383) (lf 122056529330318) (lf 122056529330318)) (node (lf 14161600707) (lf 7895990184446622285868) (lf 14161600707) (lf 14161600707)) (node (lf 138553499295962) (lf 9372026973210245202010) (lf 138553499295962) (lf 138553499295962)) (node (lf 8121147479) (lf 7674566188674247294990) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1646727) (lf 3244301) (lf 7969714098252183502870) (lf 1646727)) (node (lf 3959808043) (lf 16644104312) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531337228) (lf 9298276001523035996206) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 128108608413863) (lf 1022418280818081818) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3244351) (lf 1044925280483262500) (lf 5436219409)) (node (lf 131403519221903) (lf 1035953267547095140) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858317001) (lf 139654889193596) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958091) (lf 15235252284) (lf 1958091) (lf 1958091))) (node (node (lf 14563942553) (lf 3391851) (lf 127555966140476) (lf 14563942553)) (node (lf 16711622809) (lf 1080976068271767580) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 9371909873022863589454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132506789224625) (lf 720652910354235404) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15100813465) (lf 136347495137287) (lf 15100813465) (lf 15100813465)) (node (lf 56630687899719) (lf 8043618180232095678508) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967070935) (lf 9372026979807314968678) (lf 14967070935) (lf 14967070935)) (node (lf 13872496543863466164312) (lf 990900779202691086) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1138821) (lf 2089211) (lf 990876590349172756) (lf 1138821)) (node (lf 125905692598437) (lf 1135001673023848492) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 113261375242286) (lf 4899528773) (lf 4899528773)) (node (lf 123710025179345) (lf 1044959917515800588) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624254603) (lf 3277083) (lf 990882088310046746) (lf 13624254603)) (node (lf 59926672416805) (lf 1080976069681348684) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523139655) (lf 138552156323916) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807751456828358694338600) (lf 15235022880) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403094675) (lf 3457359) (lf 828759092620623920) (lf 10403094675)) (node (lf 132503030849705) (lf 1144052852273938437) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855446076609906933904) (lf 8855401027962940342330) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175177933) (lf 124809335472216) (lf 16175177933) (lf 16175177933))) (node (node (lf 120409073868939) (lf 3449251) (lf 999917877820325958) (lf 120409073868939)) (node (lf 33539064438813) (lf 1144031961552699420) (lf 33539064438813) (lf 33539064438813)) (node (lf 1008925627905540248) (lf 9150566962934502342742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007267) (lf 999900281741705228) (lf 2007267) (lf 2007267)))) (node (node (node (lf 172037) (lf 9335178535360133824700) (lf 91269397528596) (lf 172037)) (node (lf 127005338427555) (lf 13825515598) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 9371783754641110941742) (lf 15638012101) (lf 15638012101)) (node (lf 811075) (lf 1022405086275698708) (lf 811075) (lf 811075))) (node (node (lf 112711552835723) (lf 3211559) (lf 7674638256163890004000) (lf 112711552835723)) (node (lf 103915728511117) (lf 1144027563506122759) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439694991) (lf 136353804124246) (lf 122609439694991) (lf 122609439694991)) (node (lf 136904835899561) (lf 1022425978204897318) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1237015) (lf 3277145) (lf 14765391920) (lf 1237015)) (node (lf 1466531) (lf 1135002771930857500) (lf 1466531) (lf 1466531)) (node (lf 1531287650886631444) (lf 9298276008120105762874) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 8523735119) (lf 7969633027961332547596) (lf 8523735119) (lf 8523735119))) (node (node (lf 14966595739) (lf 3473791) (lf 127557845188696) (lf 14966595739)) (node (lf 103366442483872) (lf 1144039658134208540) (lf 103366442483872) (lf 103366442483872)) (node (lf 122610245001371) (lf 9298276023513268551766) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121131109) (lf 118756651761676) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 204807) (lf 3449251) (lf 107762072190996) (lf 204807)) (node (lf 11879653543) (lf 15301910628) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 9150548926545760272430) (lf 13893197963) (lf 13893197963)) (node (lf 8707908163813707907236) (lf 1022408384944848918) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13892968591) (lf 3326257) (lf 122060555943968) (lf 13892968591)) (node (lf 26941189316623) (lf 1144031961552699399) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 136354743648356) (lf 62127843434513) (lf 62127843434513)) (node (lf 909355) (lf 1022425979412856888) (lf 909355) (lf 909355))) (node (node (lf 3825410069) (lf 3424613) (lf 127555697705016) (lf 3825410069)) (node (lf 1515577) (lf 963872580610506780) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 9371927886321861476428) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856716849) (lf 999881590043754508) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 53328528777233) (lf 113258757996572) (lf 53328528777233) (lf 53328528777233)) (node (lf 6778626117) (lf 113261241024556) (lf 6778626117) (lf 6778626117)) (node (lf 123710025195735) (lf 8486529217773582450784) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114800375) (lf 90169483231246) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1646725) (lf 3244303) (lf 101165136543766) (lf 1646725)) (node (lf 11611234467) (lf 17046683653) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 117660227125306) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870068535266394310) (lf 1022435873004388378) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940559) (lf 3547567) (lf 114360215797796) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 1080989263955099748) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573321) (lf 8265060181606887161914) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056395) (lf 127550328954942) (lf 2056395) (lf 2056395))) (node (node (lf 32437539397651) (lf 3285391) (lf 972891874627551294) (lf 32437539397651)) (node (lf 34638576115739) (lf 963883575726948380) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510288983) (lf 8412724217184495861838) (lf 6510288983) (lf 6510288983)) (node (lf 1085498367919390896) (lf 8560009903114404757516) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3422855203) (lf 139646432673797) (lf 3422855203) (lf 3422855203)) (node (lf 98530627489893313900199942) (lf 7896125292435443646508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699579599) (lf 9372081028500401651824) (lf 140202699579599) (lf 140202699579599)) (node (lf 136905775456473) (lf 999917874062229518) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1138823) (lf 1711436586065756268) (lf 6789122476433113088020) (lf 1138823)) (node (lf 1026915284114751620) (lf 963865986829303854) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 125356003328046) (lf 5436416069) (lf 5436416069)) (node (lf 123709890961569) (lf 1022405085873045518) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476885643) (lf 3490077) (lf 990895282449776666) (lf 11476885643)) (node (lf 90673421184014633310388236) (lf 981897977390645326) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12322920481182758551622) (lf 123159127523406) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 136904835916005) (lf 1022420480512458788) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013723795) (lf 3375445) (lf 8560136023695180660784) (lf 12013723795)) (node (lf 11879686313) (lf 927836086473162780) (lf 11879686313) (lf 11879686313)) (node (lf 745555) (lf 8265123232001670463546) (lf 745555) (lf 745555)) (node (lf 15906676909) (lf 15235481688) (lf 15906676909) (lf 15906676909))) (node (node (lf 33537319477275) (lf 3219847) (lf 127556637229126) (lf 33537319477275)) (node (lf 12685107373) (lf 1080983764853276700) (lf 12685107373) (lf 12685107373)) (node (lf 1117015867454455960) (lf 8855446079352376918102) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2023651) (lf 999902480764993548) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1220741) (lf 1720444884832141374) (lf 7969822183543728963604) (lf 1220741)) (node (lf 1384489) (lf 14362386518) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8486421103894734667822) (lf 1663051) (lf 1663051)) (node (lf 1859747) (lf 1022418280415428628) (lf 1859747) (lf 1859747))) (node (node (lf 918828891447050372) (lf 3391789) (lf 990895282852429856) (lf 918828891447050372)) (node (lf 130304812884133) (lf 1026938369496236037) (lf 130304812884133) (lf 130304812884133)) (node (lf 8191291231262545068174) (lf 125358956118106) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052579048063144) (lf 1044959919260631078) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1253527) (lf 3473755) (lf 103366441533496) (lf 1253527)) (node (lf 12416606375) (lf 13825064988) (lf 12416606375) (lf 12416606375)) (node (lf 1761367) (lf 8043708269816829296716) (lf 1761367) (lf 1761367)) (node (lf 17114734831) (lf 5903624713299868942348) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111055) (lf 125353386082309) (lf 15571075176) (lf 10403111055)) (node (lf 12349472928) (lf 1144040757645852700) (lf 12349472928) (lf 12349472928)) (node (lf 9224362949183415074970) (lf 9298167939321234718810) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 958565) (lf 127552744914956) (lf 958565) (lf 958565)))) (node (node (node (lf 598033) (lf 3178761) (lf 999917874464882708) (lf 598033)) (node (lf 12416524453) (lf 15436128358) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 8855419035764380090414) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273252903) (lf 1022435872735952918) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731791) (lf 3227961) (lf 6789194542823244169252) (lf 2214731791)) (node (lf 91277957943850287122169894) (lf 1080983766262743130) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395921) (lf 136354877866086) (lf 53331750395921) (lf 53331750395921)) (node (lf 109412288176133264657432618) (lf 1044959920468590648) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5973155865) (lf 3408231) (lf 990906279847919676) (lf 5973155865)) (node (lf 1405189058262794264) (lf 1080966172666970140) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122609976631495) (lf 9298276018015710412876) (lf 122609976631495) (lf 122609976631495)) (node (lf 62129454063665) (lf 6936669403027247153164) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1297089471455658000) (lf 125351036682245) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 918844288368394372) (lf 125355869110316) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025162959) (lf 9372063005305799114848) (lf 123710025162959) (lf 123710025162959)) (node (lf 17114783975) (lf 990888684574605326) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1384601) (lf 3195157) (lf 108861718052886) (lf 1384601)) (node (lf 12550791339) (lf 918836587625283642) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 126456320278586) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908841) (lf 1022407286104293408) (lf 1908841) (lf 1908841))) (node (node (lf 11879587985) (lf 3227975) (lf 14765293604) (lf 11879587985)) (node (lf 1450033) (lf 1144039658134208517) (lf 1450033) (lf 1450033)) (node (lf 132505178595473) (lf 9371864826031473524794) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584194661) (lf 1022435875957178438) (lf 7584194661) (lf 7584194661))) (node (node (lf 50031738707987) (lf 3457393) (lf 1802302) (lf 50031738707987)) (node (lf 94905178115550791936065562) (lf 1035941170838618140) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120967257) (lf 9371954909019137376334) (lf 8120967257) (lf 8120967257)) (node (lf 958563) (lf 7969732107153134878732) (lf 958563) (lf 958563))) (node (node (lf 12013838499) (lf 11543814188) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 8855401020266358947884) (lf 127007486189767) (lf 127007486189767)) (node (lf 9371954918371161194702) (lf 1022399588180606988) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 136904835801273) (lf 1044957168870948878) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 155653) (lf 1121531562716496056) (lf 7969669061156398088212) (lf 155653)) (node (lf 55528357437477) (lf 963864887183458348) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 8855446056262632734764) (lf 127008023109831) (lf 127008023109831)) (node (lf 193520556769312) (lf 1022418279878557708) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 1812045835) (lf 3227927) (lf 6493974574551758274586) (lf 1812045835)) (node (lf 1417261) (lf 927853678659469317) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 113263388508236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454243913) (lf 1022425977802244128) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1543675923) (lf 3391821) (lf 8560081975002093977638) (lf 1543675923)) (node (lf 62125695672337) (lf 1135039056419192944) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 8855364999165921312826) (lf 132505178579089) (lf 132505178579089)) (node (lf 7315693645) (lf 16845946950) (lf 7315693645) (lf 7315693645))) (node (node (lf 10404369013426366930954) (lf 3391859) (lf 114362363281476) (lf 10404369013426366930954)) (node (lf 102816351084699) (lf 981902372551442460) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930391) (lf 9298239990318203011150) (lf 136904298930391) (lf 136904298930391)) (node (lf 974899) (lf 7231916387398939181068) (lf 974899) (lf 974899)))) (node (node (node (lf 1597579) (lf 1711436585663037500) (lf 990879888884105236) (lf 1597579)) (node (lf 10847144904496058220550) (lf 1144009971319816197) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 139649654702126) (lf 7047159881) (lf 7047159881)) (node (lf 1013431976714764448) (lf 1022431474152505358) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42334217674763) (lf 3277089) (lf 118757591285786) (lf 42334217674763)) (node (lf 97318390292621) (lf 1080977169192976462) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945543) (lf 138552290541646) (lf 122609573945543) (lf 122609573945543)) (node (lf 132506789404841) (lf 124809335046180) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1946329107) (lf 3359063) (lf 11811668016) (lf 1946329107)) (node (lf 16174686377) (lf 1135001672419213340) (lf 16174686377) (lf 16174686377)) (node (lf 14698569923) (lf 9371927876426256826426) (lf 14698569923) (lf 14698569923)) (node (lf 7584211047) (lf 1859806) (lf 7584211047) (lf 7584211047))) (node (node (lf 33537319477269) (lf 3473789) (lf 14765654096) (lf 33537319477269)) (node (lf 69823216705583) (lf 1080987063388209180) (lf 69823216705583) (lf 69823216705583)) (node (lf 12765696388194831515674) (lf 8855473100950141190230) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056371) (lf 990899679556829196) (lf 2056371) (lf 2056371)))) (node (node (node (lf 319495) (lf 140204511772894) (lf 999902481301864468) (lf 319495)) (node (lf 3288670245) (lf 14630469639) (lf 3288670245) (lf 3288670245)) (node (lf 6107521035) (lf 8855364992568851546158) (lf 6107521035) (lf 6107521035)) (node (lf 107598382910851810972958756) (lf 124809469132820) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 9961593089371192508422) (lf 3359023) (lf 107762877497376) (lf 9961593089371192508422)) (node (lf 8707709976289488486540) (lf 1080981567239487574) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 125359358771296) (lf 1712209) (lf 1712209)) (node (lf 909421) (lf 124809335144496) (lf 909421) (lf 909421))) (node (node (lf 1761431) (lf 3408225) (lf 108863999754296) (lf 1761431)) (node (lf 16577257623) (lf 15435874332) (lf 16577257623) (lf 16577257623)) (node (lf 12618104419557713690646) (lf 9371873843126332932172) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16040911023) (lf 7674512144379207122956) (lf 16040911023) (lf 16040911023))) (node (node (lf 999887088542466190) (lf 95666571690012) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13624713411) (lf 1144050653250650140) (lf 13624713411) (lf 13624713411)) (node (lf 139103322218701) (lf 9150621008329054142554) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023543) (lf 82472901722126) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1187975) (lf 3326217) (lf 127553281785876) (lf 1187975)) (node (lf 1400875) (lf 16643981317) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 9150620984139798331438) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131407277777095) (lf 1022405086678351898) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957261) (lf 3473723) (lf 8560118002699601379364) (lf 5435957261)) (node (lf 97318524510351) (lf 1144034161180262490) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 139654083887216) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1941675) (lf 120958896332860) (lf 1941675) (lf 1941675))) (node (node (lf 12416393365) (lf 3309929) (lf 14765490236) (lf 12416393365)) (node (lf 16711622825) (lf 963882476215304220) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 8855401038958056620110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577312605488242360368) (lf 84671790792716) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1319057) (lf 131948911755269) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 139649520484396) (lf 1630279) (lf 1630279)) (node (lf 17114603743) (lf 9298276031209849946212) (lf 17114603743) (lf 17114603743)) (node (lf 2023639) (lf 120955809021966) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 286739) (lf 1007707) (lf 6936669407425293664276) (lf 286739)) (node (lf 10773348923201055662084) (lf 1080958477495304236) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8486466157489772093574) (lf 9298194935630231552044) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025212121) (lf 120955675107340) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 9597722763) (lf 3162395) (lf 990879889286758426) (lf 9597722763)) (node (lf 24741897609229) (lf 1008918475643289676) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 125358016593996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500738601) (lf 122056528912416) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812127763) (lf 3359055) (lf 120957419634726) (lf 1812127763)) (node (lf 11879702701) (lf 1135043453861691397) (lf 11879702701) (lf 11879702701)) (node (lf 8265082710607389065360) (lf 8043744288718243676218) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7315497005) (lf 1044959922079203408) (lf 7315497005) (lf 7315497005))) (node (node (lf 14698111115) (lf 3375481) (lf 14899773508) (lf 14698111115)) (node (lf 9224218816401005428890) (lf 1080981565829988380) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930377) (lf 9372081009808703979598) (lf 136904298930377) (lf 136904298930377)) (node (lf 111830139851395718072385586) (lf 96766418878476) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 7158066364012550996100) (lf 1139548161054703804) (lf 7231862348601457147924) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 13691297868) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 8855274920576303972398) (lf 15638012103) (lf 15638012103)) (node (lf 1859683) (lf 15234875406) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 3260709) (lf 90170691190816) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 1135020364117164037) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945487) (lf 125358687682646) (lf 122609573945487) (lf 122609573945487)) (node (lf 132506789388489) (lf 1022418281623388198) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83572884127876) (lf 3490135) (lf 990906279042613296) (lf 83572884127876)) (node (lf 3959840803) (lf 1008901980485435420) (lf 3959840803) (lf 3959840803)) (node (lf 5973254165) (lf 9371972912422530613306) (lf 5973254165) (lf 5973254165)) (node (lf 8523735143) (lf 5903597691702104670220) (lf 8523735143) (lf 8523735143))) (node (node (lf 10478020867438799912972) (lf 3383707) (lf 14765719640) (lf 10478020867438799912972)) (node (lf 12685090977) (lf 1080989262411497500) (lf 12685090977) (lf 12685090977)) (node (lf 121510733439131) (lf 9150666042126304673878) (lf 121510733439131) (lf 121510733439131)) (node (lf 9224480056518695862450) (lf 990906276626694156) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1368199) (lf 3219847) (lf 120956211675156) (lf 1368199)) (node (lf 7046832169) (lf 15033171975) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 8043744282121173909550) (lf 13758980235) (lf 13758980235)) (node (lf 128108474179749) (lf 1022401787874983958) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13892722831) (lf 3178801) (lf 114359947362336) (lf 13892722831)) (node (lf 26941189349415) (lf 1135024762768031830) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434569) (lf 138553498501216) (lf 62127843434569) (lf 62127843434569)) (node (lf 909411) (lf 11811971120) (lf 909411) (lf 909411))) (node (node (lf 3825410071) (lf 3514795) (lf 122060556140600) (lf 3825410071)) (node (lf 1107986675349635222) (lf 17046683676) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311441748119) (lf 9150548943038434689100) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372026984762097385646) (lf 81373255860236) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122056126677134) (lf 1105948) (lf 122056126677134) (lf 122056126677134)) (node (lf 8338874188302428700867) (lf 9150368781461153497132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1135030266232520908) (lf 9298276025712291807322) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523800679) (lf 7969714093854136991758) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1187973) (lf 3260685) (lf 990879889018322966) (lf 1187973)) (node (lf 3959775267) (lf 16912449541) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082885) (lf 9372080992216517935150) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726941351) (lf 1022420479841370138) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731956877) (lf 3277119) (lf 11006361636) (lf 9731956877)) (node (lf 131403384938639) (lf 1035953267681312868) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573325) (lf 7600977394952135344186) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958059) (lf 16845865020) (lf 1958059) (lf 1958059))) (node (node (lf 14564139161) (lf 3457387) (lf 122059078811710) (lf 14564139161)) (node (lf 1531963) (lf 1117004865827602460) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 8412697195586731589710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367919587536) (lf 7674566187574735667212) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15100813457) (lf 136348502523932) (lf 15100813457) (lf 15100813457)) (node (lf 47834057990211) (lf 8264979109117012951084) (lf 47834057990211) (lf 47834057990211)) (node (lf 140202699612367) (lf 9298276032309361573990) (lf 140202699612367) (lf 140202699612367)) (node (lf 13872496543863466164280) (lf 999907978457432078) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1204357) (lf 2056411) (lf 999883789603913748) (lf 1204357)) (node (lf 774711505958748292) (lf 1144008871808172037) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436416071) (lf 117659421818926) (lf 5436416071) (lf 5436416071)) (node (lf 123710025179297) (lf 15234859020) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10403045515) (lf 3375389) (lf 90170288537626) (lf 10403045515)) (node (lf 33538393350157) (lf 1117004865827602437) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523139599) (lf 139651667968076) (lf 44535523139599) (lf 44535523139599)) (node (lf 108807751488355205487591464) (lf 1022408385884373028) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013707411) (lf 3244369) (lf 7674674293757002055728) (lf 12013707411)) (node (lf 11879702673) (lf 783720896249823260) (lf 11879702673) (lf 11879702673)) (node (lf 8855446076609772716176) (lf 9150548933142830039098) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177901) (lf 124809469689944) (lf 16175177901) (lf 16175177901))) (node (node (lf 981886983751221386) (lf 3473785) (lf 122060556255302) (lf 981886983751221386)) (node (lf 68723570860077) (lf 1008926169741606940) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867454570648) (lf 9298140915524447191126) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2007251) (lf 101164465455116) (lf 2007251) (lf 2007251)))) (node (node (node (lf 303109) (lf 2089087) (lf 792714902438805524) (lf 303109)) (node (lf 15503515811) (lf 13825064967) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 7600977388355065577518) (lf 14564335817) (lf 14564335817)) (node (lf 1876195) (lf 1022407285298987028) (lf 1876195) (lf 1876195))) (node (node (lf 774698310208405636) (lf 3260711) (lf 96767761055776) (lf 774698310208405636)) (node (lf 130304812916909) (lf 981902375437156438) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439662223) (lf 138552827412566) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905372803273) (lf 1022431475763118118) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1252013892092182534) (lf 3359067) (lf 14899609648) (lf 1252013892092182534)) (node (lf 1466515) (lf 1144009971319816220) (lf 1466515) (lf 1466515)) (node (lf 12544308436063285182484) (lf 9372062984415078187066) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 8523735087) (lf 990869992742436876) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805764239) (lf 3506559) (lf 127558248792168) (lf 10805764239)) (node (lf 12617973936) (lf 1080990361923141660) (lf 12617973936) (lf 12617973936)) (node (lf 9224371956933029675210) (lf 9372062999808240975958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 991349) (lf 122060555780108) (lf 991349) (lf 991349)))) (node (node (node (lf 335879) (lf 3482023) (lf 108861583835156) (lf 335879)) (node (lf 12416524455) (lf 15301640199) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 9298122879135705120814) (lf 14698504387) (lf 14698504387)) (node (lf 9003056068993060733092) (lf 1022418280549646358) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600842263877932630150) (lf 3309875) (lf 14765260832) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 1008926172224684122) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750395977) (lf 138553766936676) (lf 53331750395977) (lf 53331750395977)) (node (lf 811083) (lf 1022431476971077688) (lf 811083) (lf 811083))) (node (node (lf 5972893717) (lf 3457381) (lf 12616974396) (lf 5972893717)) (node (lf 171527639466008) (lf 981886979388424220) (lf 171527639466008) (lf 171527639466008)) (node (lf 135804250415303) (lf 8412724216084984234060) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129722695761) (lf 82472767504396) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1297054836503805968) (lf 117656804573212) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926681079912863791333380) (lf 117659287601196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025195727) (lf 8855473106447699329120) (lf 123710025195727) (lf 123710025195727)) (node (lf 16712130791) (lf 990883187016384526) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1253521) (lf 3260687) (lf 999902481436082198) (lf 1253521)) (node (lf 12550774955) (lf 17046741118) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 119859250413626) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266394278) (lf 124809469181978) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 3195205) (lf 118758262374436) (lf 10805715085)) (node (lf 1071953480082866318) (lf 1117018059967332357) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 132505178595529) (lf 8855355991966666555450) (lf 132505178595529) (lf 132505178595529)) (node (lf 1663147) (lf 811070) (lf 1663147) (lf 1663147))) (node (node (lf 50029725442067) (lf 3375473) (lf 1044949469739221054) (lf 50029725442067)) (node (lf 94905178124558541550665770) (lf 981897974504865820) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901719) (lf 8486511193479468286030) (lf 8120901719) (lf 8120901719)) (node (lf 1085498367650955440) (lf 87970325725196) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3422904355) (lf 139646903238684) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 8855355984270085161004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967038159) (lf 9372081032898448162936) (lf 14967038159) (lf 14967038159)) (node (lf 136905775325369) (lf 118756785979406) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1204359) (lf 14020088513050675347516) (lf 6936696429023057936404) (lf 1204359)) (node (lf 1026915284316102788) (lf 981880385338818606) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5973286981) (lf 126455514972206) (lf 5973286981) (lf 5973286981)) (node (lf 123709890896033) (lf 1022407284896333838) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624369291) (lf 3522845) (lf 103364428267546) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 1026933971449659397) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364581849158054887438) (lf 125358150811726) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 128108608659657) (lf 1022424878559035428) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161207443) (lf 3391829) (lf 103365904662576) (lf 14161207443)) (node (lf 132503030833321) (lf 981879282806915100) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107619411) (lf 8412697184591615311930) (lf 6107619411) (lf 6107619411)) (node (lf 16980484301) (lf 15235530972) (lf 16980484301) (lf 16980484301))) (node (node (lf 15944730714125) (lf 3375485) (lf 990910679236673616) (lf 15944730714125)) (node (lf 16980091067) (lf 1117012562409111580) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 9298167937122211463254) (lf 1794139) (lf 1794139)) (node (lf 2023635) (lf 8560136003903971360780) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1351813) (lf 1720444884832075838) (lf 990893083023835156) (lf 1351813)) (node (lf 2751782949) (lf 14362001415) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 9150503890549486485550) (lf 5302231115) (lf 5302231115)) (node (lf 1876069) (lf 1022420479438716948) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401540) (lf 3440941) (lf 999902482107170848) (lf 918828891648401540)) (node (lf 130304812884109) (lf 1026938371710943318) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781587041621250719886) (lf 131956025983066) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8855486620552901755048) (lf 15235072038) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14429659287) (lf 3490139) (lf 891813885987242040) (lf 14429659287)) (node (lf 12416606359) (lf 14362001436) (lf 12416606359) (lf 12416606359)) (node (lf 48934106488855) (lf 8265069198701746569292) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194319) (lf 6051198665889813790732) (lf 16175194319) (lf 16175194319))) (node (node (lf 14966546583) (lf 136348502523909) (lf 14966546583) (lf 14966546583)) (node (lf 103366442483872) (lf 1117024657037197340) (lf 103366442483872) (lf 103366442483872)) (node (lf 9224371956382669815962) (lf 9371954915616207143002) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980582645) (lf 7969660050658608447502) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 335897) (lf 3211529) (lf 118757188632596) (lf 335897)) (node (lf 15637749925) (lf 16107044869) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 9150566940944269787182) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563847118798918) (lf 124809334931478) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473615) (lf 3277113) (lf 792723698531827748) (lf 3288473615)) (node (lf 91277957880799342247591950) (lf 1080983766396960858) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843418129) (lf 138553901154406) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958125) (lf 15235219512) (lf 1958125) (lf 1958125))) (node (node (lf 10805780631) (lf 3424615) (lf 114361826410556) (lf 10805780631)) (node (lf 1405189058262794264) (lf 1116994970222805020) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 118211661586583) (lf 9372081008709192351820) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577312605488510992464) (lf 693631312589963276) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1297089471455625232) (lf 125351036682247) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8412634141899923931268) (lf 126455380754476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202833862871) (lf 9150621013826612281444) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114783959) (lf 96766553096206) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1646745) (lf 3277077) (lf 114359276273686) (lf 1646745)) (node (lf 11745452171) (lf 963872583899070522) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 131953878499386) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454243941) (lf 1022408385615937568) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027071633) (lf 3260743) (lf 14899511332) (lf 14027071633)) (node (lf 62125695688749) (lf 1080990363332509798) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556937) (lf 7896134307331279798330) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389533805) (lf 124809335324742) (lf 8389533805) (lf 8389533805))) (node (node (lf 50031738707979) (lf 3482023) (lf 1818686) (lf 50031738707979)) (node (lf 94905178124557991190806554) (lf 1080977167783411740) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288921) (lf 9150611994532729618510) (lf 6510288921) (lf 6510288921)) (node (lf 958547) (lf 990882087370522636) (lf 958547) (lf 958547))) (node (node (lf 11476983971) (lf 11543830572) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 9150548925446248644652) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 1022401787203895308) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933528) (lf 14899331086) (lf 1121531563521933528) (lf 1121531563521933528)))))) (node (node (node (node (node (lf 90119) (lf 1121530463204868280) (lf 990874391325884436) (lf 90119)) (node (lf 10773096719422698307588) (lf 981879285692973100) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7896134315035445444742) (lf 9298167914032467279916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 193520556703776) (lf 1022425976460066828) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 5033271307) (lf 3277079) (lf 6936696432321592819738) (lf 5033271307)) (node (lf 26941055131685) (lf 927853682350473292) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 117661435084876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454243881) (lf 1022431475360464928) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812111379) (lf 3440973) (lf 96768163708966) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 1135039056553410672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353737) (lf 9150512904345811009594) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315693613) (lf 1022435876628267088) (lf 7315693613) (lf 7315693613))) (node (node (lf 12550627475) (lf 3424627) (lf 118760409858116) (lf 12550627475)) (node (lf 1126003273486450858) (lf 1008923970718318620) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709622509721) (lf 9372026966613175435342) (lf 123709622509721) (lf 123709622509721)) (node (lf 811091) (lf 7305703363693911605260) (lf 811091) (lf 811091)))) (node (node (node (lf 1335443) (lf 139104664395965) (lf 999887088138846228) (lf 1335443)) (node (lf 10847144907794660253702) (lf 12482723845) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490512069) (lf 7600896323561772761134) (lf 13490512069) (lf 13490512069)) (node (lf 1013431976714698912) (lf 1022435872199081998) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 24740957921293) (lf 3326241) (lf 14765211674) (lf 24740957921293)) (node (lf 103915460059301) (lf 1080977169327194190) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967751) (lf 139651802185806) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835915977) (lf 1044959919126413348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1946361877) (lf 3408215) (lf 107763951239216) (lf 1946361877)) (node (lf 16174686353) (lf 1144008871808172060) (lf 16174686353) (lf 16174686353)) (node (lf 14698569875) (lf 8855446063959214129210) (lf 14698569875) (lf 14698569875)) (node (lf 8523751535) (lf 2056414) (lf 8523751535) (lf 8523751535))) (node (node (lf 33537319477261) (lf 3506557) (lf 14899871824) (lf 33537319477261)) (node (lf 174826577149998) (lf 1135030259721961500) (lf 174826577149998) (lf 174826577149998)) (node (lf 12765696388194831515674) (lf 9150621006130030886998) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1859795) (lf 999906878811570188) (lf 1859795) (lf 1859795)))) (node (node (node (lf 581639) (lf 140204511707358) (lf 8560136008302017871892) (lf 581639)) (node (lf 3825541157) (lf 14630838362) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 9150512897748741242926) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076771388835266596) (lf 1044959918052671508) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81605370723237347941498886) (lf 3408175) (lf 7674737335355692335136) (lf 81605370723237347941498886)) (node (lf 8707709974640019669132) (lf 1080981567373705302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 126458870415456) (lf 53331750412365) (lf 53331750412365)) (node (lf 893027) (lf 124809469362224) (lf 893027) (lf 893027))) (node (node (lf 1253401) (lf 3440993) (lf 990906279579484216) (lf 1253401)) (node (lf 101167016493206) (lf 16107044892) (lf 101167016493206) (lf 101167016493206)) (node (lf 12618104419007622332438) (lf 8043744298613848326220) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114718415) (lf 990873291277369356) (lf 17114718415) (lf 17114718415))) (node (node (lf 122056529363094) (lf 229381) (lf 122056529363094) (lf 122056529363094)) (node (lf 14161584323) (lf 1144052852273938460) (lf 14161584323) (lf 14161584323)) (node (lf 1135030266232520908) (lf 9298194960918998990938) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523817079) (lf 84671925010446) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1253511) (lf 3178765) (lf 84672461881366) (lf 1253511)) (node (lf 3154485291) (lf 16644087928) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 9298194936729743179822) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407277777063) (lf 1022407285701640218) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604689) (lf 3506491) (lf 846766894060372004) (lf 3288604689)) (node (lf 97318524477583) (lf 1080987064931844192) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461298454544) (lf 138555109113976) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1958115) (lf 124809469460540) (lf 1958115) (lf 1958115))) (node (node (lf 14563877013) (lf 3342697) (lf 1044957171957956668) (lf 14563877013)) (node (lf 16711622809) (lf 1008918473160097820) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 9150548944137946316878) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507191877809) (lf 6493974566855176880140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15100813457) (lf 131948911755271) (lf 15100813457) (lf 15100813457)) (node (lf 47834058006599) (lf 7527109346167288709164) (lf 47834058006599) (lf 47834058006599)) (node (lf 122610245099727) (lf 9372063007504822370404) (lf 122610245099727) (lf 122610245099727)) (node (lf 2039929) (lf 9529966606) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548883) (lf 1007675) (lf 693635710636474388) (lf 548883)) (node (lf 95119098552483) (lf 1116987273641295877) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466157489704943750) (lf 102266258800686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025212113) (lf 122055186735116) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10403029131) (lf 3195163) (lf 999887088541499418) (lf 10403029131)) (node (lf 33538393350181) (lf 1026932874152804428) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898083468) (lf 131955086458956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642313) (lf 124809469231136) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3422740499) (lf 3408207) (lf 11140579366) (lf 3422740499)) (node (lf 132503030849709) (lf 1135043454465704056) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855378520966094717072) (lf 8265105217603160948794) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177957) (lf 13959454800) (lf 16175177957) (lf 16175177957))) (node (node (lf 14698373275) (lf 3408249) (lf 127556503011396) (lf 14698373275)) (node (lf 1126002723126591642) (lf 1117010363385823260) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904298930329) (lf 8265123247394833252438) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023669) (lf 828739301411323916) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1089541) (lf 1139548161054572732) (lf 990882087907393556) (lf 1089541)) (node (lf 15503532199) (lf 13691314252) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 9150422825756193669166) (lf 14027399365) (lf 14027399365)) (node (lf 827491) (lf 16845488142) (lf 827491) (lf 827491))) (node (node (lf 81000834017446539126980612) (lf 3309861) (lf 7231916398394055458848) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1135020364721520718) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 126458199326806) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789388457) (lf 1022420480646676518) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10000416900) (lf 3178841) (lf 114361021104176) (lf 10000416900)) (node (lf 1378133375235407890) (lf 1080959575597105180) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 1531287650886631492) (lf 9298239979323086733370) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 7449927759) (lf 6493893502061884063756) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805797015) (lf 3408255) (lf 1044957173837004888) (lf 10805797015)) (node (lf 12685025441) (lf 1117018059967332380) (lf 12685025441) (lf 12685025441)) (node (lf 121510733373595) (lf 9298239994716249522262) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007157) (lf 114358605185036) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1630343) (lf 3260675) (lf 9932619796) (lf 1630343)) (node (lf 7046897705) (lf 15033491552) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 8265105211006091182126) (lf 13893198019) (lf 13893198019)) (node (lf 9003074085041039229124) (lf 1022405086409916438) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11745222795) (lf 3244337) (lf 999917875270189088) (lf 11745222795)) (node (lf 26941189349391) (lf 1135024762902249558) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 139653010145376) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007727) (lf 15235153968) (lf 1007727) (lf 1007727))) (node (node (lf 5972893719) (lf 3375461) (lf 1044956072177893432) (lf 5972893719)) (node (lf 135252279607446) (lf 918836583665713180) (lf 135252279607446) (lf 135252279607446)) (node (lf 122610110881991) (lf 9298122895628379537484) (lf 122610110881991) (lf 122610110881991)) (node (lf 1974385) (lf 5682272791614206427148) (lf 1974385) (lf 1974385))) (node (node (lf 1318945) (lf 112159112134684) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 102266124582956) (lf 1613893) (lf 1613893)) (node (lf 138553297944780) (lf 9372063002007264231514) (lf 138553297944780) (lf 138553297944780)) (node (lf 8523800663) (lf 990879888481452046) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1253509) (lf 3162383) (lf 87970996813846) (lf 1253509)) (node (lf 3959775243) (lf 16912523388) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082829) (lf 112162668904506) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143297191) (lf 1022425977399590938) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715087) (lf 3309887) (lf 107763145932836) (lf 10805715087)) (node (lf 792729753094504590) (lf 1080989263820882020) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 132505178595533) (lf 7896125300132025040954) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859787) (lf 108858295500862) (lf 1859787) (lf 1859787))) (node (node (lf 7969822190145161576596) (lf 3506539) (lf 1044943972181000254) (lf 7969822190145161576596)) (node (lf 34638710399003) (lf 1135019264605519900) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 9150566958536455831630) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919587504) (lf 990879888347234316) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1335331) (lf 138547391594524) (lf 1335331) (lf 1335331)) (node (lf 56630151012419) (lf 8855274919476792344620) (lf 56630151012419) (lf 56630151012419)) (node (lf 14967070927) (lf 9372063008604333998182) (lf 14967070927) (lf 14967070927)) (node (lf 13872496543863466033208) (lf 108861181181966) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1335429) (lf 2056379) (lf 84672327663636) (lf 1335429)) (node (lf 8412490009117514285188) (lf 11678031918) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 119858445107246) (lf 5973286983) (lf 5973286983)) (node (lf 123710025113761) (lf 1022398488803180558) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11476787339) (lf 3440925) (lf 96767358402586) (lf 11476787339)) (node (lf 59927477755949) (lf 1135019265209892940) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535523106831) (lf 117661569302606) (lf 44535523106831) (lf 44535523106831)) (node (lf 108807751488355205353373736) (lf 1022413883442593828) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161191059) (lf 3260753) (lf 8560118009296671146032) (lf 14161191059)) (node (lf 16174686383) (lf 11543085084) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 9298122885732774887482) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 1044959922616074328) (lf 16980484325) (lf 16980484325))) (node (node (lf 18143888236565) (lf 3506553) (lf 14765572166) (lf 18143888236565)) (node (lf 68723570860061) (lf 1026940568519524380) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117012018962432152) (lf 9371927891819419615318) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2007219) (lf 7969840193544191967244) (lf 2007219) (lf 2007219)))) (node (node (node (lf 565253) (lf 1720444884832141422) (lf 7674638249566820237332) (lf 565253)) (node (lf 15503581351) (lf 13825531982) (lf 15503581351) (lf 15503581351)) (node (lf 15638077641) (lf 7896125293534955274286) (lf 15638077641) (lf 15638077641)) (node (lf 1892579) (lf 1022408384810631188) (lf 1892579) (lf 1892579))) (node (node (lf 918813498284261508) (lf 3309863) (lf 7969822190140798730272) (lf 918813498284261508)) (node (lf 130304007577741) (lf 981902375571374166) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532684431) (lf 139652339056726) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905372803241) (lf 1022435873809694758) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10256777027746147745798) (lf 3391835) (lf 127555160834096) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 12482723868) (lf 12550824099) (lf 12550824099)) (node (lf 1531287650483863572) (lf 9372080998813587701818) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 7449731119) (lf 78074720927756) (lf 7449731119) (lf 7449731119))) (node (node (lf 14966595735) (lf 3539327) (lf 1818844) (lf 14966595735)) (node (lf 12617973920) (lf 1117019159478976540) (lf 12617973920) (lf 12617973920)) (node (lf 9224371956933029675162) (lf 9372081014206750490710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566565) (lf 14765096972) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 204817) (lf 3514795) (lf 990906277163565076) (lf 204817)) (node (lf 15637749927) (lf 15301927012) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 9371909855430677545006) (lf 14698504331) (lf 14698504331)) (node (lf 9003074083391570215076) (lf 1022425977131155478) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187857) (lf 3178809) (lf 14899478560) (lf 1187857)) (node (lf 34637770743847) (lf 1026940568519524357) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843418185) (lf 139653278580836) (lf 62127843418185) (lf 62127843418185)) (node (lf 811051) (lf 1022435875017654328) (lf 811051) (lf 811051))) (node (node (lf 3825475609) (lf 3506533) (lf 107764756545596) (lf 3825475609)) (node (lf 171531867463720) (lf 1008908577555300380) (lf 171531867463720) (lf 171531867463720)) (node (lf 119311441649815) (lf 9371954907919625748556) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129722695729) (lf 5903651734897633214476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10625756950164750401552) (lf 119855693643804) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907840311491) (lf 119858310889516) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202833862875) (lf 9298240000213807661152) (lf 140202833862875) (lf 140202833862875)) (node (lf 16712130775) (lf 91268994875406) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1384593) (lf 3326223) (lf 103364159832086) (lf 1384593)) (node (lf 11611234443) (lf 17046683655) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 123157785346106) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076843046387410583718) (lf 1044959918455324698) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456909) (lf 3227973) (lf 122060555976740) (lf 11879456909)) (node (lf 1071953480082833550) (lf 1135032458745249797) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 132506252353743) (lf 9150503897146556252218) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224444023323630321834) (lf 15235317828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 32437539397643) (lf 3408241) (lf 122060286918718) (lf 32437539397643)) (node (lf 94905178124558541550665754) (lf 1008919572671741980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769431) (lf 8855446074954330406990) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085497268139327664) (lf 6936714439023520940044) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11208532131) (lf 139646432673799) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 9298077842039919706156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114587351) (lf 1022395190134030348) (lf 17114587351) (lf 17114587351)) (node (lf 136905641238745) (lf 122060555796494) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1597575) (lf 1711436586065756220) (lf 720657308400746516) (lf 1597575)) (node (lf 1368103) (lf 1008901983103090734) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 131953073193006) (lf 7047028805) (lf 7047028805)) (node (lf 123709622460577) (lf 1022413881966198798) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7453250302387237781643) (lf 3178785) (lf 10335272986) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 1026933973664432206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551566) (lf 126457662455886) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 128108608659625) (lf 1022425978070679588) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12013756563) (lf 3424597) (lf 891809487940730928) (lf 12013756563)) (node (lf 11879686289) (lf 1008900880973791260) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 8855419042361449857082) (lf 14698602707) (lf 14698602707)) (node (lf 16980484269) (lf 1802339) (lf 16980484269) (lf 16980484269))) (node (node (lf 33537051025429) (lf 3391869) (lf 999917878491414608) (lf 33537051025429)) (node (lf 139100906021037) (lf 1135026961187029020) (lf 139100906021037) (lf 139100906021037)) (node (lf 1558312547387064394) (lf 9371954913417183887446) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2023603) (lf 103363488743436) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1613957) (lf 14093884496544902529086) (lf 101165002326036) (lf 1613957)) (node (lf 3288670247) (lf 14362402902) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 7896134300734210031662) (lf 6107537483) (lf 6107537483)) (node (lf 57731139018789) (lf 1022425976996937748) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3457325) (lf 8560136014899087638560) (lf 1171471)) (node (lf 6936768500368374268044) (lf 1035945570965700694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 136354072559706) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150634525732254580904) (lf 1022418282294476848) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1237139) (lf 3539291) (lf 1044936275599540280) (lf 1237139)) (node (lf 12416508055) (lf 14630469660) (lf 12416508055) (lf 12416508055)) (node (lf 12618104419557713788998) (lf 8412643151291691417676) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16175194287) (lf 6936642381429482881036) (lf 16175194287) (lf 16175194287))) (node (node (lf 14966546575) (lf 138547525812229) (lf 14966546575) (lf 14966546575)) (node (lf 1597507) (lf 1135039055815114780) (lf 1597507) (lf 1597507)) (node (lf 123709890977997) (lf 8486529214475047567450) (lf 123709890977997) (lf 123709890977997)) (node (lf 16712114405) (lf 990873291411587086) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 598057) (lf 3227913) (lf 122060555845652) (lf 598057)) (node (lf 12416589993) (lf 16107217008) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 9298140893534214635566) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118798886) (lf 124809469149206) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957263) (lf 3309881) (lf 8560081973902582349860) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 1117012562409111557) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192777) (lf 139653412798566) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941731) (lf 1022425979681292348) (lf 1941731) (lf 1941731))) (node (node (lf 12416393367) (lf 3457383) (lf 999917877149237308) (lf 12416393367)) (node (lf 1515689) (lf 1135009369000722460) (lf 1515689) (lf 1515689)) (node (lf 135804653068487) (lf 8043744299713359953998) (lf 135804653068487) (lf 135804653068487)) (node (lf 13577312605488510992432) (lf 7674539165976971395084) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10625756950164750401552) (lf 125353386082332) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026930679425286276) (lf 131952938975276) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101321431) (lf 9298194966416557129828) (lf 15101321431) (lf 15101321431)) (node (lf 2089207) (lf 101164599672846) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1646761) (lf 3293461) (lf 118757322850326) (lf 1646761)) (node (lf 12550758563) (lf 1008908580172857402) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629957) (lf 136351925076026) (lf 130306960629957) (lf 130306960629957)) (node (lf 66527500755045) (lf 1022413883174158368) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027202705) (lf 3293511) (lf 127554355527716) (lf 14027202705)) (node (lf 62125695688745) (lf 1080990363466727526) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579145) (lf 8043708259921224646714) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194637) (lf 124809469542470) (lf 7584194637) (lf 7584194637))) (node (node (lf 10404224881745549475850) (lf 3506545) (lf 15570108478) (lf 10404224881745549475850)) (node (lf 103916399648939) (lf 1117005965339246620) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 9150621001731984375886) (lf 8120901705) (lf 8120901705)) (node (lf 958515) (lf 999889286625263628) (lf 958515) (lf 958515))) (node (node (lf 12013854883) (lf 837764097616855084) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 9298122878036193493036) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332287299617) (lf 1022405085738827788) (lf 53332287299617) (lf 53332287299617)) (node (lf 1121531563521933496) (lf 127552879132686) (lf 1121531563521933496) (lf 1121531563521933496)))))) (node (node (node (node (node (lf 155659) (lf 1024123) (lf 82473304375316) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1026915281966759980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 8855464070661142249516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1585320401054597152) (lf 1022431474018287628) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1812062219) (lf 3293463) (lf 720660606935629850) (lf 1812062219)) (node (lf 26941055131661) (lf 963882479369502796) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 119860458373196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642341) (lf 1022435873407041568) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3422724115) (lf 3457357) (lf 8560118003799113007142) (lf 3422724115)) (node (lf 11216124826914795094032) (lf 1144046255204073477) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353681) (lf 9298086856935755857978) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389501005) (lf 124809335406672) (lf 8389501005) (lf 8389501005))) (node (node (lf 14698111123) (lf 3506547) (lf 122060556238916) (lf 14698111123)) (node (lf 1126003273486450842) (lf 1026938369496236060) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136903762043081) (lf 9298276019115222040654) (lf 136903762043081) (lf 136903762043081)) (node (lf 811059) (lf 7674638245168773726220) (lf 811059) (lf 811059)))) (node (node (node (lf 1597587) (lf 139104127525053) (lf 8560009907512451268628) (lf 1597587)) (node (lf 11342766243) (lf 12483338298) (lf 11342766243) (lf 11342766243)) (node (lf 14027399367) (lf 7896044228741662457902) (lf 14027399367) (lf 14027399367)) (node (lf 1013431976446263456) (lf 124809334865934) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 42334217805837) (lf 3178789) (lf 14899429402) (lf 42334217805837)) (node (lf 95119232770189) (lf 1117005965339246597) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 119861129461846) (lf 114912858267791) (lf 114912858267791)) (node (lf 136904835915945) (lf 15235055652) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10182728842672787832836) (lf 3424599) (lf 7969885249331675054128) (lf 10182728842672787832836)) (node (lf 8855234388183685070992) (lf 11677319196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 981902380672499858) (lf 9298167921729048674362) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584211023) (lf 15571116136) (lf 7584211023) (lf 7584211023))) (node (node (lf 33537050976269) (lf 3539325) (lf 127557308317776) (lf 33537050976269)) (node (lf 174830805049402) (lf 1144037459110920220) (lf 174830805049402) (lf 174830805049402)) (node (lf 122610379350219) (lf 9298194958719975735382) (lf 122610379350219) (lf 122610379350219)) (node (lf 1859763) (lf 107761535320076) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1171591) (lf 1148555360443678942) (lf 103364025614356) (lf 1171591)) (node (lf 7046766629) (lf 15033171973) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 9298086850338686091310) (lf 13758980291) (lf 13758980291)) (node (lf 134705812644037) (lf 15234924564) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 96216999387275) (lf 3440943) (lf 108862389141536) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 1117010363385823237) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 131956428636256) (lf 62127843434573) (lf 62127843434573)) (node (lf 893003) (lf 1044959919931719728) (lf 893003) (lf 893003))) (node (node (lf 1677910037) (lf 3473761) (lf 114361557975096) (lf 1677910037)) (node (lf 135252279705766) (lf 16643981340) (lf 135252279705766) (lf 135252279705766)) (node (lf 122610110882003) (lf 8412679180088710447180) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114718383) (lf 999880490532110348) (lf 17114718383) (lf 17114718383))) (node (node (lf 122056529363086) (lf 1089564) (lf 122056529363086) (lf 122056529363086)) (node (lf 13624729795) (lf 95669054717996) (lf 13624729795) (lf 13624729795)) (node (lf 123160135155916) (lf 9298239996915272777818) (lf 123160135155916) (lf 123160135155916)) (node (lf 8121147495) (lf 6493974567954688507918) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1384583) (lf 3195149) (lf 6789122477532624715798) (lf 1384583)) (node (lf 3959791659) (lf 16643981319) (lf 3959791659) (lf 3959791659)) (node (lf 12249124496039062568972) (lf 9298239972726016966702) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 135805324288167) (lf 1022413882771505178) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436088337) (lf 3522875) (lf 103365099356196) (lf 5436088337)) (node (lf 131403519221927) (lf 1117015860944044039) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553901350691461164236816) (lf 139654620758136) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056431) (lf 1044959920737026108) (lf 2056431) (lf 2056431))) (node (node (lf 12416458905) (lf 3359083) (lf 14899707964) (lf 12416458905)) (node (lf 16711622825) (lf 1026932871938015260) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 9298122896727891165262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057660081) (lf 6936696424625011425292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1843361) (lf 136347495137285) (lf 1843361) (lf 1843361)) (node (lf 56630151028807) (lf 7896044227642150830124) (lf 56630151028807) (lf 56630151028807)) (node (lf 140202699612375) (lf 9298240003512342544486) (lf 140202699612375) (lf 140202699612375)) (node (lf 66527500640313) (lf 107761669537806) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072827) (lf 7674539170375017906196) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1116987274514333740) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 112161863598126) (lf 1646665) (lf 1646665)) (node (lf 123710025212065) (lf 124809469067276) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11476770955) (lf 3244315) (lf 87971265249306) (lf 11476770955)) (node (lf 26941055082509) (lf 1035940073407561804) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 136353133035596) (lf 1695823) (lf 1695823)) (node (lf 66528037642281) (lf 1044959918857977888) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3440975) (lf 118758396592166) (lf 10134659219)) (node (lf 11879702697) (lf 1144050653250650117) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906966672) (lf 8412679170193105797178) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980517101) (lf 15235416144) (lf 16980517101) (lf 16980517101))) (node (node (lf 120409073868947) (lf 3424633) (lf 114362497499206) (lf 120409073868947)) (node (lf 1548349) (lf 1135024762163740700) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570696) (lf 8855419057754612645974) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056437) (lf 990893082486964236) (lf 2056437) (lf 2056437)))) (node (node (node (lf 106501) (lf 1139548160517701820) (lf 90169885884436) (lf 106501)) (node (lf 11745419427) (lf 13825064965) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 9297996778346138517550) (lf 14564270277) (lf 14564270277)) (node (lf 843875) (lf 1022401787740766228) (lf 843875) (lf 843875))) (node (node (lf 81000834017453136398098436) (lf 3162407) (lf 7305703374689027883040) (lf 81000834017453136398098436)) (node (lf 130304007577765) (lf 1144027563506122757) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 131955757547606) (lf 113813078204559) (lf 113813078204559)) (node (lf 136904835899593) (lf 1022424878693253158) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10201768068) (lf 3227993) (lf 118759067680816) (lf 10201768068)) (node (lf 1532083) (lf 1116988373152940060) (lf 1532083) (lf 1532083)) (node (lf 1531272257321074708) (lf 9372026955618059157562) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 7449927727) (lf 7674485122781442850828) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805797007) (lf 3441023) (lf 14899937368) (lf 10805797007)) (node (lf 12416589985) (lf 1135032458745249820) (lf 12416589985) (lf 12416589985)) (node (lf 122610245066907) (lf 9372026971011221946454) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389599349) (lf 990910674673270796) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 139271) (lf 3416479) (lf 990899680093700116) (lf 139271)) (node (lf 11342766245) (lf 15301640197) (lf 11342766245) (lf 11342766245)) (node (lf 14698537163) (lf 8855401021365870575662) (lf 14698537163) (lf 14698537163)) (node (lf 9003074085041039229092) (lf 1022407285433204758) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13892706443) (lf 3309873) (lf 118757993938976) (lf 13892706443)) (node (lf 34637904994343) (lf 1144031961552699397) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412305) (lf 131956697071716) (lf 53331750412305) (lf 53331750412305)) (node (lf 909387) (lf 16845766704) (lf 909387) (lf 909387))) (node (node (lf 2214797333) (lf 3391845) (lf 14765457464) (lf 2214797333)) (node (lf 135251876954262) (lf 927843783054671900) (lf 135251876954262) (lf 135251876954262)) (node (lf 135804653084887) (lf 9371909871923351961676) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129856913489) (lf 990874390789013516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 53328528777241) (lf 112159246352412) (lf 53328528777241) (lf 53328528777241)) (node (lf 5167980613) (lf 112161729380396) (lf 5167980613) (lf 5167980613)) (node (lf 138553499295948) (lf 9372081016405773746266) (lf 138553499295948) (lf 138553499295948)) (node (lf 7986798679) (lf 87970459942926) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1384581) (lf 3211535) (lf 96767089967126) (lf 1384581)) (node (lf 11745468587) (lf 16912449543) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 113262180548666) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805189808295) (lf 1022431474957811738) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456911) (lf 3350935) (lf 990906278237306916) (lf 11879456911)) (node (lf 1071953480082866342) (lf 1080989262411497479) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 114912858316945) (lf 8043699252721969889338) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859755) (lf 14898978878) (lf 1859755) (lf 1859755))) (node (node (lf 1269787) (lf 3539307) (lf 13288128574) (lf 1269787)) (node (lf 34638576115755) (lf 1144026463994478620) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 9298140911126400680014) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 999887087601975308) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2617548835) (lf 138547525812252) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 9371783753541599313964) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114587355) (lf 9372081023002843512934) (lf 17114587355) (lf 17114587355)) (node (lf 113643491687329514818043960) (lf 114358739402766) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 6493974571253223391252) (lf 1597573)) (node (lf 1026913085091496068) (lf 927837189810274350) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028807) (lf 123156980039726) (lf 7047028807) (lf 7047028807)) (node (lf 123709890961617) (lf 1022401787338113038) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624270987) (lf 3473693) (lf 101165404979226) (lf 13624270987)) (node (lf 33538124849165) (lf 1144026463994478597) (lf 33538124849165) (lf 33538124849165)) (node (lf 43435743043599) (lf 119860592590926) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789404901) (lf 1022418281489170468) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403111059) (lf 3342673) (lf 101166881374256) (lf 10403111059)) (node (lf 132503030849681) (lf 918828887084204060) (lf 132503030849681) (lf 132503030849681)) (node (lf 712787) (lf 9371909862027747311674) (lf 712787) (lf 712787)) (node (lf 15906676941) (lf 14496325720) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888236557) (lf 3187075) (lf 14899789894) (lf 18143888236557)) (node (lf 68723570745373) (lf 1035947767908483100) (lf 68723570745373) (lf 68723570745373)) (node (lf 9150593986187843141784) (lf 8486511197877514797142) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056439) (lf 990895281510252556) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1155205) (lf 14093884496544902529086) (lf 96766955749396) (lf 1155205)) (node (lf 8486285992611741450374) (lf 14362001413) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 8043699246124900122670) (lf 15638143177) (lf 15638143177)) (node (lf 1859779) (lf 1022413882368851988) (lf 1859779) (lf 1859779))) (node (node (lf 7527046280383705464964) (lf 3375405) (lf 101165807632416) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 1008923970718318599) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 123159932829786) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150666052579048063176) (lf 124809335062566) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1252047977019793414) (lf 3440987) (lf 999902483717783608) (lf 1252047977019793414)) (node (lf 12550824083) (lf 13690830876) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650886516756) (lf 7896134317226884448332) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 16175194343) (lf 5682263784414951669772) (lf 16175194343) (lf 16175194343))) (node (node (lf 14966595727) (lf 113258757996549) (lf 15571058792) (lf 14966595727)) (node (lf 12617908384) (lf 1135033558256893980) (lf 12617908384) (lf 12617908384)) (node (lf 9224371956933029609626) (lf 8855446081551400173658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1024117) (lf 14899314700) (lf 1024117) (lf 1024117)))) (node (node (node (lf 335889) (lf 3383707) (lf 114359142055956) (lf 335889)) (node (lf 11879653541) (lf 15435874309) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 8412697177994545545262) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 1022431474689376278) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 3211577) (lf 127554087092256) (lf 1140973581)) (node (lf 34637770711055) (lf 1035947769988956250) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 131956831289446) (lf 62128917192781) (lf 62128917192781)) (node (lf 614443) (lf 124809469427768) (lf 614443) (lf 614443))) (node (node (lf 5972959257) (lf 3359079) (lf 108864268189756) (lf 5972959257)) (node (lf 1405189058262794264) (lf 1026922976333217820) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804250415255) (lf 9298194953222417596492) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129722499121) (lf 6493947545257412608012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1297089471455658008) (lf 123154362794012) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 125907840344261) (lf 123156845821996) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321435) (lf 9372026976508780085344) (lf 15101321435) (lf 15101321435)) (node (lf 2040055) (lf 7674638246268285353998) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1646737) (lf 3178773) (lf 107762206408726) (lf 1646737)) (node (lf 11745452195) (lf 17046757502) (lf 11745452195) (lf 11745452195)) (node (lf 130306960662733) (lf 125356808634426) (lf 130306960662733) (lf 130306960662733)) (node (lf 9076870067985174806694) (lf 15234973722) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 3162439) (lf 1044956070835716132) (lf 14026940557)) (node (lf 1071952929991475342) (lf 1135032459349426276) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085573265) (lf 9298077849736501100602) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941613) (lf 1022431477910601798) (lf 1941613) (lf 1941613))) (node (node (lf 50031738724379) (lf 3441009) (lf 14496235582) (lf 50031738724379)) (node (lf 94905178124558541550600218) (lf 1026933971449659420) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288969) (lf 9298167932724164952142) (lf 6510288969) (lf 6510288969)) (node (lf 974965) (lf 7231862344203410636812) (lf 974965) (lf 974965))) (node (node (lf 11476967587) (lf 11543085061) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 8043744281021662281772) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587343) (lf 1022398488668962828) (lf 17114587343) (lf 17114587343)) (node (lf 136905641107641) (lf 14765113358) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1204363) (lf 1711436586065690684) (lf 7674566191972782178324) (lf 1204363)) (node (lf 10846892702916925472774) (lf 1116988373152940037) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 136351119769646) (lf 5973352521) (lf 5973352521)) (node (lf 1013431976714764496) (lf 1022420479036063758) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 3211553) (lf 107762474844186) (lf 1155085)) (node (lf 97318390292645) (lf 1035941172919189582) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920480632667160590) (lf 131955220676686) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 136905372803303) (lf 1022431475628900388) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161240211) (lf 3473749) (lf 120958090723376) (lf 14161240211)) (node (lf 16174686381) (lf 1080958476085461020) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 9150566947541339553850) (lf 14430134467) (lf 14430134467)) (node (lf 15906480301) (lf 1859804) (lf 15906480301) (lf 15906480301))) (node (node (lf 33537051025421) (lf 3416479) (lf 118761215164496) (lf 33537051025421)) (node (lf 16980091053) (lf 1144034160575987740) (lf 16980091053) (lf 16980091053)) (node (lf 1558312547387064346) (lf 8486529212276024311894) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2056419) (lf 9395748876) (lf 2056419) (lf 2056419)))) (node (node (node (lf 122887) (lf 1148555360443678942) (lf 7969840197942238478356) (lf 122887)) (node (lf 3825541159) (lf 14630469637) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 8043708253324154880046) (lf 6107553867) (lf 6107553867)) (node (lf 107598678076773038304280644) (lf 1022431474555158548) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 43433863553039) (lf 3506477) (lf 103364830920736) (lf 43433863553039)) (node (lf 8707709976289488486564) (lf 1035945568885194759) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 138553095848026) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9150666052579047833768) (lf 882802290632196144) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14429642899) (lf 3318163) (lf 12348538936) (lf 14429642899)) (node (lf 16577405079) (lf 15033171996) (lf 16577405079) (lf 16577405079)) (node (lf 12618104419557713788950) (lf 8486430127586663841868) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114718439) (lf 666609714825691148) (lf 17114718439) (lf 17114718439))) (node (node (lf 14966513807) (lf 139647037456389) (lf 14966513807) (lf 14966513807)) (node (lf 4765294659) (lf 1144046255204073500) (lf 4765294659) (lf 4765294659)) (node (lf 139103322218715) (lf 9150612001129799385178) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549861) (lf 81373390077966) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 79791760605869320014184452) (lf 3260681) (lf 14765162516) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 16107044871) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386436) (lf 8855446057362144362542) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108202919607636519910162470) (lf 1044959918186889238) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 2214731789) (lf 3359035) (lf 96768029491236) (lf 2214731789)) (node (lf 91277957943849737030778894) (lf 1135026961791287386) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192721) (lf 136355548954736) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056429) (lf 1022431477239513148) (lf 2056429) (lf 2056429))) (node (node (lf 14563877015) (lf 3506535) (lf 118759872987196) (lf 14563877015)) (node (lf 1515673) (lf 1144016568389681180) (lf 1515673) (lf 1515673)) (node (lf 122609976533143) (lf 8412679181188222074958) (lf 122609976533143) (lf 122609976533143)) (node (lf 111225344864161882050265136) (lf 990876589812301836) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1319065) (lf 126452763508764) (lf 1319065) (lf 1319065)) (node (lf 1026932878448541828) (lf 136350985551916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140202833862863) (lf 9371981942711529554020) (lf 140202833862863) (lf 140202833862863)) (node (lf 16577781975) (lf 7674692289463813898254) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7379454317793767374980) (lf 3162391) (lf 14765178902) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 1080966174210916410) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 138550948364346) (lf 121509793800333) (lf 121509793800333)) (node (lf 57731273498665) (lf 1022418281220735008) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7674638256168252850316) (lf 3342663) (lf 6789194543922755797030) (lf 7674638256168252850316)) (node (lf 62125695688721) (lf 1117019160485757030) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353741) (lf 8265069188806141919290) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194605) (lf 1044959921408114758) (lf 7584194605) (lf 7584194605))) (node (node (lf 10404368996933625331722) (lf 3539313) (lf 108864805060676) (lf 10404368996933625331722)) (node (lf 103916399648923) (lf 1135020364117164060) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048137830297584074776) (lf 9298194954321929224270) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 974947) (lf 90169349013516) (lf 974947) (lf 974947))) (node (node (lf 8338730055520019054755) (lf 918828890909671468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 9371909854331165917228) (lf 127007486173379) (lf 127007486173379)) (node (lf 193520556769360) (lf 1022407284762116108) (lf 193520556769360) (lf 193520556769360)) (node (lf 1121531563521802424) (lf 5903633724897170210836) (lf 1121531563521802424) (lf 1121531563521802424)))))))
set_option maxRecDepth 524288 in
private def p41315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8437386e5043a150c3a1873d0e8e336466f8ce70c5e1f2c3368cb10fc607ac1a08eed197a14743d592931de23392949c7ad0f96202439086fb106a26a442b922193362062909c84f126a4732778c7bf19a219ec778865c8cdb150c3a18cd90e8e339c3e588090c5e1d246508721043a0fbc3364ef18a861d1c673874319b21f2c7784631901218c20f5c1eb1dda17a465e4eed8a32150c3a18cd90e8e339c3e588090e423bb42a1874719ce1d24650843f101216723aac7cb10121c843aa51738f7e193a8b7c59d08ca3bbe7778932a2db26a4777c9ab12013bb691089348eab26b441a41eb8a861d0c66c874719ce1f2c317873d19be0b9c1758a690e421b9436d821d14ca3bb465e87550a2a1e4c3d485210a3e0d240158eef0ad605ac778865d0cf219ec668864f0c9a084c21783d90b3201fc058850103d603fa778c8090e4218c2777c5430e92328421f874319b21d1c67387cb101218bc390821d07c619844ac884f126a16723aac7cb101218bc3aa4eed8f96202431787210a3a1d562b683e30cdb1984318c95b10a226bc41a454394d208dc2a1873f19ce1d04650873719be1f8433686650cae307c10e8eef19621bac37486e70dca29a45328631074631f41978349071a0d7c0c481850056147c1e585690ada10bc2ee85988c632024390913b25261c84658880914ce0b7c16c82fb05fa2f7c3aa8eed107626b442789690db218b43184eed887e125c65e85e922d518c63188ef11dda105c34883f511ee2582779c6eb0dce0cbc779513b8dd61b9c134826518fa2f7c197839907093bbe39f8ce70f9a20243a08ca10e6e337c33686650e4208747778329065e31f413483a3252e20f405e89a9135a215c427894111c20dec0b781c1039a079c66484cd0c093bce94d83849ddf1cfc67387cd10121d04650873719be1c84952883d135a26c44278853126a25a446492a718fa09a494b82d905f62f7c3aa8eef1de61b62777c49722dd150e39f8ce710121d04650873719be19b43328c1f0e4208745338a6302620cf41a0814319621f3494f80bf254a20f44d689af1362213c428885311c224d44b4892711924a9c63e826905b20be417d82fd17be3bbc3aa86d9092e45b489d85430846056446d475585f21bac37386db0df61bf43aa87570df23394647917319a20e7c90987bf08f220c2777c7871dde0dcc0da838f07614a9e3a08ca10e7e339c40486eb0dce0e340c6816f197a146c21f85a4a54b202437586e7074631f41c68385031a05bc1c7839b073232f46728bdf0a361c242cf881f254724cc950c9ab13354a7e39086eb0dce4a5c63e838d037606e47fd529d92f6232294dc2fb25330e645ef5297901209a41d182df107a4a56464897b13614a4e4648853136220ea948c7d706c2200246dc35900be236c42fc97110bd4a3e19987ab02360d22946c3c1080d4a2e025866505ce08da944c03b049e07d410b40b3806e0ac40595287829e041409381d710f24a164cc889e830714742da41818306001c0c0528381be074a08ac11502261eaa097c039025d46fe3f091bea503151c2a787aaa18b105420f90c4a4ff18d433686f4a4fb07d410a527b809a0f1c2228404a4f3012c1378271046d49de128824f057d49d638b87110d7549ce2128427090549c640a82730de949be0b5843724d149b63a0926b888a1bd2934c04b04a601fa094c1110251499e1248352a4cb04440b18128a4c709bc38f926188921bd22aec55d0ab21eaa92fc4270946144292ec04d085601fa92dd0d70eb2432a92cc2b724a9495e92a80b50e3e0afa92ac0370165494e4cc88a880030024002800100be0fc442c88f7932e23da928c8110fa2492a927c4fb00fd493642b899b1041492e3a38840a4930de43c485a2a48f203c38a87bf105549161b3836900fd490e1b083b4a48310d403f523f831a485291ec10f025948ee1e887b9014e18b4322895110a248e645d8905053a1b5c233523780e6164291ac9090db221544b652338a2e15c429e52318e921302917c187031600aa8ebc51d1026475c2dd8453080d48b64d588dea4570cc41ae8227068d48a60ef81390391489e0f180fea44b47c42ff522393562502910c8350a1f213c4d645098a1201dc287521f8286072a90ec4c5087611928edc39b23b5486e3d485baa43309f413f91c1a38216ea90bc4c50c09485640a827307320e2214ec70b0539484e38e839f0585484640483a30e6609a441d920fa3ce0dda906c32f241720541cd882b24131b8c1c25207873e0eca902c0bd0381480e31683d10f72119c322809f04020b12900c5710bfd47fe319864ca3fb220c4c48870a3f71f8c3d551f9902611242dc51f790121cc421f88350f0216728fac42f0ff547ce19787aaa3e3471c4a051ef901e20b28f6c8130a3a179422785b2a3d7204c28e85e5089e16ea8f4c815065e0e128f3c9ad23cb267c470429d814e0a728f1c32f04f20e128f0c4c50bfd477e21886bea3bb2024499893510ae213c4cd89ad10321b0c41a51db902a06348ecc32f070d475e227851d0b75475636c91d3935a47464cf8968a39f204442251cd9016472e28c859ca3930f0421287bd07b9471e4d589a8a38b16e43d4838aa38716e48e0c5230a4a00aa8dfc6350e8608d433b51bd878e10328ddc7dd108d1ae621d83ef09311ade35b807d0d71) (q (ReplayFast.packedGroup 6 0x294673895b04120b7c32f884b18fa0d545ef8851183e09941168227065e336441a8385071a18bc65e838f030a062401588211336215c4ab89670cba1b6421f843d1942323c39d8cdf0cf633441ea865090a308a40f5484b85be029467381eb07464a5a32fc1eb014a339c16f854319ca1bac36d87090df62f7c66f92770e7a0e6460f83a318f90b7e36d86e503d60954127854319ca08240528ce712b6201c39086eb05be1c245ef9277071e20dc40e8497a54226a21aac39924ed0b7e36d86e503d60954127854319ca08240528ce712b6201c12887210dd620dc4d488571336206c1c782bf17be0b661cb8b4684131eb43da864f19a102962a18ce503d6093c12a825304a208e403e807900ea08740528747183e44ec3ee873919be1bec39f8cd90e8a328440387210dce1b9436d8a6905b2082433d8cd10c9e19443ca928d0692050c658859507de449c2b88cc90bc6210a104c62f10a2082216cc7dd0e7e3364317873919be1bec3a38c1f0e8a328440387210dd61b9436d8a6905f643941698bdf071e0b04463820912b2213c4b486d9087e10ec65e8c8f0bde02c40698ff884131f74317865d0cbe1f3c1f18cb1028617d41a481f18f5215b2052c7dd0e7e3364317873919be1bec3a38c1f0e8a328440387210dca1b6c531913b014a31f410482fb21ca0e3c16c82df118e44f4874835511ae212c454820503e20dcc47088e3109e214c4ac896b0cbe125c36c48c78c5e1bec403867b19a2193c3ca87ad0692206c0a1899b1962215c3e783ef12ae198216cc6fb100e231a104c8072242444486d82d90cf60d5446288d7109e212c47088a9041608241c981f106e5029689d87210dd61b9c5328a6714c60cbc95b8ef3071a0e3c1cc912122220b645ef8b4702521a0c461903310ae054445b88db014a0a6a463c8c3118a215c427899b11c2206c3be83728a8707ac37586db0a8607ac463892919ce256e3e5822d19b124a646387c30e7e33643e78cb10dce17d442148c783d6093c12a917319a21c1431682510e42087494a8ce70e8a1ce43a3873f1942337c60f8cd904ca0bec4948ec90cba21464ab895912b6215c427885112e625a4463875f0db2124c16d52978452307a94ac80903d6093c12a917319a21c143168721043a08a41168c1f19b209949578c7d07464a5c41e9295135a26bc17d884f10a2337c4b4895b0e761b64330849719414abe197839b256d1d564c8895a8a872f7c1cf92768523099417d82d883d707ac2a18cbd0522307c11887490e8e3284673843f0ea9484e318865c925319e433d917319a11d5666c92130ea919061cd83848523150c65e821d0522339c4948640a3a3474436c49298e7e33643178745194210fc39c8cdf10161c8489d8929109e25a436c86ff0df61be45ef8ce519a24aae1cf9246925318bc4ac85f519621f3c419c3ef0cc119061488ce70fba190214ac95d12f624a2148c1eb1de2150c65e880b03fa07d4390821d0522328439d8cdf25560e3c41986d7255e4a5494d8294a55f07ac778821d03ea07f42a18cbd10160a44650873b0e824aac41986c7071e33643aa884f133a0e8c63e929387364a4a955ccdf21ca1c8489d92b718fa0e8c94a50e58dd61b6c17c82fb25553bc63e58ef090670e3c2a18cbd0e4220cc14ac29518f920ce0f58ef10e42150c65e92af17be07ac0fe862f04ca4aea148c543197a10fc40581eb03fa07d4390821d1066337c39b8cd90c5e1f2c9598bdf04ca0a4487292bb18f94a5641e929505b14aee40587210dd61b9c1cd838d19ca05bc38485a125731b6449c897b12d543961c78295a5622d1a148c2650e424adc63e83a3107a26b44d8884f10a625a446486d905b20a5414890e4a56f1bac3738384a5671cdc66c87210dd61b6c95992b5863e0afa959c7cb087e4abe9578b46a563202c13483a302ee483e907883ca55f0e3c33689a9135a215c427899b126a4aa4672839d18fa4ab60bb9210a553202c2ce877b103920ce2478833059207ac3a682330e954a4e40f8ce48a8707ac2a18ef1846633622a1c5430f861f2c3e78ce71962179c320c6e71085150e2a18ce50cae18bc0f581f50e421b9436d821d1de2337c3208cd1252619e435f865d0862255c32a88570f5a4aa2320c54319ca3bc466f86fb0c5e07ac0fa8721043a19ec3da865d12ae215c4a689731336190437d88070e421bac36d881b0eba0e3c14682f925570afc5ef52939de2337c2a18ce50c5e07ac0fa87210dca1b6c10e864f0f5a4a4c330895710ae4aa64cd92a4a54f145c29e52a58df64a7e4038818a5271e34373929319ce1d1465083ef1962179c4214ef18a863394403862f03d607f4390821d0e7a1ce439d8c1f19ce328441a883d135e21444ad866107c63bc22a1c62f03d607f40fa8721043a150c32e867922e6334433d929f19bd45ce37286db22e54a7e317821d0e4207ac0fa81fd0a8619841f1873b19423bc61f78cb11ddb14743f185e9028615b241ac6eb0dce20d22a1c7210dd61b9c4ab895b10ae21444d7854319be1cf439c8c1f19ce202441e8835874631f40c6838c8cdb202441a45438e9a195c37286db0cda150c668864f23be19522a1c973129a18bc39086e90db61ee42a1466d92e6253431787210dd21b6c3d687bf19a2150e33d86f90c7e0f341e88c8f0b82120c261875a83d7) (ReplayFast.packedGroup 6 0x15c429f459390161f0c3f18cb10a3619b41aa859e86fb164c65891d906fa07ac0a183ab0389164e90c8592a5eb0e3c40592f4a3b320548ec52f7871e4bd61cd8ce510971c244254593999215c429c858f23520cbc97a458f8b1e01ec2c952f5902a0e1c1cd85c8a43320545348a65031a16ec3d4921925e720541c652f197be1c2440f52ef82860712976c8152375486e90d838ca5d71f6c42152e9902a211a973c815031a4482972c7e302860d3a971c70725b54b864b987608ad7050c2b2c56b0f36159296fc73b0de94b76228844d00554b6e4048819092e4b6640487cb0e5620da96bc62f0cc14b5631a874108061f7c33b52d3888a256a968c70710471edc41152cf846a3362966c255049e193a965c6350c7208da964ccbd10124b249598ce4a5930e6c87252b390121c249598857133620643bb877923ab475433641e983d20d7c1da4ef19de21b62959c93312ce4a562ce87850db149de3c290e990ae259c36c48218bba189a32fc8210c571b644cd89ab12cd169618a83b683fb1c4c93b90e9057d029665e820919be20540528a6903fa16943158bdf04e6197c389927725121bd415f86350c7243a618682368c57169421f87310412337c4048815014a4a548748ce50e1e1bd431a87a719b20e2c3e5816f0c554a562d2843f0e62202413190e919ca43969238cd10c5a1c1436c85191de325b42ce864190aa24ea2d2c6410b4a2f7a320c43f0e622024052865f25660e74668885719ca1ed438092208b4b43a494a41fd997a1cc4379864103fa3bc433689a9135a215c427899b126a1694672843f1012205496185a1103a05bc1c7838a8c8319046478809087e1bcc87291caa24f1c1c96350e590122054499885713360cbc1c2838f07320e6c5ef8ce50e16207a320c6f3102a29a4532844b088e230c19b90e517be43a43208ce48b4b10fc40488150b4a0e6c1c550e98e124b1a872c337087e1cc440488152566439442b89ad1336213c49a90e9224d4b1e40492c310324b164cd8857126626a48fb52c3887e1cc440487770ef619b41aa859ca57b267c49a4209841207d4532824f04260e6495e8208a583115495fc45300554af60fa8a65049e084c949c27323d1230e2258447005518ae2d084938cda0d562878934841308741aa862b04c61b8c377827304f22f7c60f820919ca0bec37f92bd191e1c9440a839b065e0e1c0b7818d197a10fc949885712e61d8426688c71991082617d86ff0e4a202424989a910ae25cc4cd875d0cf2082416c881a89270bec37f8725101219b43bb877f05b2206c4cd899d10ae213c461896712ea0b6c36c84930ec14af617d86ff0e4a2024263843b0ec225cc42b896713521b643bf866ca5674a4c0b792148c5718ac5ef929b873247a2893c5a5071543a61c7839d25523392872c81514d229943368ef1073200ac19b83848c570d543928815014a08745348a6521d2323c8938cbd21ca18ac37a844b088e4a6c3368ef100560cdc0c2838ca53726b4427893506aa449c65e9297887e473294ac39b19c916960b785190b49484e33d865c8c571c9431586330c6a334466c87cb0cf6484a89dc755135d439640a913b191e1c6c672843f0dfe1c94404816f2526215c4cd82d921c94a4e404893313521694938c7810cd9449e8749127191d45ce31b86390055439638d871719ca4394668513d902a44ee197838ca24f112437f8725101220540c69121196244444d4885713360e241c79292a24314742f485baa2231f3433650e98dfe20248f4838f073633945a3881f0cce241e4d188e192f6241a463c5c30e3620ba333c6ff098e10ec053846486ab32841aa8cd90c6a029447082630de609cc13c827d04fe2f7c8748667118e1f0c3e68671080632c2463c33704e62f7c37f8725101220540c28387071e231a333c337183e0bec37f8725102a087433c86670eba25cc42b8185027a230c1c3834905b60eac90250e9983e0bec37f86350e4a029410e8a6914ca00ac1ff87e10ce219e43ae897310ae230c4d482db017a13042f990db8cda1f3465848e1a3d2238405288150c6a436c3928809071e0e6c672881f133a213c4ba875d0cf218d440a80a514d2299419782330fc20e3433883ff030a062401548e1a3d24a6c47050e58f6a206a86dc6f70dfa1bd42228c8e90a30e3c1ce885119c940ce3ae8ff9933a267c4ba4ef3a38e25ca764c9ab12e5256e38f9270925326b442789351352215c4cd88190ef61672470c235183d235e39288c9901220da428c6fb103d0d561aa832f102a09e442848c78736212c67248a98c661efc38a864e86ab29a432b8355065e205411b81fb10a321441c24853a18241340d08f9e90a30e3c3e5872510120e6c67286fb1097207c41ac99b05bf215c16f435584a202941aa8c1f0c6303442a1c27905e50d56129825106aa33941cd83b286ab094c19781eb19621f2c39286fb06aa215c4b986310f9618bc3928809102a029410e865d0cc219ec1f18cd10a8632f428d866d135a26c44278853126a232441a84390de616940b7838c906b029410e865f17be099417d876105b6130c05e84ba8cbf18cc38c92708a87113c91f85ed096e2f7c26182fb0ec10d563e5872505bf26a4336422783ce0ee20f5c7e302860d22052c21d14d2299436d86e50dce1bac39081eb04aa093c2a18ce5100e))) (q (ReplayFast.packedGroup 6 0x242e40580a519ce0b6437b871b0e1e1c746478cdf17be10f426b80a722de146c2fa8cb0905b0e6c4164857933e250a427c0a519ce17bc16c4593933608264d5890a814b20544048593183e09e49678ce5041224cc49a8857109e266c4d680a52646336431a92090d861c9497b8cdf0e1a33443da8818a413164c60f8209126a213c4d6932319b21d0c31a80a51266215c4cd92cf19ca09e416c8815263219b42d8877724121bd2419c62f1065029694c8ca1014a082449a884f135a164c60f827905b24c8c98c8cd90e8606f417b5299841224d442789ad0b26307c13c87492646336494c920319be0c5499052998f9a4ba2104d2990db64b3c6728593183e09e45a3931d072e2f7c185871305de082466f531d8b26307c9678ce525321bdc36d82791012205440f899b10ae26a419783852646336411a87e1263a0bba991c7cb0e5619b2990c23505dd4a6694c9318a63f1bb43d285b8a633164c60f92f984f244f297bc7210e621bd42278ca0a5eb0fbc32d529982de4bd41c792cf19ca164c60f827910120b6440a8a6914ca49c465e85b10322063c8b986f50e421d0c66c87cb10964a62938c94924e14bd62c991bb183d4b3e2c98c1f259309e41c152c18e1e20aa95dc70b014e4872954c7210e564a5696782f6a4370cbc95b520990121bdc40c51cb89da12ea8e2c43100fd25a649a896925293bc640a8ef10716471419a8337258120b640a882d105e1e54904488b932e222a8e1c8a310bf217c02f4ef1902a1bcc13e827f238523664508661931223622c9c7331de2098c37586f304e609f413f8bdf239632c43e6921b197a146c330921b197a0cbc16c92f523b205bc0dd8593069d198690d8cbd10120b645348a65043a082466f80a5259210f465086d3191e13b497a91d902de06140de859f005612ec49a83e307fe213c66c89590cc1486e404818d25ee47628e5c32f05b24b9c97285f3014a3282778c32f0e6620548f4838d07360e640b7818d19ca2d1c5ef92f9197924364b4899f1219237649f88dc86fb146c29f42d9a36a486c1be88152552337c8728ce705b2307c13c873d062a0bbc0528ca109ea1dcc3b882550dc21c3425b842b087319a435e42d9a552337c16c839917be486c65e8265065e10e439d87371942336421f862f257510e61be92a919be079c19782d92396486c5348a65263210e47788c8f09fe1c443b883a906460c941a492b3827201fa778c8152552337c8728ce70e660b641cc8bdf04ca472c672921b197a10f49594439902a4aa466f90e519ce1ccc16c839917be09948e58ce50e12486c65e880b0fc61f846588cd90a3618bc21c8c8f087a3bc221cc8152552337c8728ce70fc21f8c3cc837d2436472c16c81e726320cbc399839917be09941648a6909fe1c4498f877104a24b2411b843903f61bd298fc4ff0e22189c3b885950752057c1a253198a0a189c21b85cd0e221daa954d1cb19ca0b641cc8bdf0e1220541979319183e1ca417d92a919ce1f7442152a9865e0e3c8e58ce5243632f410492a90cda44cc3e1931d87520d1a98cd1cb19ca486c65e881504f24c641c6884502de339c3929220a6374aa433653198e8e1d2467392c719410b668e58ce525260b645ef53178f3a0e1216cc2d922cd480e392866ca397486c65e837d236a170c8e58b47191e24cc21e8857120225341cd924719a21c0c1e88467014e2f7c139871d24054c5639e877092d725ac36c53138e26113c96f53118e7a0bba90dc18d24354c2e2df882d0f2616ca90dc815261609fc22a921aa61f1f6c41f530b94ca29a495f881526160e32986c3ef232d4c2e40a86f304fa470295fc8150f520cd419b92bf0b754c26427899ca60f131c3b05305865e07aa954c80b135226b442b884f133624d495486c7103d472e40585c3191e10f48e54929901610f43838928a607205413c8388a60309e437a52ff91861bd297ec0d109794886405894924e224cc33688570eee488297dc9ab126549c640585a10b3e1b3c93852f1901220ea975c7cd19b2307c974ccb12433100c8df51e38e6220ea872c7391089252640389a9135a215c427899b126a439242ac855129146ee40a91e2a1cb16842cf86c70ef620621bec37d0de610e4872816f031a061465e880b0b4224cc42b899b23760e0c67251bb90161bcc374881514d229948dd83850f3a0cd497488c325ba339c6479127194146ee1c7839925e14396379913c86fb0df4428c27f031244f21bec37d227a0df46649219197a20545348a6502de06148b9885119ce211440588150e421d1439c873f1942337c66c843f099a168449a884f121a12641f792eb1961214690c8cbd168e05bc40588150706339487292f917be46ec37a88510e761cdc6508cd9087e4b0c3e591dd0b412146672880b19be1bec9638ca10e8233643e5866d135247a442b899b10a146ee38f85cb2369439640a87210e621ccc39286f51942307c66f863101a21d9c25e4383873647a21bed219197a205413186e30dd609cc13c8bdf183e0df40b7838107062d1c8dd8ce70e664be48728ce4a5f3202c3848397103e212c4cd878110ae24cc2cf50e582de332490c8cbd102a46ec67387330b26202c872882f087e171c65085190b3e24d442788c5124a4be410e820919be13b425e8771017a0be416d52f9a5ca0d3c65881310f9a) (q (ReplayFast.packedGroup 6 0x59c9094983933e260c3c552f783aa494e929888290f3266443c52eb9142077246dc15511b54b3e0818134a50b074c433d28510cd4ac62c692a98a0e01fa94cc04900960d3a4c2c991130a1e2a94ac89d10db265c436492f83aa24bc929c9891141492e1b087fe852b1f3c29e82950cb549264cc8866a44705a4909c0f900fd4756024804b0695474e1c989f89e4b03ec03f478f8f1e1e5c1b087fd0d661ffc8ea8f250b06474a792c5911e42182c79251d58f1e1e5c1b087ff0b1a474e79088130b91462e929885aa1e321744c48912a1b7011c17b509f81e201fa49dc16b00fd20f63e6851b0b3e24ec4a588e513660ddc368883c93531ccc3e692b092d30c94191807e92cf099c1c98376924f0c34486c73d05e5242e0a581590a7d20668e687b70d8e2062427c51d07921012422d31f0b721bd4292852304ea09c4015483f866e0cd4461481f9022492a287c8e711e224f21bac8110fb21cfc42042d9a44624ca052c37518fa143c65e80a519ca4b3c664890b168d029641f838f0a1e32f4405837518fa029467382d90dee207c4cd89ab12664aa241fc37518fa029467385f18dc61b7c36d9317108117ae4c889268a1f0dd44278c7c86eb0dd4672871b191e143c65e85eb087632842f6883f06ea339438d8c8f0bd610ec65085f11962143c65e871d17be209c2df8b471992163c1c8857122bd20fe1ba8ce50e2a334438d8c8f0dc21b7c2878cbd07a2299442245eb86ea339438e8bdf04ce1c54668862d0e36323c3878cdf101a1bdc2f58ca10e4e131c36c89671356253448089730ec21ee41e88645051e118a2f5c50f197a0dd4672871d17be099c38a8cd10c5a1c3c66f880d0dee20fc2f58ce70e4a1b648e992ea907f143c65e837519ca1c6c647871519a21b8436f8a6507a220fc66485bf108b16cc29183df231120fe1ba8ce50e1e337c38d8c8f09ae1c745ef82670e2a3344316880d0dee117c484894b12da4cbc36c872519cd17c62878cbd06ea339438e8bdf0e36323c3878cdf0e2a334437086df14ca14742f285b3104e16fc1e88b4719920e4426b915b22aa10b41f0450f86ea339438e8bdf04ce1c6c647870f19be203437b843d107e24346588845194217c4673872525d6143c4b44845921a32c41ba8ce50e36323c21e871d17be099c38a8cd10c5a1c3c66f880d0dee1b7436d8727098e211436c83e312ce26ac4b9875b0cf219ec66c87df0ce124361ba8ce50e36323c21e871d17be099c38a8cd10c5a1c3c66f880d0dee26a4673890d213e328439384c71d931b643ad8ec912cd427e37b880d06ea33943878cdf0e2a3344316871d17be099c38d8c8f087a26a4673851b107e177c66484d72531243641f837519ca1c6c647843d0e3a2f7c133871519a218b43878cdf101a1bdc36e86db14ca19e433d8cd90fb219cc338928907c6211465085df09460fe41ff8cc907b6135c8c1863d21e1211639384c70db2243424c483f86ea339438d8c8f087a1c745ef82670e2a3344316870f19be203437b86df0db6211433d8cd9213e32c44d48ce70fb220fa84fc37519ca1c3c66f871519a2211433d8cd90cf21c6c36e86db14ca1f7c3398671251210041fd83db231618f487d484586ea339438d8c8f087a1c745ef82670e2a3344316870f19be203437b86e10dbe1b6c4228cb1261e339c39286d912ce26ac4b9875b0eba130c26382fb19424bf460f484586ea339438d8c8f087a1c745ef82670e2a3344316870f19be203437b89a9108a339a4d4c7250f9a47524aec0fd00fd20ee4068177249120de47888e686eb0dd4406883719ce4bdc4cd89ab126617bc9548cbc906f436c5ef871919a21ed43898cdf101a1bdc39288370cda26a44d5899b2632206a41bd0db17be1c4c66f8725101a20dc94a883a906f1f2c66c86e30db6484a1bad0db17be1b8c36d884519ce4bdc4d1899b12f626ac4ae89a9213e4cc465e88370f061f2c98c8cd906ea484e1d18c1f046a0c2c17748378e26337c392871919a218b440686e30db620dc1d18c1f0616484c17753318e26337c392871f191e449c998509fa1b62f7c3898cdf108a339c38f8c8f25ee266c4d589a9126626844c889850e4a1c6466887b5101a145484f8cbd087a167284fc51519a218b4647880d14ca14742918cb107be1f341e888370f1646241b885ab213d4a5694a89a8a64f25ec4ae50dba1b64a564d5899b25ed436e94a8cbd265e339c4d493350bd24c9c86d533586d60a0c1c988170742459a999c58f0ae246ba997c6df0db61f7442052959266203494a8ce7108a4aa62fa85f71962328421f92e8a52b099c40686e3265e0e8c60f92950e624aa40688ca0a52b259c4d486f7252a323c38b8cd10c5a1b6421f9331a5d63282909c21d046a484c66c52958dee1b8c36d843d224e1b64650862f01a24a52997c2670726237c40683730f0626a441c52eb814a31f4404866d10764c8c1d192eaa65b100c338532b9352237c994c809106e1e0c1b953278e6217b465053259286180a1bac80d0dc21b7c2dd816f25ee0dd4990d22d13354c763ae82f905dd4c661ca8b46908b1b7c36d8844a5ef203437b8819103e1ed41c98cd10e322f7a974c51b0b394b3e0528ce705b2176c658851b0bbe328421f880b0dee1c6c387871d191e337c5ef84c725332d1c053916ea413205441587950709) (ReplayFast.packedGroup 6 0x261e385923a8d731cb435c49818c5e4e524bdc79b26d90e3640a838c92f3068c7ac497180824b3a4b7c62f267125b6389937292d70974909496790124a824abc80d12cd253e40592e885231ca41484377901a0dda31fc62d0c7d049e01881268cb718bc32d42078066081a102c03304090f4e01a83d2815b00bc05640a9805e02a2055c02f015502be01780ae826b010409a4137808204da099c0410265030601f80c0818b00fc06240c3807e030a110c0430441088e0218222843f010c10f420b8066082a112c04304490fce02283f287eb01141fa43f1808a0fc241cc80910711976317865c9173267c45c4903933e240a48dc99f1235252e4cf894e90c726ac43149239356255a48ac9ab1245003e4b8800e916725c445948ab92e222aa435c97110d521ce4b8887291f725c448a48f992e223ea47ac98911e9220e4c4888291e3262447c48c191e2230244dc8f1113524ae4a5892a9243252c49049099296242244cc94b113125964bd896a92c725ec4bc49519322263a48ec991123924fe4c8895091df23bc4b2491791de245a47fc8ef11fd0cb649f832c91e724fc4b148ed927e23b2467c93f119d22d649f88b4915b24fc456484993322122469c99911e522364cc888c915f265c457478b930e1e2a431c9810f151b664b786d890c325b436c432d91a60cb202fc86300bd216e430805e90b3216c02f484d90b2017a007c84d001d2126424800e936b0e8c399880902ee09a490748e791ce23c44da88c8926b26b44cf89350b45478e40491e286e720341b9437b901a0dea1bcc80d06f1168640585a08b3b202c2ce459f9016167a2d1c80b0b45190e31686428c8b18b43225385809a4e4a9b5c63727092046408936aa69b20449a653478c6a4d1a9bec4ed26f94de638893788f1f203c3c7484f809a213a493c26f124d439640890e4a583203c960530f90224c3a945c251251502ce07a80b2a59b18cc966528d809a4a32318c7490c61231e40788c6a7571cc48885121902644820c1c813030549f6127927ca4cb00e49324129807204a29d4c08d24b108de025823688130134204440d809a1032203c04d080d101602684048817013420551bd809a46f2421c811108521064088840908f20444234215807608522dbc8130b6d16d640985b48b77204c2dd45b3902616ca2dcc8130b7102e601b80b8816b00dc05a41ff8c7207fa1e5c637079504b601c812c81a7011c06946778c6a19da91ec039247902de01b80b6817700dc05d412b807204aa327c6330c9d194e31986528ceb18d433a46738c6a19ca338c6350ce1084e01d8212843700ec10d42178076085a10cc03b04310f6e01e83da87b300f41ec43df807a0f7a1eec03d07b90f8601e83e0870b20541c24387902a0e1a1c4c81507110e2e40a838a8ca318cc32846558c661952418c80f106120be407882e9057203c4154829901e20a29c5c80727154cfe386933ea6b31c4c9ac531f90264c7a965c04b2595472601e91c885270a4c1468f7ea74f03a420984e4a74b025c37a53a3a26a44bc3f39116a743102431b83c90f554e7e3d58121272d4e76377827f04fa1eac9cdc51f0a4200aa9ccd0bf22b617f48af53978dde1bb404e9172a72b1cac32e5393878e101a9c8c7910f321fea178c04700960bc29b2c635046a4d929c7c7bd0d521fea9c6c32f25c94e2e40588091b9d4cb63ea873b0c6a1a7c996510d8f961f346d34fe59fca0b4488651b3a36643d431e91868c9b1ef48fa864ca71342540cb8f8aa70f1f542b387930ffd2016399872b18c9200e401878d10094e16214842f07954c662c59318a70706540d08f5ea703057c0ae87fea6ff1634313537d8e76111425e537ba532009408b8237069d417682e81a11f650d8e3eb86b506c61ff29bcc73b09da1dc29bbc73b09f21dc21b2c7d706ca04e41a453718e761acc279876a91bf201c46f499da38e2532030c061062a4dc49ac836113394dc618a8279065e1f5c1b0913d069206b41dc40618f1e29b4030803d267e4dd49b58a1514a2289c53987010f6a09a49b8534b8fae4d2a9b8c3a326e126761d083b28c13182442bc85713394dd601b803b071e4dcc8e98a26a6e70c7c16353718e664936403924ca6db1e4c2a587fe80c30184037801500e2005c036936ca6df1ed4380881b900e206a9b6c7d706c20cbc9a58349259608dc34f87370ed6200c33885550b2213d4202536b8fa24d3245ec97b11794da60cd8e62903b201c40e5367a052066c7b953658d3e1f4c9a3536385421bd29b0d0291ee6066c847535f8e7613d43b8535d8d3e4cae39b876ca543146c2cf524d90364216950932a922325ec4884f679eb23d9c0cd90849eb306540d08f5891bf493446f535b862a4d229acc03700760c3413782c0a6af0c7c9a453558dd61dc29a9c23b1d710e36171838ca6a31cec27a876aa69f13b43b5534d8e7221029a5c361068d4d261b083b8a68f1cdc3394933926626ac4a085fea68b1cf418a876ca6870d843eb87fca67f18cc99f534186c20cbc1a3533f8f7a1aa4326533da58e28024a9c97b12a54cee2f08626a6731cac32d485d9312217402f48a5922e075447788a489cb1394878d0f100bd462e02f918b04094cde4a8899113414cd60ae807ea6631534997c555039124b6496887f932e21fa98cc58d00fd4c5e9938938a427)))) (q (q (ReplayFast.packedGroup 6 0xcfe19f833b0f5555461a087aaaa9f192c1ee554d8946157c202554b811a02d2aa4c8af114d551e2c786a90a2555161e092130d320f72aa1c081018602acaa0d24910dd53be09394ef026954fe199802a915b22b44435517aa2e21c2a9ec10b02fe04d4441888ea653471c9169328aa771e9c3cc834aaa732034a9b896511c626c499455378efe1e1ca9ac8c92a67479c1b95531811e03dc05a552f889e17b42dd552d84ae085aa95d033253d54a63eb8346a38b00f48e25527883e17f407384e4aa4b149c3d555238f9215d429e55218ae245723c1c78306e5547e0858132aa3b036c06c90b0aa37021c061551981ce03747e35517910604caa8ac7e10ced544e20f8f0aaa2307bc1114eb59df23ad432c8f148d2b216c4798694aa1f1ecc673550da736159aa85c7a90acd484e2129212aa1325444d7420583de0812a83c2ad0429541601e8037090d540e1f18544aa03205419791faa9ff059409754fd84e60e22a7dc497104553e624b881ca9ef145c29854f581e602eaa79c741046619daa78c12729df21e444054ed8e821bd2a75c0eb017553a639988c8a9cf209c37a46b9898a4aec35c820912015396123885ea9c70e6c8ec54e18f5e2072a6fc39727cb1edc9f254cb865e532ca6654dd870e0e243ce86eb1081536e38194a0a9b310f423354d78e66317aa6ad2fb11254e763e288389b5715c42bc8daa870b4e741c254d3846a0d3aa68c7810d9e1672a67c9b3134a4bc441c86c30eee4a7aa66c7dd1081532e37592f2a9931c74415543d8ade50f2a63c201079a1952a62c0730255530e38e94c1873e20aaa5fc7410fbe100c33854bd90721b443c1837aa9771ccc97854b9a3c6340aa31c39928c552de32089a528ef1edc40e45f1873651dc2f8882aa96b0d441a454b38fba207aa58c3610f761ffaa57c7c7130952b619882368d931b2441154ab84de0bcaa54c26f0de9529e261848697e71c1c5f954a58b361722603c7010e12301aa51c5190b3d52861e88644a93f0dfc3d5549da5ba1bd2a4dc51928bd4ade42191cf0f3a4adaa4cc4eb088a51563a094548da71b4c2ce54978fa2210aa4ac08b0055524e384929ea9231f4c33b483d82ee20f2a47c30b076d52363998c42a91715cc29f54898ae614b2a43c70727cd2fce3848bf2a90b1f7c339523b8e6a48eaa41c27f071111f623e86f4a90325443f651c3a386074aa3fc07d28fb01e42cc547b8f5e4f3aa3ccce1072a31eaa3bc78d0f2a4adc420547599c20e5c5ee547380ee0f6aa38c0730a250ae615c86f4a837145ca0d546f8f6e4f3c95191d6a8db1b1c94f546b8e921bd2a34c5170a59519e8f88602a8cb1cac1cb884aa8c709cc1c254618f6e15c440e88570c0543c6210824d09c743c4271545f8f8a1ebc8ee545d935a4c2494f545b8e021ed494f5459811e4952a24c5192891515e0b3807ea75b11249d65455880612daa29c7410f261e3420186710fea158aa28d4470c05513e1e283d8a89b1f64a25c73f108d51263db91dd903247742ce89ad2881511e4a18941288b4c248e3929f0d8619b2a21d1c70b3a5106367866ca87f0f8c29e543d8cf21feaa1dc67907c619c2a1cc6410b3d50de24b881aa86b07e4109543392422692a18c3c1080950be9e784c5285b4ecc4d254018e0615c43dc851707a214b422f88e1123d1abe3d787c9280215cc8e683e3126e1abc338542b8f62146c2b99410a853170c9eb5427886e19c2a12c24327dd031e13d80c705e5508e86590c7092a3f3aa10c64113664c8aa0fd2bd0b3950763db93cea83715cc29e54198e2a1efc414541793221fa4491c92313151abe4a886790fd11936357864c87af1c5c1eb91fea82b09e417b54138c821e2a9ecc71527b150461e89372a81f1eec9d384370ffd5036984898c8cbf10ec32f540b89ee189aa04c16b0b2d501e3d8867d0fd550161688ff2a807098435f532590324c92a00c51b0ae647349ffc53d27fb17ac49b53fb919e216a9fcc24110b94fde0b1812aa7eb09e41c253f3a7ce16829f8c11502554fbe42d88cf060d4fb633e92e98e064ba29b9d37323ad4fae27585c30c494fa64d692bd23ad4f9e951881aa7cb1c2440d53e3849a08fc4c053e187a2462240cd2bd261220629efc84910dd4f7609a93db90fe21329ecc7bf23fd4f5e38d8828a7ab1b84414431386260c3c03f53d38c7e4f46296892112a94f3e383929ea79b1c6c2e08828a77f09a49df53cb8736491a9e4c7af27894f1e2b991aea78b1c1c9d893c3a5464a7a9e0c44f0b7e16ca9dfc39510364ef69908376a777244449c53b98e3620aa9dbc575235d4ed62bc85fea76721542ff53b18a364ebe21e859ca75b16f42d945df8e8a177c423465f900e09a41ca865ea74f1eec3fe539584be1aea9c9c43f0b394dee18e831900fd4dce296936d923a24da99cc7b30af21fa2985c5d125eb14742d952e987a218fa967c5750fd14ac6134837aa543097c35f52878fa21d14423490f921e495e2f5853ca47709944b244b98dd212e2909c3c10811483e2b987e8a3af10f48e651c1808a4e9a422c813108945be405916e9eb30ccc9bd42958c5e0a52425c807109526ae28292b0907710f441d483d901a20f240cc807103107f602581fc933f06549434999902647024cbc03724ad1936319864c93231f3c97a498f90264c2a4c4c04d23ad) (q (ReplayFast.packedGroup 6 0x4bab49c89911c959ee088812cacbb5974b3d96918d021a1c5d4568f81ae217ab46c86d01815a2e43381d4ad13562c44e4efd8c6618e477e5687829204d2b42c04500823952b41c01f02555a063cc87a50c6a18dc2b485670946101ab3fcf271e321f9c76d567d886e1af2b3dc6330c6a2ecc33e8baaacf3032c25e567786f21b5c2d156558f321e9cb2a56758c6618e412d8216a7a71c0c1e893d2ace73bd42958f18ace305dcb37c51b0b3d59b61908770acd718cc31b83dc91e723cc42d5669a49202a2b33c9c7139601fab32cf191e1e17f4748566388e610b41ed566184aa0d1a8eac7990f4e47527fdc0391ff5597e3cc87a706915976319863517772eb45dd867b1769596e0b1812eacb310b407b84750a25595e319863500d2019c35d557381ee55ca9fdd3fb060959560a0834aaaa303dc285554d8316061c8b94efd84b2085a72ecefd1e2614ec72e51cf861a1db28e0c49523813fee088808d22e53fb631986351fcf01ec03c86ba9fbb10fc2d04fd1886a1da4716c0fd0a212b9e3df8830956f1d142fb91ce94cf1c943e288c8887310ac21c4051808201447e14a5390b6237493346478db61b8c1794561a512594c2adc71923fd0d0e0af8555068310a42ca405180863f5402880451fda0d0c7f9815f0aaa10a42ca91c90f7a1fd47f3928906823ff21a1d23d1f7e01147f6852b1fce109402880451fda47241e4864706863ff221cc25508710f261e083dc8687010c7ea833d1fba1f9c53343419fa218f4529405180863f540228fed1c5a01440af855508521654024834306820cf43fe86692741014e22784bc80a301447e781b51ff501460218fd5008a3fb47168e2b00a2156c2b0955080a33fccaa681cd00863f540228fed009e01440298ab7079219a47fe833d1fba1f9c1ac86611142076a1e4c0431faa01147f68e2d1c5601241a183410f564e841e484272676103255bcff300863f540228fed156e15cc573866f24263f9c295923d1f7d19be334866f0ff555360218fd5008a3fb47168e2b0bfa3fbc7fd8427094655342af840b079219bcaa8565383ea084ab28c0f524a9548e28d9522ac9f0cbc3f08348ac9b195412d91feac971c7c16256498322520ab23c165025156e63d895b8ac8b1f44420564381f603f41db564181ea03f4243563f8af256a63e295a90c051d9e3b387650de958f60248047039558ee0c69637a57e58dab1cc4490b7a16dab1bc18d2c6a4bca95fc7a9257d58d6379827d04fe2662a40d481135d58ce922807f0d6a200ab18c707253e58beaf8899aac5b11242d9562b84b2086ab14c7370d3e1daab13c98b0fd958963eb8348ac471f3428d91dcac431f34a245487a90e4ec2b0fc709286f50dc336477592d21dce3ba86db0ee5587638884ff0ed526463178990ac371ce4a665619a53e4a8c9c9493392664e4a16cc2d92769585e3e485752c2b4a7cb09d40d0fd147364c2893723995846af2875aa82f1c9c3178681282d583e4d189630eb54afe2dd8455257d583628e8562ac17148c292818d25e609f413f802aac1309f48f4560784660d2a975c85d25d5581633c875aac074b9c0c686f325e5580634387e8abff1beca2e55fd811a0e22afdc18d070d57e6119802aa4db18d493655f7871e47a2afac5e90b9157ce197836103d557c68e39322abdf1124890529b84e64a6aaf6c18d2a5d57ae22784b6abd317449d6456b8be615aaaf3d5b70fd157964a88976abc7047c29355e18fbe19c2aefc6970e6e1daa997d32f097157760f085850c4d576e39c930eabb3176ca2655d78fb6210aaead5091191574e2c187fea8170794a0555d192a624e2ae7c90912a947d61f0843123e957362ea8846ab97096c10d55c988620f82ae3c3ef275626c44888498ab8b19044d28822ab871d1442055c187de0a52adfc7250dfa135c3ad4b1384ce2c4aadec67905f21d72addc7e10f5556c6ad889b09297252c4ba55b98d0e18faadbc94b131925fe8e388c8918323044bf55b5872a208aad9c67b0c7d56c64b1875cab5f1e6c40055ad8df65692ad5c131069156a68f8866cab4f05942c855a58f6e4a7aad1c6b500c201faad0c5090a2603c4260411b8a221a7c20541198232046cacfc7f50fe21eaaacec0d903a553b6204840524f653b2acdc7e1066208cc1a35599888a1d24ab4487591fe21d2acbc74305dd524636d86e9090d123635d94910d81121624686e10909565624084710de9229607388a509c1564e093835311ba21f2ac8c1610255563e1759568ab1b1964110526b87ba0f6438b926aab1721fc0995589805e038c42655878dc61bcc2445585804a00840c985c10741560e0d080aeab031fe421b86bd0caa55fe3fc95632afb1c3435e557b8c2e1dc293ac42b0cd249d493584069113017402d849507e204dc25fc8ff111112e625c84beaaf317f48d7557781fa144aabac0730b2d55ce23c8512aae303dc288556f8856102aab6c681236155ae36d86e9091155a638f94a8aacf05a42cb51b98eb246e2ab2c67b07a5558e3fc86beaa571beca955561882e2172aafc7dd108507c63f1814303e24b92aaec7e10e8608d4339555b88da11ec37a434d848a00cc020814b10bd0d161a6879d0689556629d8134823b0474046837f0325555e08e87aa83f307e410b46498c92085aaaac127000e02a2aa9c5390b21) (ReplayFast.packedGroup 6 0x5c02b78c0e12de155660a69558adff0374b7f56d781de5b5aaa1c0d72a855636120958caaff10dcabf556384c2558aaeec5dd2bb9502e2f0940aaa8b10c4aa2548f8732523aa03c7c7280d512e3ec944aae3b10acbde464984b61922b82c1692e390276225809cadeb1844b8256c7889e5bd2102c23b040956e637c95b8ad6f1b74b6355df832e5ada4c8c72d1321547638695dea9e71f84a79550784ae541aa8cc0dd2a394f8e0749518a7831f2c9f14bf38df62fca603c6fb180d4d062e993c093031f2c4c04971828e25c24b7c7cb12dd232e3eb9340860f036c183968d11955bf604596fc812b03bc04a4051807e01421e4c42507915a8e07596a2afb710bcb355431884a50c2946c425251949f601d927c8d571d2406882f687af1aac1eb57d982ee1682bebd73b0ce15f5634b95df08e647fabe9c50f06f15f461aa88c8af9f1aa4be6c7bd2685512e2fa944aaf9710dc2cc493b84ba24eabe4c25f0d815db61ec976d07b95f1e07b80baaf8b10cc2ca57c3884e128c20557c18fce0d62bdfc041029a21729d2c2410c7a07bc10348f18f7a193a432c0ef01a602549d240c5892a0374434886511e221b41f88009018957e602595f8af7b19a420357bb8dc212f2bdcc74909755ede0ac885caf6b1c4c3b757b381ea5e0abd8c6eb0de61302bd7c0f708f2552a08dc4a30a9a046c2cb576382ca5d8c09557ad8db61bac15f43c387860f62bd5c7d50ad9490612f9240af53026c04c86f4af4f115cb9d57a581fa097c3b48326af4703ec28957a189565e7e078850aaf3b1cec22287110de93c960ad8f24af3710ec22f57999ff21d82bcbc7bb28515e563c9879b0ffd25ee2b287d512f6158aabac427080d545ea8d810b2a2d0bd603b957485db0bd437582ec85bb1ca416e57938d325572bc8d1ef105e1eec0524ae78e2a2b9abc7c79510615e36137830b0c8e0b0a98fc81308f6023498f9706aefb5df42414b5587262d52bc5c9a312a61912bc0c32f2f0156ce37c95b28c0f480c8f88606af1314742f385b2af0f1e541a4578581e65e0e0469254a82f1f3c2b99416ac171ea4b05578186c20d22bbfc7af286d0276058827501393fc67f8919d092a4642bbec71f24aa1212bbdc7370ce10a561f7867b05295de62dc81b10b655dde1f7867d05294bd62f492f4aeeb17bc421493190be24c42bf57738972484cb9d927b0e8212f2bb8c3d92e760f0c25b5557880a5c24204411f823e555abb7c0812edd044e08981eaaedf035c055576d8e2e193ab99c3bf2e655dae20e885eaed307bc10f5767aab602d2bb2c0350832217abb1c01b00260594219807ead175a2c0555761885201fab80c0872e015d5601780e702920104baa47f38fe61fdc08a575f808a4baab56c0f72d595d760ca81d4aeb75584438951aaeb31864babc1690b315d5642f82c7910a04ca15ec2bd0dc60b1aba9c1352ea312fc1fa554f804e553aba7d5171e6d56ee0128237066656eaba6c5a90b915d2e0cd9734ae9310c41ee574788561022ba2c2130ab6085aba1c47f01695d060b587f9086e1652b9fc0f301695cf60799254ae770f0421283d8ae7311d42855737885e1642b9ac08301555cce20983f0a5ef052497b8134ae63098403f572f82960934b96c13306b25cae46e8886ae53020406b80c2ae4f1aa4386876cae4b074c46c8358ae47227c0ee5721811603ac05a571f84b64972b8ec4330c3a165aab0c0452ac15c6e009801b00fd5c66008801900fd55569249554ae2f01cc03b8598ae2b01048e1571387860f6ab88c00701555c3e3ea87d308115c3613086bcae1713dc98c57098e8219cab83c08f01221bd2b82c43302be15442c8554f8862553ab81c2d70181594e1279652ae03125406156ff81021174056566d8e2659b2b7ec0eb24a95bee01b80f300fd5be625084ad0de95bde3869350adeb17b42d942e9895e12d437a42e385c60ba437a56f3820a049ab78c28f01595bbe01483ff046d5bb603c807b0cd21afab75c23f06a55ba642d96e791ba0d4a111c8b504455b9603d812aadc700cc0a6804108465392b70c14902164bdc09956df848a0d4a91bc077246d5b76288850b2db71c442454095812a0b8c06956d9884a12cca18524181fa4902b6bc2e5046e00840694f37810e03024bcc9791e6e066479e56d58f7e085ab69c6ef0c6618e4b6380b500ea03d410b82beada314ec72f558381be560ab67c09322e55b3673885fd1cdd5b1e37796c69267146449956cb8bfa3b52b64c0d91c45530638e879129815b1e162952d05855b1671881531d0d5b0e0a88126ad83051c0818132ad7f1e643d3834f25325af609e9396a6a71e643d381b3069d462e8c593531d495aee0ab814f1c815a26b4481d2ad7300ec01b82c4ad6f037c04180a8aa5b18cc31c952cad6b05942cc56b381d2036c71156b1885e0f72b57c7990f4e48f41a456ad88f202d28c5c24704823a4a74dc03500663a6a735c1ef231538ee71d81a3033238ba71dce3b032a39aab55c0df01ce381aaaac8792aa95aa623f83dead43068cb5056a78032018c05a56a59e1617f478a56a38116034ab50c1a51bed3aa67548ec7047a3ae2754c24b04823aa2784cf090bfa3c4ab4fce410bfa38fab4ec16b08521662b4dce85032a39ba471c96511c60de2b4ccf272cbb18cc31a965cad2f186c414569582c2))) (q (ReplayFast.packedGroup 6 0x457c8aa852b208d5f7639e97dcb22f10bc2cc59158f2615b2c89c5670aca147c20347db80465d220c8c27b3045063e0c8818f22e5179e3ed85e7108564463ee9774b21f453cb2d905eb21b434c82f81a11f69642e2fa8842a61f179c987498387021bd21b9c3731305642634b876eb20f32dc94b8c98adbb01c401e803700d65b74a8259058e2213b4c2b590382de528ac80c4ed31ff111424358fd885a0f82a78c103028e53c2c75c57331d561aebd4986a9eab069c7aa42d9899a0b6494b58fbaf9610dcc3458f98e7e19c2a54c71d298252a2c7bc42f07c148d691a979ab1e32adc64f47478fb61d1cc7858f592c6251ac79c5790f6661ec34398ed12a61e044c987e8b1e317d442358ef807a00ec32a58ed8f660f449e8987aa8231464a08585b8a2e616ac75c3ef0a7963a628b948ab1cf07d416058e588921222c71c62f0e5a10fc4b258e18282148409058df8fc20d1ac6ec6972ab952be31794aeb193632429658db8f320cbc89e8189253206148b958d98ade14b2c6bd7070171620e0c69882b0ab61541bc58678b7a619ac1cc5e1307163563a0867086e71b543c38372b1a7130c31055bd846256f2c68c63d07a556be3c995aeb19f0f44bcd58cd8e9212f2c65c18d2279632633c83cd23fd60e62759838b18f1f4c33858c58f2a1e7440058c393362072c60c43b12c9197e38387350cbd62fe39a8964b17b05dc7ee58bb832a14c2c5cc6792ab962de025804d0ced62d637982c09167087c4598884b08b1c8cc2258b3887a1192c58c16f25f14bb60c692ecb15f07d411b58ad8e461a043e3865cb157254cc3d58a98e321942c53c4db01be1d843678464b14b00d40178468b1474a540ea568b8106037c0cb968aa9e353c40994913806200d429a48f5922623d41e958a1ad821502c4fc6810f8e1faa976c32f25d96176317985c822b045409657ed86625fb2c4ec4c72f35626e22792fc8e9f0f443dc862d087a1bf44a988e112ca4ba43a7845eb0df1124c375899819203fac4bc7050c7d62560a181c2b127003c44252b3838e071406492b2b123573ca6c478b92421e2ac47c62f0e5a2592c46c17730e6622e2878376b11314743d558878e5a43a2c42c32906a207aac41c5d72c7162062ee92ee87ab00a41ea9802b0ff0ca40b78378a41f1ecc907587daca60cc497258258f666092a44c5172911618e3939862b0f70f44adc5879811a064ac3bc235068d61d6ba08620b0e705dcc2057f9aaba5fe48df5677a5f648b4b3b587188ba4152c37c4eb0ba61d2425b520f8f92483a460c8c10ec161b607392f6b0d7047c0c9586980f21b02c33c5d72c725f9491754d5b08253540d458658df21a1c3ad48ed91da221ac31c4c70eb5618639386870df20f4426395b912961d6abe9d7d33081617e91e81c4b0bb1f3c4c2437b8a321ca4134880d0dfa6104c27877f0f0e0deac2dc5730a610dee4068937127a261441b86d506f5613e21e984eb0b300ec01b82bca9171f24a455857888a1222c2ac78712c949863889260b0a7029c385829ab0a310ec23340b781ea02dac27d2b9308161368208f97034242e2c25c70b12c961260d390b8b08f10fc2d153078e4e4c1ac22c6810eb9610e3438deaa5db4bcc37592ecb0771ee41e8983b30831464c1f4f49834606947a4583f887a168ac1ed70701694a4e1ce9292b07757443225839888a4bf2c1bc0bd039160d607a80bab0671b6cc18c6e9090560be3dc86f90d0e14641e8843d0c7e57442d1582d8e521d72c15c7d30ce560a6c01980907b1609e02f891709c1193e3278653084a0f0438b83d8b04b1f242b987ecb0470134200802ab0430cbc0f5938d303f094c11b581d8b2a0d04a13581b81ee5e0aacbc2352b2d534e3f094d2b0331a046ef58178e8608c40ff95cb0ce560560249813808e0722c08d73b23fe10acb26580f8d7e193ab26d64d0d7e47fac06c59502be05ac1a25809b00601f42189808b0174a6401558098426193ac03c7c70e461a0432e89230fd5598696691df8c9e477c32a54038c9e195421891df28065982a0bc7b3282d58de0c685d72c6d60162f080d1038d600e32a964d04256006388873b088a4df425b96fd0792121a97ec74925f95ffe13c92f28db310f436c8965106e24e441d57fda222146ca0f89acaff7023405c57f984c210ac36057f7863e5fd63898770afe743ac14b8f9eafe308d43f0955d068e19e41a887eaab7b1d0c17795bd0ce55fbe06584b8afdb09dc11781feafd70be43b957e98b6a16dc29297e788aa00aabf2c52308a616ca927c501249d5f8e3898273057d238e40688e2afc3098436055b18e4a1be453386872b614c763a1955d046a19e498e57df8e7a09bc186871305de4a2415f57dd84de1c4c37a55fda37e55742158404abd31474af4498f905e1b844c7408f8172023cafe52a98a0a4aa2beac1e7076d5c560a49714ab471accad1527584aa49d21c2c8150709551e21b95468237184408d572d82965cb2ac9c1512b25549e0ab9526a74301349d0516f887a45babe0c7172fa95ef60ac97c0a8d31edca3452f782164bdaaddd2cb2b755dfe3e2977eaeab042cbaa575d82925d72b69c6dd2da556760aa959cab8f1cc4ae3558184c25602a9bc6cb2a6d4dce28c9372a8231ee4a08499f8062267a792c0491e495bce0a896f2a63f11e498f570181ba) (q (ReplayFast.packedGroup 6 0x54d460b53158402202c59f990b199a14640bb9403071e58d41cf8bd704ce1c543df8a490b361ecca0c85c72f820f5c66294a3126e24f4a57883706520ddc0f592e507460d7c1d49269182e140c98a58ab863e4de2c2ad7a903251b4e405866d135e1b4c4d6580189da6002178c39104ce1bfcc2a42018402660c39282f1196e58d4c5586870df2483c4c9895312c661ecadc875b19120f34261871b0892662ac55cca92c6a32dc1788a4d14920804c6a87c50a3a1a1c3d987e50bd264acbc48333066215bcbf387e90b82264cc558c88b32f479c53359958c6a1adc793598b8b82120ac6accb70bce3332955c55106910bc666182f1255658d2a63c7e131a94b36046973e85e34b341788cb6a59b330c5eb94032c6a1f941008cb70f7e1c541c79983167e662c9668725298d664e17c999186a20ee2a63c2670f8a58d438a87bf0f66322465485170ae6531c336598bac6a1efc9e68cb6b30732dcc888cccb0231efc9e65403a48e58d2966c74d302149869cd856892ff25fc6dd953f07520ce406682ec9b77050c4bf834506624b3411a980892ff050c3f192e529a6594ca014201b30636ec65b820105e358d48ed8c748403498466387b30f8a58d438e839f063e65dc2e092c10f1a1e4c1788c89182e08041d1873312fe2532930d261198d20c638d8830a4c358d4387998b32ee20a41c78795167e49843d987e517ae322413383d1331e247cc959990a4c358d438788290f2611242d985b90f2a1e443c6836b101e4bd465485170ae65b1c0c581bb19320d3c3989777198a1cdca69823305024982cc5cb3f33160e445eb598bac6a170431d87b30fca2f5c644826707a2663c48f998b33235224654598f814e0f44382895311c222f4974846930a619e4bf5c4c32fd5661639b87e13285660ecc18dbb196e331cb1a839b330a31d2cc3c31526296616b1a839f071e661c2e08825330a330acc5d7891dda17a40a1992b08525a7419897590b320d141dc81c5039201e40398439062a062c06994bf046d5a4eb4981a8b30b58d438787c50f661f9459f99850b1e32a42b9851717ae322413380a7298e662c60b998d874653a2cc5c73d326a3ec2cc4c67906a21fbacc2d6350e1e18cc4079984b30f58d4a0c8cc29b7736eccc399111bad661eb0d8cccb30b1f8c28e87ab0662600cb9d8eec9b7736ecb0d8db6a98f26c44d788bd123a0a74a63852caa6b0e8c39982692a69660e66196350f7e4b046635811af123bb40a1973b30225a748ff866906896606ca681eab2ff0d542cf536d8a624db42ce597d81a21d24cbdd2fd29431bcc17942018e06528497482010cf25eb43b65979935e4c8acbbc70f105d65d61bc922d129965ce13d82f6b2e32474c5d596f8d2e1db2cb5c735087643a2cadc1cd0771255e1c9895727c962fe21f98beb2af0c7c1db4191a9a60c548df833106660644acb5635ac6a332acaac31505d9654606881c8b143494c09b5257a4ae26bab6bc6eb058558d6caa87b332a25b5cc508ca931960634139995b1336471c9d58c99149229342f69634b1436544caa996b32ae31d43d983a33142651459f58a18ae6145c3e287b31342266c48e85eb12a2471cc12920f275609342988151182e32641a980d1089e17b446a923110fe0f8cc50596d8e1a47facabc7e532d615ccb6b9956b2d75b5c65459698e260b02cb3c7a92a7e114c2dd59658e6219b2cb1c9a1123a14c2083c1072b25655e2c79176adaf6554cab99550fca5b5acb0c71f32bf0c2c16057e7afca5f9c2d956d790263bb42f49789028664ac026969d08520d143d383310666166403c806d2452077c0e2818b2a7e608c22997e507fa08dc2e796d72b1e65761d083b0b2b74a7c3848bd6b2b319f44c05957865e580aca8d9511999621e38982c2a96b18bcc43548b8a2e17ac4a8948b296a609296bc72b25ad655665b851932a2517c666546da57a4c24a3685a0b2a3332c3ee88430bde6542ca9d1bb2c1208daca8c7dd269a1ecc55b8cc70df64a7c4cd92fb320d52d609894b4b2171f74c85594fa7864a5a9ded3bd103965362b3969d0ad9652e13483789ba31a1c6e8594982ee528aca3c263263965161ca881cb2871f242b985170bd6254429e943b241d6506137830b2b2d64fe95194a2b01f0414ac9580984266024c07593d84a25b5ac9dc0f9327309441935937b26e3222bc4c7e30a3a050c2f48566aa7f0cc4a9f42f18e3a204c137873d061a52a417882bf2fbe530438e88130f7e083c3d5833332714c3ebc486e9261d64e6379845308aa5ae40155937998e131c64c5935af8e60d43b85933831a4c82c97c44f325d64c63878828b25f17b42db53218bd2060a4abd32112ad18ae317872d0c5564b643980c0aa731cc421d9538b25714742f487e3028607ac776969d0acd64a605c97fb04fe44f2ae4c7372b915f5e24991d6933b299c4ce987aab931a5cbeb91fe87c357241f0842d0ed5649e32091d6b24b15cc8d55923a0be46ac2959188b24342940ca905e9063170441846d3930a4af4369580b8e7613b43b756dd8e360cbc22498cb031a170413f827d0b6e16e42f6879b0a461494b6e980a86e720348f28372b23f17248d5591da38e299a9a3c7e1268d644e0e480d1322554de1aa9392a80f1b54a9b49238cfa501c4918980b23707240e2809301a54c0639e9300b233) (ReplayFast.packedGroup 6 0x15cc4c68995257a246c42a94a330b6065430154c581725fec13f838aa83f10f4a0f546b803e5312a17c575285d4c0638897ff0f4e20fc98048cf84f251aa182c8cf060968a63889a28b47f10f44b259958c666652980c815260165163db9944adbb620cb6e58d1883a6342931c81324c561260d0984887ab1c5c1ea40c588260312bdec24d2f7956760cc959cb2131c34c845a3d8f9a670aa6dc7b929b54b5e3e592d6b2031c44c8058db8dde636a974c7b925d1626e2f6989aaac710dcab154b18fae52c2d1dd25d00fe011c25c5a3980ea1b02d1bc7110ed9311e6298c6507de311ad1ad91b01de0722d07c703341d68ce1c88be2a0bb41748685a318baa16fcd18882932b21e3437495ccb463175436d86e12b9a1e6c2d950e58bde4392d17c7df0e6e52fc3b6876b0ce20c941fd850a962709a458958f98fb263e2b0ec4ff09121214ab584472e925872d16c5d73457112438d85c132b168a627f87708dab24dc49e8985106e1b541bc5a2789da12dad12c62d0e0a4ae2d11c5d5275968860af991ab43f01ecd055a1d814e3ec2c53c0e5314d686e95e894eb43301140208540b42f1c54c775a0f87a2683ad0ac9a311c2683ad09c0730a1556de33e8dbb2b6e4ce2d08c0d1246148d621d9234b41f1314bcd5a0d8d0e5804af29a08b41701cc28656118e461a04b085a098e4e13343ad5a078e461d6ac64c7150f7e15e43d9891d12a26322d02c3cd0cf24f62b08d61126716326c649338abb7176caed54ef820653ba983c6fd260d619639384cd30c967363ef99ccb4070f041ed51cf8e261cf48e75a018b9e64bacffc4cd0ec167f6392875a97eb1bf45fa59fb898617facfcc8130c6a1d0c93159098e6e6422cfbc7070e022d9acfad4470bfd527639d949cb3e7134424c58c18e0e6302cf8c7372fed67be18f871326bd67b6406873304d22592b00c7b12c0167ae26684d71a7967a607291c2a953203ca5459e789ea178431258318b2a1c4427f8437085e60c4b0e53e9a7d22322a9bd53733856796024813b255155fe130957eaa631c4ca9859e397ba0e445a257ad89ea661aa98c31f057a5eb415f95312fed67862eb898f8b7e263acefc0d106161d24a5559dd8aea17facedc1e73009676618a8226b3af09bc39e830d05dd5f1627f97c4b3ab1a044c859d38e1e4d7ace8d41910521c3c66759cf90fe5a1ace6c4030ad94d3e39d8711269d672e26685feb3931cc464f59c78e1e4d12ce2c1e70c494f562da85b70f264f52ce1c731119166de39999b6b383411c8148199034a4054aa58f4ab35f16f4cd759bf855e05ac31159bd8dc21ba43b659bb8fbe1d0c33957c58e22661a157c6232f8a189214fc29f055e1bd2cdcc19f1ee566de3988c46b36b19e43b957d586165f52cd9c4ff0ee557762ee95dd0c4e16044b459b18d421f7c39b83fb0ce166be27f8624b1a70c54bea54998bb25262b46c7e90eb615bcc69449bad1a126aae4c0732b9166b613282fb30a566ae38d85c1105d52a63a494a8abc31d0caf05959b2b220a2cd4c49728b5667600d999cb34f1c4c3b6584b8e6e612aadcc7b307a256e2cd2c71d105d668e33c8674b343608c33b585b8f66616accfc6db2ad6122c2168510b33b0194095599b80e60c9acccc3fd0795662e1478fb4b3071c943988d74b303012402381c0b2df16642b458ed8a2e15ccc7648318892170441899598f2616caae4c13b03be646aa1dc43b0eb650ec24c41d98e1e1efcae441d783ae01540ec5949892e4eaac95c51d0b7664ac0c155bd84ee56f2c95c4490b9d612e386996eac6b10d428555e78e761dc2adcc6872bce56e2a45d67b025a0cdc1c35421901a099c95f53ed8892170497a52bf8876612a6ddc7b327d908060c685e9257e580a091c2012c6a36ecc95812329c605bca4587e119523314a108966a917048cb1a94e3065e05bcc958dbb040232a44b3948b126d64aeb1a87e50fc6048c1c192af29c60cbc1cd93f504fe09f494c8143030a07acc10835f149263ae9cd98230ad25f2c33858d58d02196ac42c1430fc61e4c3ca99808247048c63a587d8f8a480aa01c7bf0caa61f4c014dbb824658d463a85f11999110e4b3819186aa4442091c201167e05dc0c885192c6a1ecc6dd8ccd0f8a32a42b98967127224dc3209327123a17ac4d985310a5a0df429e8123082204c41f183bf2d8222042218cc714971c94888444391a625445238a4b0f8a202c2cd94030c5a2614194832b1092110c13698850f1a1f84a618cc517ae1cac3828860b10b1f141a4834f06a208743f799590cf25dec662540399860f4ca0c931588ae171a6ddc201167e05dc0c885190fba210c1ba85f70b3e24dc2f58cc50f8e32a4c758c9892ff0c549bc419184022cfc0bb8519101658d43d9990b199a1f14524897f198618b498a8cc71b760e3c1cf8bd704ce050cca48939126e24f49938985106e0ca41bb92e50746087460b99590322331298ac20110162cfcc858ccd0f8a25fc661862d02ee14643d98687294624dc4a88985310a1faa6ddc7c502ee1f8c3f292c10f261e540a181eb25ca653410e85f30b3e326449c86410e624c9c4d99959119233141d18235182d25fe100990b199a1f145268a490b3658d43f287bf0e2a500c1c7839f17ae4c546638dbb075250642e383d512fe305c1d182fb224536ee0f58dbb0652))))) (q (q (q (ReplayFast.packedGroup 6 0x526601b803b1dc743e4cc5913093ab1774a4c991a8ab34e349828253259654041b08015046e6d540b7806b00e20cbcb0181430fc647a490d86e30de61564c7797e113aa17242e684ff2a09275601c8037007a61342458ee313da27544e699f7309d6d5e1d581e70b92458a2acc671297e1564c8d5b55a60a0cbc0a197ff070e0eac035801136626d42b13c7c50f666b74a219626b6a76b743f65b5181a607028fdd53f23f56d3e28d945eac1f1c1c3d786812c1e4f3ada6c6b30d6a01fada5d0d30342065c82f812921496d263c6879336753fd68d08ff5092a464ada3c7af353558b628e962cb68b01a40328590a3971cec0268047088a472aae3c69918f14ece21d95c6932b4ecc4ca5b438e6269bada0c73f0fb262da9ebc7bb27ad6cfe21f97fcb67b10a421984b6b4234bf4d8a9a10afd35f9491797e8b18f1a7cc63571f80765c7ac10c1430be644f419a827f30424e6cce6498f8736263aadbc7c72b6d6cee024804d0ad92a965528aa300556ce61e89aceb66f1f8c19887aab66b02d405d87132e0d6cce0a6953cb66317cc0e25761809a5d82d97c2df12014c5e2c791aa929f10fc4a7931710656cb622284eb09756cae1c9826707466ca639988c8b64f0e7c4635b258e120e5c40d5b2386160e82d90c5d723696c7e1579b1d8f361ea4d395a0b8c4a0abc2199a0ab637176caaf5b198b5217129ddc43f252e4eec24f5b17935a4af47ee58478a36611ac66c445319969ae29183ff34d5230637e872905f62304c295693ad260de2d8ac427081120ce3e7883288a3114406784c091bf0bec983446991be0de2230c4690d8e1182a99c6350c661af2926d41d266e536a464d24d11921df4a9948c991921ddc9265b1386ea08dad88c6fb10356c3e38483931035218631687030876218219ac33504fa4bcad86d70701656c2e97d91c70b42167c3678781119120ce3968832b6131c94a1b5b0785f60b6ad82c45307956c0e12a8344b1d70cbc0a187e3304269ccc755b01811a00aac44c813311166961cf99a491cf1e243c083a311ce4ac26ecdadd1bb215c46d95aff838a024c0e45afd89de59e2d7dc16f25f63f72d7cc53d06fa0fcc25f8132b5ef0f8ca9157778e5a5dda8d4c5c923516a3e3169a8eb44f1114d134e6b808639aa967c7c9259d6bd6397865ab5e71b6c25b5af1852e3ec2d77c701329d120e22485bd09056ba6d7492e8b5db2684a0e5aeb8ed61db407e850ab3e3449431e90dea4f701dc93d9640a8371f24a0d5469b3e22c924c4d7891dda10a44c4543387a25074a199468b5d34cdca0e56e7adce221ad73c1e707696b96224922f22416b8e3d687952fe161a635b84370e8261a4c0e5443a5f6510ad70d29706aa6592d6fc0a71f696b762bc8122b5b710f4bfe59a9b3524c8a612c7310e663092529c0e914a554263e2987d2a125802d6cc17724e16b5e3e68b8cb5ab125c97854f78ae253dacc7d4df331e268ad69c5bb0c1e16e2d68c29722a90a2e36b828ab31f0e5ccc7545588066734a2a94f302824b72d67c0a71f451e0e97888390da21e0ac5fc269317d4f9e9f39296b51f0f443819a8eb59b1af43b95ac58a2e6b12d65c51907a214d2d64c7930f1a17742b65ac7b1566002d62c5710a596a3e26292348d2710f428c870307a220243169a8f23ae504449c893712a623844b2891d25d2119c22f872b0a6a091c21080e302a61a4ac48c3d13122536ad61c5cf23456b060538fa6b57f173cb6349078df20f44483941cb57b15bcbc45abb8ae217b48d75ab987464bc2d5bd2b9252d6ad639292f085bb0bec16e5ab3899a569442b9200920f241cc4e5ab1b27e5692d57d2e9266e206ad56c571225d6aae19383b8b5531ccc3365aa7889e16ead52c4490b756a8e24385ceb0ef1e543c698768687534c1a191bea10b1ccc13483a3072a4214ca25aa1806200d429b5a9f87fa15b2a06d40d28396a76b179476b5371f1c37d86812c294ff60bb896727fa63a2be8d7d112cd6a2e21f9a8ab533178c4215a978ba64eb2624c7270e5231226f1c6810cf6378aa00c31f0d521dca145c28b08cd23ce262843b28011a4e4798692b52b160ca585a93b0fa6a4626b9224b51f475cae894daa8a31edc2bc87c528a16a362148408b10f0c7cc4353c38e0e1e043bb93c3275d533e49494cf107219043c093aeae6310d4b985a8b8e625ff2d44c7252ff96a1e2279a10b50b1c2c053916eb50715d42c791aea50f17dc9435a81a75626cc42a9a7f898a4802d3ec6fb240669ee4d693092b4969e626686fb0bfe215c94f5a778bc6557ad3ac7bd06c21f5c3ff5a7382720d7c1a45a718bae4eb2d37c7c50cd969b61cf92c0b4d70f2c21695a090334bc440c89acb4d3125ca0e5a638f561fdc2cc597b82861f8c2f9874901a2487c0e4997b34c608bc1149a672a1a15ac2b3809907ee1ea4179896b0691699e0b4807f0852699621984b8b4c717cc0f892e50d560ff413d953eb2f703443a480fb01f265ead30c7c52fad697e2908192b4bb00840128192b4b7034425d5a59a41e54248885a578a3a4d02735c23b1cd5695604080c0b4a70ac4bd95a518f56047c2d58192b49f1eec4145a4d8fee152c3d55a4b81b25d7494a8f36b49344bc81b852b2249691e86190cf0a5640a2d22c43d0e16029c232841929b148e6053870b2471690e33c8650b483) (q (ReplayFast.packedGroup 6 0x57c493b4de59bca57ce3c893429bcb379467155f199c60d846f2cde5332955fe39187271b0154067538ecd051e384aa5bc2552595500e319863500ee01d435d4de58c6a3794343867b1bd937963198635303237929edc7591d994e3631986390556095c10a50fb8dca1bbc87d965ea60b1bb431986dd0c6e10b424483dea5931ffc21b9394a4ef1e643d3907d068d498608b96cea1f706cc179507d8f3218cc31a87910d6e09546f0c7ff1aaf10dc35d4ae1ae2e277e2198510929310d4a99492399ce335433e8cdc8c9f2ee45e18681177d150e06f814f0342074a1c0c73d0a85094e428938d04a60e04197814329a60314c6d93050fc64a6440a864f070e60841d598810382034c03b8923025e6382491c23327361f8cd318ae08c9f094c0c2864e8eab413481b82d31f7d193e06298db271a08cc3f1832f25324e6ca80814330466b240158ae10702534caf998eb0b321ba49b54385a71a08cc197814329a657cc06287e32532538c1cd8383255e06240c2838512926b24c754381818a1f8c1979299260a4e340a1816b24c206240c28ae084a74e34982825332a60e6c1c0456b8f8a6b821c0c56b07024c149c6825332a60cbc4ef816f071e580c327990b103a64fc660464fb21615ac1c08ce88ad757cc3db87b319c90e06197938d260a094c4ef818932a60e3c0628351043a1f8c94c814307021f2c3aa856b1246601cb178d570fda1fac2b7867921f61e4c9cd81f5103a37843279add0bba15922b5d5f30eaa337c1c0832f271a4c1412989df02de654c1c780c50fc64a64b01814334e60eac83e85f30392032c03f83f70ad6160484fc5c9236941f63e5907d1b0e372cd8b9964a0fb1f2c3958c0b8df650da3aac381213e49dc982938d04a6654c19789df24ca0e3caf980c5043a1f8c94c960302864a6cd3983a90756594c3aa8c0b0ee619e4abf97cb13024d7c4ac92bd261220746c392971b951d5610e853920b644bc87d90f320fa433c018814712e2090c07287930a3e0104442875510be46c4207841d2eda461293bc32f0fc669cc982938d04a6654c1d492770eab087433c89810eaa65e293bd305271a094cca9832f13be499406287e32532580c0a1853925360eacb298773255217248db913120be41fc86990f90846090c0728031028e25c402093daa1f715a41f192c8a13f0e04197938d260a094cca980c506a21f8c94c8d5734e60ea43e587eb0cf21fb43b992a935b9355e1c095f11315302e21992a90b312016219909e87032024197938d260a094c4ef816f32a60e04af980c531b60d443f192992c06050c40a90fb280637ac6e2929b34e60ea41d587c518165eeca5b898d13164af48e399651afe65ecbce8c65100a355c132843d307e1c2c93b57bb8be635fcd8b9b42a80743ec197938d260a094c4ef995307020e3caf980c531b60d443f192992c06050c40a929b34e60ea41d5881d1342266c4a892fb238e5eec6e18bb523ee35f4bce97fb28055eee3e294b70be66d0c64e54b783921fb43f5856f0cf215943b980f1084e01fa87dccd7260a4e341299953065e277c0b7838f2be6031410e87e32532580c94d83a90756594ca5b96ff1b8a43ec2f9987d362e35fa87dcc0b02860724b7e90fb22660a3c7db56ff8e4a1becbbf54b78e4a050c6f58c093622268ca5b929d0be665ec0e48c63017a0994d8354b799be37ac6be8dc325af1bec96352c9a64644ec96b5261a60a058c0b580c5271a094c3f1832f2532050c97989df31c209fc570520d82463322570c7e30466608c93048c5a96e167a45cc8b9118927ce86991ab0bfa468a4efd7ff066a08da4a4c185031203149c6930504a60e0413e982332a50bae36d97ba818b0cbcb01802d0e8e0314570814329a62b5c3e5872b241a2b7c8dd838f05d6212c50242eb805a0e648dd40c5a41a050c197802d29a61d1cdaa816f018a277c4f689f312924c8a062c02d23764c141d497e102860cbc01694d3002e01c43188407241a0b240358037007a580c9c687e30a724b2417598ef0b9a14348c48fb5232a468c7fb9499018a5bfac77c6db0dd2524424585110c2e177430d9912a5935f840a1832f005a18c490682790e8e6d549c696030a8606bc96489f914da29cc5188a5d0dfe4b1abf0c143065e00b4a69801700e218c4203920d36aa01b401b803b007a580c98287e30e7a150c0de81af322615b43c99581346e500a964c06d006e00eca01871f05820b940e485dd0b924b22a01c5cd25936d2c7da50ab9efe0684855520da59200b60168a1493ab17740f3991a805b4a6c4fc930506c24a6c00a938d04a608dca259b5502de01b4035803d00e20cbcb0181430fc60994016838f23d21b8c2ac8a6d241a500c4ea8403148228c45398a5110161cc421f9a251fb915661cb9666805b00549c6930504a608dca25802d0ab229ca016d30506c24a6c00a938d04a608dc01e81430fc614e41cd83830dc6500c90689d50872100c0358039006e00b4008803b007a034c0288fe1208e41d487391551f3a45a406b814712e2091ca82c41d27b51566399880904ca4c141b0929b271a0cbcb0181430fc6156400a8253046e01ac01d803d0f82275433486510e2e1c342e68327293127563c9806d00e215a4d6485988ab300549c6930504a608dc035832f2c06050cdab8559075252642e489d50b99) (ReplayFast.packedGroup 6 0x3bd4dac8ef50c6618dcba480bd0dca1bb469d84bb1dfe1b9431986dd0c6a2de42718b76821f0f6c05e8ef50dca1bb4319863507c6043caa09b5909763c2c5bc8b770cf6119c5bd4d3f8c6618dc1ef8f0708ae11fcbb78e06908f18cc31a884693a31054bdb48478ed24e52087c3e307b602f437286ed098612ec0878ef52fb60f8c319863713a25d2442349d19d0e0f8c3cc87a51c9a15a429d8b70908f18d45bc863316ee1e643c88e8f2f1619f45be833d1001043e37683e30dca02f426184bb07b63bd40878f1f01e61e6437286ed0f4a5f6ca39847f2a822d8405d94c116fe27443079ad30ac6211c9c88b7316e21af4da78b7c93a3130c5ba846709ae2dea087cef507b61bb41f186e5017a130c25d810f2fb606c43cc87a50ac606b472e8b70821f3bd41f186ed0dca02f426184bb13a200f49cb810f0f3202f43d2879113a21e9c01e879f273e18cc31b83df2e925f6c22b81b50ac62dc46bb85730ff62df2087c3e30f321e9431986372fb6043c2b48b711cba34fc30783df16ea115c2b88d77aa86382269fcf110a76396a29ac5170a69138e33d876b16f50f6e77a9b5707b6138c744867f8c6618dcb5444e3807e02f43cc86e50dda18cc31b87911bfa00bc74d80d72fb63a2474396631a76596c8628e8509763a0c1ef97491cfe200424a84571d1e05643f3867e87b76d5c77a86330c6e0f6c98297db2cc634ec2718d3f2e92119c6bb8ee9033e384a6bbc7990f22596c1d687ff1ae759fc66f8d619e4e4f6c7874d3f9dea02f401e87990f4a1e9c3cf87911a7e4e7c034966a9a7f02f401e80492d7934ee31983c889c737ec06b802f1dea4c14b318e6f007e02f437286ed097639b424a84e32cd63bd401e87990f4a1e9c3cf879100d24e7c0da8e7289c739b4b318e6f2fb639c420f87990f4a18cc31a863707be5d2491e84571cea15a4725814d0a76357c2718d6088cf1b9436e876a87b702f477a86e50dda18d41ed8467251a484c2f984bc88cf3bd477d9b5736ba1bb477a83db0dca02f425d9b5b01e6027c3cc87a50dde1e9c31986351e3e5f6c307847f017653040da85cb0ad24bcc2f786bd36c21f342338cff1a7635dc6b88d73072a1c1c3da872b286d119e3e684670c6a35fc99189b310aa180c29d8e6088cf18cc31a84671a7e34f4675872b0e026d7a233c70736c6268c4cd88e1238e51042335b63ab6a516c6805b618c6618d46af8d611a6e359c67d87030e561f2cdafc7b5072a50dadaecef50c6618dcb548f1ab6b70f6c7878635091e4a3424a8efbb6b611fc77d49238dca18cc36e86350d6e248c3b85b5b8c6618dc1ef43db8c6618dc21683dab6af6d5c7915305a60a59aaa39c6330c6e023423f94732e856896024811734496d66216966ab6af06c474855418c6618dcba4467f8c6618d46be8d7b09c719ec33f84e282230444b72966a815355040544eaf88523abadaac7990f4a01240268568a92b011ca4a5b4b88661642d8bc23f06ad5b3e1d596ce860f0b4c1835b1588f2173ab5ac4332d696c1e0879172b5931b74d645683ad064952d80c4792f8d6b263c88828b07f011cc1f5aaf8c6a18dcd8a5a63b5ba15fad12c6390c6e00dcd8059f784a20b94965598b91421984b6fc1512dbd252613087f9129165e615b96fcb2a7022c059576d847e087aa5bc6e50dba5db4ca994b70ed9654e87d86dd268a661c12a8948a1f70c541b090fb077164fe3cc879120fa1ff2c89c67d0cf6337ac75c75d1ff26c429b4c7990f221ff43ff816536994b263cc86330c6a1e4496487fca1b74da402586e50dde436c9b4c7a726d160fe01c86390c6e024c088802ab03322740e958079ca2397c32c8e549bcb3794592578baf163a0aa89d513084610847825513aa263c52b31c6330c6e598abc5ce7b0cb23a3aa93d5271e4d568e38087b52f16516aa93cebb0cb23c029b4cee12ffd3b967938ef50c7a3a9a770c185031245ca76fc7b9300d37966f28d35072e2d7a6f2c39307222f1235ec7911bca1af49608edf1dc209841b0894932253b866f286bd0f224b0476f87990f4e580c1dc834721f652da76fc6e50dba1db4c7596029dbb03d4b8c92549d5b10dc4914e9ba6d23a660d081971c5d387e13089489247097ca9946bdab46248c1308de50e9a1e6437286ef0f4e18cc36e863506c21af44a498191dfa10ac21b8e9b32264ad48f48ce9307e3a6476f8ee11dba0114cc38771296e0ebc756834f1d0208eca9384951c3e06fc77259138dca1b741d48770924733a4ad189231bca1bbcc8998eb1dce47a4c1f5913ab46379437786dd063e63acc77cefd057d560e9249582b1d71b9436e83a90ed9636e674983fb07e2f8a95ac6ef0dba4ad2c1fc39319016066319863504c26062c10c6e50dba1dc2c0cc4310d79601e3809aaeace759cc72357bb84aa08da9b4d3691c61568e6f296032f7647546f287990f4e0d241a3815b0dca18cc36e86350ee21db421a80fb04aa568c35e57e1848a092474a576d8c6a18e4bb657bb8c6a37943cc87a70c725eec1a34381862a0e02bddc3b92edb0c8c18a8236ae3f0c541dc56cf8f321e443ff43db88ea0f6a757c6350c6e15542044e939d2618f475756038f321e9c191831525960d1aaf8c7990f4e07acd398596924718cc31a89230cf257ca93bc033048a4baa246c25b2e3e10dc2464de59bca))) (q (ReplayFast.packedGroup 6 0x1e9431a8e4b1c9e394472a98072d5a07bc1df958d18f216e40bd88b09a7718d431b957493d3085404580d51262034c16488b3008e00dc8b9810133ee211c31c86332a0e015402b8e5f1d7239d475293db1c8a06540938877115e5da2498c08b008e00dc8b984ab039a04f40e2417b800200d4319863503de18f4424817b1b79211e21a8846916708540458047006e45cc31c86332a0e0404b5688b289c3138409a48ef877e0fc2459c21533ee015402b80d51d463adc0f788ef01a60b24459813291df12ac78d44e1910a23e41f8421581ca3b32088c24b049a091c4f48ebc80b7105c42f40019dea5f6c77a86330c6e5d24477800100b63bf4270405b9dea3c7c31986372d52016a087c6330c723aa4a83918a80b70004498824102223bd478f9663021e085475985fd00b5085608880011262091c4778239049627a402b833d042927a677e8e94842b18d431c8237059267dc77e8e331bfe393c70d9a5523fa5b0202dc05b00ae08e431986391c6a38048c58215050606844f44931822200044778ef51e3e598c08796a51c8a3bf449849e9aaaa5c8a498c057021e3bd48c593531d4a0b24121833d1d8e397ccfb96c11c522214d2588731cea6954a398e10822300044778ef51e3e598c08786330c6e5aa477e81630792462c094833d09c224c4b528e1102223c1a498cefd23160cf402b8247288237fc74e8e4f1cca17f40cb92f689c33c541238ea0800323bc77a8f1f2cc6544c08786330c6e000478284e12d52058c70481291ce25d5491e8e5889c30004b658ef91262043c77a8f1f2cc63c140738f150c6618dcb5d8e410062558445083df08fe138470449319dea3c7cb31810f039a5992000cef51e3e598c08789e9021e00044778ef51e3e598ca8996cb1a7624c40ab86330c6e34fc018885924920f7c77a8f1f2cc6043c2fe8f0902ae115c23f8e0703425b24bb781bd1c4534fe08780010bfa23bc77a8f1f2cc6544cb658d3b02ae0d4431986372d3e5aa40b183df2d7a34fc70384570cff21649248dbe80033bd431986371ce63bd478f9663021e27a478f8ef52cc6544c47796cb000234ec087815706a2370c33f8d3f1c2621649248dbf1c0638f49328e6c9c07598c7018163025239da701ce3f1c5e125470a81bd1c8519fe33f8ef49b873c7c77a96632a2623bcb658d3b021e055c31986370062217445084e12d52384a270c10f03420772000cd3b021e055c1a88ef52cc600f431986372cd60f7c034807b08fe5aac69f885900be492448b84e11dee381c6df96bd1cde0684055976f0002388c29d92611cad36fe0cb97349a7f00cc01794ee9a773ac419e968493d3035486296ab01165d0a498cef50c660f240878ef51e3e598c78580e72d4a055ca898eff008a24c4708802f02224baa498cef50cfe3c7a477cef51e3e18cc31b8d3f1a7623bcb548e1091df3bd478f8d3f1a761e643c88801021e4e54b3195130c6618dc1ef83c908ae11fc7028e091c0e380c02287e70bfa039c66485c30b7a24c491e8df7006227a4b5088ee926338140228e090f321e942b48df90a762b1c4984d3f9a7e092c12682471d7a54b474b4d3f9db209241228ec72a5a3a9269dcd3f021e4e5477a8f1f2cc6544c69d8111021e037c0178ef50c660f24baf8efe8223043c77a81a1032e39140888e749a77043c77a8dbf1a7606840cb8e39022239a269dcef51e3e598c6df8d3f021e037c01793952a2634ecbaf8ed09b7f34fc08780df005e1e643c88801272a3bd478f96632a2618cc31b8ed51b7e3904b3583df079201ec22b8ef9025255847388869032e38926dfc10f01be00bc77a86330fce27a40cb81a507923324b3186330c6e59ac1ef807b08ae170c2de96bd11de0114b42923d1c7923be319863500be245c47784e709c21d4c6df86911b8637ac3dc994e9b7f378c33d87b727ce36fab5ece3f025239ba4f4c7e713d2043a76acd3f021e037c01787990f2220049ca8ef51e3e598ca8981a11a763b543f389e993d24baa76ad6cd1df134fe08793951dea3c7cb3195130c665a94b5e969f1a7e3b54b6683c91df15b36126810f0342037c0178ef5008a5584434802f10b221e4319863707be115c0558007024d34fe0878ef51e3e598cb5296bd2d3e068406f802f272a00f42fe8ed3049a5b24b658ef72ac221a469f966b1c4601a4930965ead9734ec77a56c9821e068477a8f1f2cc6037cb6696c91a763bdab64c083005e18cc31b956110d239cc05556bd821e037c01793951dea3c7cb3186330c6e59ac1ef83c900f6115c09496cd0106065c05588692d7a558477c85fd1ded5af6a20824d2d9502be43380aeaa8309848e24e2581565dbc0418e25307e39c274ecefd23163a7429d833d1c9d53be6ff8efd1c05510612682471da63bf474f53db80926c1a9cfc15702923962758c04500863ac29cac15702aa3b529a9c2392596462a982d8a31e6d431607396c89e0f39d47858e5f30da3bee78a96d11dfd3a3ecfb93529ce7115c1ef4d77b3ee1e643d3834e821f043c7488e2b036e3c8a233d3db1e4d048631c8637008e022c01587a50f4e06cc0d7812087b71dacb4c410f87b6043c77a966b085a18d4247928d0c6e18ccba48d772fb61e643c884670ff659726bbcf0b092a3bfa5bbc14729dd252637286dd12920ebc3b644e3aa4e2b02087c3db021e) (q (ReplayFast.packedGroup 6 0x4d64ca08afa8c7f18fc4f68dbd13f118fe4f6863f006e00ec54a8a11160709bccb049ed93da29b256fc71b006e00f456f49ed9b8618fc4f68a5095bf11242e0848a93db29944f68adf118e28aa56fc06d007601c42cc9add15be43ca4f6c06d00d601bc0388b0313da599a581ca651b8601bc0388a2b15be170cbe286c11cb646da56fce2700da00dc038859935ba542452e83151f620a3c89749ed8736004c008803b14561c6c7148adf033627b42e0819321252b7e01c803b205d27b601b8013002200ec01e848b1ef611240cd8193212118fe4f68adf14ca29046e18a5123ae24e44a987b307a21c0c6dd863f15ef19e4aae8a5895bf2b7c03680710b7e16645329add1b8600f452883d123092b7e6e18dbd159701b40358037007a01bc03889f914a26ce4b334aad807200dc01e8f4530e2413a4f6cb0d13da15cc565856f155a5e2456f4aad961a2ab471391d70c8226ccc3e8e6493db2ab458687b313da389c3e2803b007a4d64581987d2a1226bc57b89510e32690c3f44e6596064d644f6c9ed14212ab60368071161a115c01b8aad0b326b742e78fae955b2c3401c8037007a39942b98acb155a3d1c2958fa4955b389c58687c50bb217445568adf0e625f5a732ce6500da00dc0388fb31f5e17742ca4e65806e3ec401b860b1f6d38a60368039006e00ec01e80711e763ddc7be852b1ef238a47bd49ed814e27b272fc81b0726289a72dca510d0e297272cc04127b9395eda1849728f539568f08e51a3e26d0a727c3150c61392e13c82350d55390611a80d132a928065519359140138ae715848a9c730e646fc4e358df6208a719c6fb356538be38f82c09c5711142884e298c161662713d4b314e5389614183a09c473cf480d8197201538760aa90389c370fbc9534e11852e27e2707c7c70d024ce2503c7010e12281a704c7af2c2d02a604080d701526952703c647330d38163dc93d29c07557411a87f906893806a06920e9bff6b74d4d4df9861661626fac6fb25b5370e3df9a169b7b0e7c137871d2d7135de02580490f521e6c1a74d498096011c37986e905ed34fe1df805f11fe554c1f849e981de64e247ec0f111f9267e12a842b0cd21aea4a4c425340524c60c283372ffd23f621384a70a1922ce017803f2d1d22c63ac842127dd22ae1288344914f0524b44487ba4a6074a39cc7c5135e254499c46118546516225fc7392fed0e360f3870d09ea57749af4223b61a68a2103c795068d01662e79aa50b91015602a8e6080af10ccaf84055acbe015402b86ef0dba0eac1d798ee80af015c02c97c708f25bf402a83af1d86036c7134121806e0482102c17718e10166b2f805500ae081402c83af2d66387406e8ec0840b3bf402a805701aa1bbc00f83ab075e265a02ac04f00aa3a1406e80e91c3235dc73e405580ae015402797af1d11015602b805500b207020bdc4a31a75015602a804f00ae007cb568e8880ab013c731810b00ae18cc31c8e8501ba03a470c8e7d2dfa541c141804f1cf267dc73d8055040a562c4534059806e18e431b949480af384c02b80e101ae38740278e7d036e3b1202bd65f1c26035c027805733ee0ebc70c4057acbe081c423817b071a6abc027805500b2015c00084bf075e3a1c73d978b1d060efc29d83f52ea623f40058222897f597c02783af1c990e363cc87a5071a15a2103ce1301c2038c0278e85040e3b020bdce1301c63c3c25f80d5086618440bd85111292597a0bdc87b1c26038406b8e1d02f618440b48433097e1e643d284ab0ada164243dc2070c23013c74844bf9c26013c30884bf0c3a185c74446119c26038c3cc87a50c2215a42b385d91a763c3a308ce13009e184443d88b1116622ac726861b1cb522ce743861b1e2122c600083cd0dda1b74245861b1d2122ae07080d7009e000431986351156386473e8e83108e67dc29d978b1a920f446cf48ab8c363c7a43dce13097f038406b80e3009e12fa308ce1301c2035c071804f355e12fe7428e231d1e3b021c6c4272d0108560b49b4a840f0ebcb2f404f80b2000406f80d9042a013cb558df5108e67dc7088e0102f638141df8659040e37e44588dfb02160e3430883f5097e5a1a308c17b1c0a14e429d8e0f1c12184421995a6871b013c06f82071bf20164b5580d91bea0854cfb8e01108e38440bd8e050cb221ec00083bf008e03546fb88ab0a763824219838c916306f470748abaea225c243dc0010c6618d401d8ae90c7a37fa103c04f01be03646fa81bf1c1d013e10a80e700aa00041e686330c6a18e43c880372a0e013c86299531d3e011c04599f722e63acc08082070c7a3c2c43d88b31cde22ac9ed88b11c7e21f446e899f2dd606fc76995811e1122ce31c86332a0e3a7c10282832f6522ae02782151aee431243dc0e7009e08548628047006e022c8b9810132a6015445388ab10f622c4ac58e56916300dc459420781ce18e410a86332a0e013c74f90c533ee3acc0238037011645cc080995300aa081c45388ab10f622c472b88b3b44a4f6c71d81271c7d22c602a958a840f07bc02b820705065942270c05500b21382027c0d9009e38aa1c6c93b2cbd05ee2538d3a809f013c3cc9a25042a1e9ccfb834e809f011c01b808b22e60854cfb88470c7218cca83804f01aa1e9c459893101a60b241c689e91a7604f408080010dda) (ReplayFast.packedGroup 6 0x4af45189297148115661cf985888b71eeca6140618026285403086fb0e4a156417d845b0f6e27b495289a312c61d842618037007a27045208449090e1b8cc6549c193da004cb10802d1471156603087b72bfe018422d89ed0ab227045258a02938303144f64559806e00ec13983992c95116e515806113da0a14a0e89a312c622f437d87250e9a2024009806d00d600f4037807113fa4a6c19389c104ca0bec2ac87610536116c22e8ebf12c927f603089ed050a50744d188bd00da01ac0378071253627e413282fb0ab2614a4f6c013142a018437d8a2704060e544e342038746080a464c9ad261256b231fc737318d0a2e13996b8840709a4d94410987262322030c81714ba18fc0308711145618fc40b80610e2627e431f803d267e0d84528941d134224744d188e1102e018437b87b7007200f492683d135d2080c1459051228219e4cc7959310060424c6c495f8f6e4f9a31fc95f0c7e1f14532495f935a4c24a0e8a2b136621544d693090f6e00dc01d803d0e2251dc1c7937523d225b43798487098613fca49920d276a283a31fdaa9050b2854009c2850026389c4af89ed0c7e5124502463f93da257c71387cb0c7e28224f6c9ed006e00ec581463f802627f471387cd0c7e5e4cca08235140e280c96a933c93fb389c3e5828515ae6504502495f80261c244f6895f050a004c7138a4114924b1cc1c8a3093db27b44af80130c7e389ca2496210f861f2ca378a8b150e2a3c1b089fe93db0a14544828513da18fc1b087d712be2b4c0098e27283a266c8e393230cda2b5c3e698772ba62aca4c3d5ff2405257e4c38e2700260a1401b803d12be27f4c808ad92c42512456187cb2432335a4fec95f130e389c00985fb050a205c31f85c513fa5884a24946f152a1f2c548932d151d27f64c3828515b24d6418a94991409257e00985fb050a205c035807112be1714500850b13fa468a500c95f00260a1454c946f150927f64c38013050a1edc2628a8935de28024afc98700260a143db845714021c044af8ad9329e2a8a4afc013102e257c31f4987802617ec142881700d600dc01e80710e9a27f4288898700d601c43a685fb13fa144414280132b5a269442a86fb102e00f42e28a8d155a135c8c0852b0bfd2a3614280130f6e2a24ca78a8493fb389c00995ad1336471c52589a312c61bec39289fd151a19e43ad84d7150e4c8c90c8a8e952b004c1428a94951b004c40b85fb050a27f42e28e272b5a266c8e38a4b26462a3454acab328de2a1a546c06b00e217ec3a685130be652fc8d084d7151d27f671380132b5a268c4b186fb0e4a17ec1428817006e00f422280d113fa130c3b082f90c8e172424549fd81a211143a48e27002656b44cd91c7149600dc00b803d090e4bf4bdc86dd0dbe1b8c2f986ab26462af493a955c930f172424242858c7e261c00987b71c4e0a14952899b238e1d343eb8361264627f452c89ff8b0661dc3ff49cd86c2200a4c3c98700261edc14292a50892266c8e389a312c6004c14286fb1c4e1c9401b803d26462964aae931d0cf21b8ca53875a930f004c3db8285254a1bec40b80370076173c4c3828304de657c37092f513fd261e00988170b9e1edc7138285254a268c4b186fb0e4a18fc01d803d14562b2c3de86530cf21d6c26b8a48850b004c40b863f007a261c52e9359267e018438885cf050a2b2c4e6498780da01ac037807114ba5f14b338285862a00f431f933f26b2004c3db806d00d600dc037807113f22944515855907a2261ccc780a7050a3e0a500c63f14022bb454887bd1529280600988170c7e00f499f80610e222a324afc71100c1004e5368dc314a2004c71c89f9073618fc3dd882b0e3628ac1e8806d00d600dc01e806f00e26b04b334013802629b2328c1430689004e328874d0c7e1eec6e1806d0026004400b806f00e252c49a186bb237e280470187a90aaa57f42c899db2682064a328ca5d0c7e01b4038873d062a1c3cd2794b10ca255ec2c846518e7a0c5431f870f0ee2130cce386790ca2389ca588361352a15bc1dc81cd02860d1410e895f130229624afc95f10aa18045244a9f8a3254da54ec4d723052a5601d803d0e2e19523aec7250eb928463879a4e94171ee43494a01aaba08d43fc952893ff389c4d1899b12c6471c99189ff14021c945258a0304de4c72500c63f26ca650450549ff9c4e282455e935914962bea4feca5d149628e24f6c63f1c4e1c943958ad926ca2b5a328c69f338d18fe3288e270c7e66a457b8e270c7e29943e289ff134225444d189530ca21ebccd4862d13da2024c4b87e90a52261419497f114b1194671389ff1336471c9918a651c4e18fc4ff899b238e6d0cc3e89a112a21ebc3e289fd0ca219e43f48a010e1a637454f97ad35b928065328e2713fe266c8e3987d0ca219e4da189a112a22ba454e920f24322aea4ffc63f13da1c2453287af10360e3c8dd8e5e93fb389c532987d14b9194601d803d2aba2bec574870d0ca127b64f68e3913f127b631f89ed071e37e48e989fc93db389c31f8a650f5e1f144f689ff0e4a302a4ffc037007627fc1379359061638bc54849ff8c7e389c53287c528921ebc01b803d13fe281450584490e225f14243812335ba130ccfa49ed9c4e18fc53287072efe1c94398872b140227b45058e41141127b6713872b0e4a)))) (q (q (ReplayFast.packedGroup 6 0x44cd051418022577288cc0112c75442e008953ea1d7004491750c580225f9a100c0110401424e0089966a1230044c33504f8022608a81cc0112c6d406e00892b2a01700449274fe380224aa2792c0111e493f6600895f89277004449d4fd380225c2a7d7c0112c153e9600892409f130044b194f7d802255327bcc0112d7d3dde008950c9e7b00449cd431380220c4a78dc011272d3c46008937a9e17004498c4f098022488a4b5c01112d526ae00889aa907f004441f4845802221124b4c01112d13bc60088ef09e0f004496e48c38022230a77cc01122e5266600889989deb00449344ed5802249ba769c01124b900ae008802a80ff004403f4ed180224912763c7331ce13b162088d3e9d873e7414790e69d830044cbd4ebf83c24dfa75bc5230a3a1032752dad536213a8ea599b129d435b54415495d802210cc4ae4e9d829604ca74ac5fb2c4d3a3e3ea9a4c9d131bf4c5349ed82aa27b2453c10b114d274602289d09cd700cc7354e758e06633a739c72534b139c63e697d09cdf202cc5f4e698f6e653a3f9d7db0fe5281e2638a06919f20544674e658752580a72fc639366d239e39988e69cb71ecca444e41888a6bf24c4c5e9131138e63dc9aca9c5f1c0cc484e298f6e51b2713c70330752aee0a38aba91df104447749e985ca27a2708c5ed350d37e63e89a989b87036479b451f8a3e6662624c725189136fe06b9a549b7b0cccc704b0d861e08a41764b03863e0e64bf142f1901a0bc257dc7c72c212bde388961c95db1ba4ccf4ae984ee605a56fc80b309d2b66b35926a95af48dcaa34ad38e4e67ca565c80731811d3e405874e823710d408d4ac38dfa627255ec011086e097c9114abb8206049a1e2c3c52e910a3622e8a2a80db0a34036871b118e66ac4158c7515761e343dd8c8118fa4d34420881f06ea31ec3a28c0d18f231bc17d876295772aec1468c7300da1c6c415917b0a321eec63e87c535ba54dc8bb8c6f0be6163a55dc28d118e01b66368b35014e01b47cf428da2a6491cb04821921d65fcc14691232f660e1c1c487950dc620aa559c39716952ab61ca93bc954710045434a998f760194026804900d21e343c9996e952b0f448c04a9182ae05543f64a8f809a012428e97aa909f4eb4b1c84492bd250c44278427085249cc24286210e3e5e12546d1d72ba24ba2545d21332012a26ad68497149524be4979a6283e317740f84a87802254fc9724a8580224a3c97f4a738d464caa536c08b2e7d299600897308cff00bc33f4a5d81b24c121f8c1510342662c941400990e623e4061800907e10d4e0a8835291db106401a80e702aa21623f9c165085e16643f993f6917304cc47683a48523099417d82911172614a52cc70b02ee099cc274a518fc6050c2b44a4987de548a35fc07700ea1afa520c0110f361fecbca826128ad28e61a294ad06911d8e39384cd0d02383caf28762946303443a494149457037c6df4a27806200bc79c418f8022063cc444a158df21f242ba9a0c941f1f242ba960094131c9c4b18911098e50ea503c43b0e4e1262502c3592e5604da168c2d305a2442a501cfd91fa60b3c7f14a0189ae4ec497d894133b927f682381a11f3927e60118027032527b60cb928281631c7c13a80b10581271e0d196c2938300cca72406b832e01aa36cc14d026914de26b84c719fd14be29b877b0a5d1b0638e82bd058607dc10b46a1802201fc49d825f0ff9156600880fd248224ec3fe428b8e1a1aa447842858022012499a40c58f6e4fca038c7110e6e13f4037c6a10ed501b6a7a9835076d01ae01780df2e2900f636d86eb058900ee3798486802f19e4c544011807629740088a7300d6005c038806d007a29240378a392b860dd42888a31080a296426683ef231d01be008990b14e500f601e806d80221f74539403d80226a64539403b8022586c5394039a2363e2c14b90de806f202c36c402d8e1e1dc200ac73b09ea174caf54013887e6ada008c9fd0022116c0168a64802300e4142801114ba0bec4fc4011807227f4036806b002601bc1938dc3101e00dc0088015007600f403889f921be3e2ccf88297226a446c35d839b138e289c1408a2b0e3649b44e0406d9b862942016c9fd00da0e6c016871d051500b606289fd00da0e6c037803900e2370c3f286c1002601ac193802d14a200dc01d868721ba3e247089118805b00b44fe40c593fa01b4062802da9c605bc01c82850e66004c016818d1586110c56c40c593fa0be42ac806d050a1ccc00982fb29c605bc016818d1406110c502406d93fa0a14062806d05f20bec2ac89f8818b00e452e406d93fa370c1428a512b620e8c51340618336425201cc06114da00e44f6803700da03141478f9d07360a1401b8a2707463e7a062c9ed007201b4142803b21ce0e6c51383a321d501b601b803b052500e601c838f13fa4b043ca806d144e0e3c142873323b205bc06295fb1472110c520406d807227b4036806b00de01c41c8966680730184536806d007200f40388dc3140227fc823915514a20f442958a2b22be231c2cc4a0193da0e6c5038a2b138f0a141328733138e289c5009852940f0a141cd8adf138e289c9568a4094030e8c99488b693db27e44f68037007625b24ffc70f0f7620aa4f6c9ed13fb018453649ed873e27e24e0c28507461ccc56f92f1135a) (q (ReplayFast.packedGroup 6 0x4d943494a47a432344a514c733184a309c616932d185528963e9869f26ba0ea49d34a1393ee26cc9ce8a133616246428c939d356a478c41c92f10eee1f0c3e686c30e66244cd5881d91442345461792191a0d28865108c2d13fe30aa510c38513fe1a4e68992191a090e1668192191a21076639087330da217ec2cd85c92376076462189ff1889076640a98b70c6a076438d926d04fa27fc1298c5084fb09f413f881519be313c3dd8f3d23e507660ec8385189d07664ff81d9144230ec3498c60944736c463492191b0d284e4d992d913ee17ec2cd8a1325e21c9466b89ff0b91284e4d994bb25b231e48dd8c6293ef26cc47294bd13664bc24dfc39b118d26f6c458fdc93770564b7449b982ee2ab24dbc73b0e1e1daa4d5c0cb03c607224d3c24f315d256640787370e1e1bd248fda732452033c88548bfb5fe442a45dc4f92cf1226e8fe9728913308b43519346912f69cc4b44895886a144a228c7e10e8262dc2284403a97e4b5412a823308061f843a098b72446158cce6814102be3c1c40284c088a34b5420181430466114479e856c819b050c8df82350e86534c200910b019a65ca449c5ff31ea1d6a3c5c1e303be01fa364c2fb305919164059a3e8c87111c1e54483817251ac05d429987aa00aa0d5c02f006600d4018902d1e7611fc81541a9853206ac0d48399006a00bc019803106c21f5c19788cb2ca60d2491e902d1e7640ac23f85ce835328944e28a570356120c535838f035205bc0bb8643100e18bc0188a47147e11248908a370f9e1edc28b878b29ed190e017803500620ca41b883610fae0d2491e904b1e7e11fc82441a9805e00c40d488971136254c4d38645149e1b24321877d10365f3c37d8a5a8c8700bc0189692897f1beca7d8a4a890706ac52385cf14ae06ac514889307420e3c44a8a4f090612fc3218b00912b00ccbe68895056e43e244ac02f006600d47bd864b1f45224e1d0838f063e1c4c44997cf149d224e01780350e0612fc4aa893f12122684230926726de130caf38aaa897f191453541ab871e0e6c25f8a2508b600bc0198035006228a44e289f7148e48e4133891d053a14bc45f8899121206ac2fe8460897f1eec9e68a3f138a12fc51244838906573c017803524e5191601980350e021912321d33726dd177e216850c897f00bc018817711262252241c6f90c8507963dc95b283c307840f2807e88c7264489d93aa8533295c45d848305324ab42418a571176298c14c8af50bbe2b2423197cd0cf21ac42b785170a6a12fc55545358e56570225fc9bd1e1615bc7e984bf12de0f8c2f097ee897f00d40188959123614ba231ca5711760a642418a6334ea2bd214cc48314c6295c4db82991bf22be44df8463159e160c2ee8a0c88c737e43de934308c61bec33c8df903ce14d455785e1097e189c48f84c309d62384c528a968a6b1edc01a80311322256448d853488c719e439188070c5e00d4018856f0b061fe456787b70a2e14cc3e7891f12324c9c431865d06520874a94429994ae18bc6fc8807005e00cc01a8af9137e2c1c354870d1356287c9a28a9b14262abc5118a970e12099421d996b116e240414c97eb08c526de52b8a63090626ec4dc8a810f9626dc5498a83153669f45504a9b8f7a1aa4cd983d712d216349304a9395265f3c5504a93b4d2480a540c48314ae298c4dd89b90f96287c3db898714b5287e35496f693731f2c3178a9b100e00d401883610fae1edc4dc856f0b062ae428b853312322454431853f065256aa4dcc9b928922b542e98a0d8fae0d843ff87951006079c9a49a731f4a189a4ddca63149e295c39587cb09061ef44dd83ef275626c4993865b13cf19e49a149bb8bbe28da38bd5ff2645177e2c187d50f7a492a241ca6314ae2bcc2418ac736362c3c3e58ac7137622ec58587b70bbe246448e91c7134265949528aa70022337a2efc7b7158e49ac56e95e92c622a4a241ca5711762c2c01a80310f6e120c55385df161e4eac4d7891d0a69177e55384bf1232247497d89a1252e507456e8a9334461e6cbba44bf8f6e4aca241ca5711762c2c96e8a9309d6120c56e87b724d624744d094932c424a945068b0f097e337a241ca5711762c2c5318af325ba2a4c27587170a726a5c241879b2426177cc378b0f3106287c4f3908515014b763db92b3123a6bb2959c035006214d2531ca571176298c53552ad9bf22c42954c36102864e1a93ac7f9077538be1b083b294c700cc01a95a29177298c45d8a3f1c5e49d40178031149e2714923838f073653540bb8a249c5f49d445d8a3f005e00cc7175275af2e28a245dc45b2f2e1eec2df94191422693c8f786f7071e0e6c4fb8a29138a00cc5128267053a22ec49f8a4f14b6190e01980350cf6190a939c4d708c149be3c4837891271df43bd802f006205dc0d49677112522560d48895123a49ae28c8912a4d34a8c94b5267805e00d4c2849ab863e0a2c35482110ee626ac7f1926186d2200a322c7b50c89243e0a58e9d2e56499a1c6c7cf07de1cb421f851b121e1262008c011071949760089368900b0044402524f8022498286dc01121b53b860088ee0a49b0044da6524580225d828fdc01123f5490600897e8a45f0044d725223802251523bac0110ee947c60089300a3c30044d3351d3802268ea8c5c0112939461600899e4a2e7) (ReplayFast.packedGroup 6 0xd849a18e5f0b121ac4c14801d15491d3e1c2839b0e9e6a5463a474fb52a1d3a178c0a70dfe099c21e987302ee24e449e88e1117a20dc23298530ea20bc23a7c1e504ce1f6c8248c89167e29342e38cb7283261cc661874f127129361c287db1912079482486ff04ce20343ea838f06c61eec5268cc30c5a1ee41e8800131120ca464c840323d633140b799752b6532666448c99326e1c9c91a4a4d949a1f543dd902ca0930d8c663502d8e2a193462194b106c24d0c2c486b115491f6e38d83850736116c3dd880f29620d849a1814303d6161c2c4965f068a0ccc198804b04aa230c552807f046a199434c81e30dea4d2414087db2c8126ae2f987bb29620d849a181430b0e16241a289ab2057012c12a807e97b70c4c1dc4aa580fe078c3ea814326920c4c51c41e588b60794d4a8bd683cb116c0f28bd9154a642c5f14aa5870a116c1cd8bcd06c62f7458a838f0f761c948158bc7074609a4994897306c24d0c41f867917b6252c5528bd5279a2f3a815c363070a116c5ee85fb07362f344fd8b15071e1eecbc98bdb12962f549e68bcf09ae17a48d28ec10a11252e58089ad264507961c2845b162a0e6c5e68363071e1eec31d81e5179e4f345ea817732162f8c9088bc729620d849a181430b0e2be20f2c63b0faa115c8fa8bdd09ae0f4422b85fb2306462428485c708062f6c33d81e512962a927eed15531fa456a7ccc8e1257a215442b4f7b834e06948124f25835e0eda71cc4f709e201fa717d5792349389e26b84c516f52d965d18b65098e2dd26bec6190b211aee7cc9043034242ea31ec3d1127224dc470891d29b2069c71c43858f760e149a14297852e18f45ec43859c5e1eec41586db248e0d8c12f83850d761f4cc5b8d7c870b38bc22d8363070a33c2701c1032e5d33c603b807d064d14de29b8cf1099a33aa6fcd09521421d648544de1852e02a21c2d24706c61eeca5887d706c24d0ca07838500922be26d2c177088535f61b0838498870d8441f4c418c1617a42e34c3b82ee2882617c15f14712c3eb8c971b0325295e03e80790b210d8e38782790f7652c43eb836126860d8c5878a390092295a587c43706c2661c9ad80fb1e4a05a41a2804b24992c2e76883b89603479495e81772fb2167c36b926e95ff1cec0294af9868a380c12a86ba95eb5fb4bd24a578fae0d84a0787bb268652c413c836311d24d6c9a48a39064a04e435048e983be078c9264857887a1bf426b8a570b410dde13483a306ed1a2e302885710450e9e2f6911886a70744b74406d8be20e6c036924719a901b62f8838325360e6c37191db198220ac3dd8af5192626fca458b4b19ce6b746668be306d601b41d388e904a6198465a858f3482483cc12905b0d160d4a57ac5f107360e0c37191db19824a6c5f187050c7646ec61194e302de486c22b984107a2389c57a893919c623841f09ad129b12bd639487030c5a476c2f88cc1305e2b7c673826508b62f8a579c1a31ee52ba61cd85c732ed0cde19b8185070d2b763d99b52870b0e141d94ad587a24f44a6d48c184ca2302564c0370f0e5f4a563c7d1269a0dd46f087fc957301eca384aada0f611747a94aab9e96117482b4aa58dfa135cd034aa18e0e57149d846abb4221bcc783822f0d552a5eaff8a4a9527510c4cd4a8d912e4d22541c69732d909de11a82769503128c2fc42bd84ba096415e42a781ee0a9cb83976694c700bc070885e925b076c9298e9c8aff05342bf892d0db1295e30281973165100e28e85e50805293e2b99508948f10f4d444a2981ce1fb43f48a9121e1224e39384cd11251b2e36786cb23992896085817e944718cc3de87aa944350e40ec4a13b24e076241cc1d910724bc432094d093ef2a34a1e941091e324e449e883705e1239638c88f09163092c45842f782ca5cda13bc7412a2a0ffc06882f704f609dc885802b027a534a41fc7d30d321ef43fe41d983b245e2349c427094e5e7a2cec59b0b8d0e163dd93a70ffe2af41da427993fe1c3c51241d98bf6166c2e48519136620e43bb92f10d9e167449b891d12261ccc3e687c323c60e1413c8693356a4e744ff81d9273a4b646be8c6315fe3b046d241d983b228840bb8b7d171a48645974385936620e44d987cd356a4b6466b91e325e21ccc1c28c43189e1e0e2f98450870b32bc90c8c9e84fb0e6c63d427993ee26941c7947713666ad49ce92d911ca1e0c41c92f10f861f3413c883f18f228a49b28a4684f31ccc390848f356a4e7496c85fb0b36335c31a98b7070a20542e382790b921114413827d0de90e161c28c2a93ef26941c7947713666ad44728a1313ee1e0ca5c49f7a5b26ad466b827913ed284e4d2838f28ee1a4c0b789b3273a4b64472859b0f06478c97887331426288c52792f91881293e413939d04f228946224a2398f234149b28c24942717ec2e446938bf6166c34985c893ef478ca4692f08d27284c4fb839b0d2520fe2fd839b294909e6511936514466ad42fd859b0e861f4cc5b863504f220548f188390f9a17244128827073a1bd4bc985c7089620fc223926d0f562ba455285211ac5288ed5a939d19be4e742fd859b0e8618d413c82c9102a478c41c87c30f9a62dc5118825073a25642e3844b107e111cbce97c10f562ba401585211ac91a4e4d9939d25b231e4d5a91e310724bc43e68a29070a))) (q (q (ReplayFast.packedGroup 6 0x3026343867b181143c606d80e11e5541a60a9814720d1030e061886d3031400e0a481572005016e022805aa1db03dc28950db90f223b285dc00b2ed942de38c90a98f7a47fa323d345062a191a850c0410062213443f85910a7225c2843c15f0b2d2b0629d8ac08f2f1e8c3cb8348a09705a4b9b504990fe5b02816c56d06ba491280ec6dd0dda121a43ac4952e0221d4477486981c6213442e886d10d25ca426280aa816f0ab405b500da01a4074125823d220d407680690ff04824452806c23f049a09248814fdf83a64a540604fa382aa49da2b1c1bb0ac513861df84e09f4331c465a83a318253e360a396e72d813d9ea41802a9d2b146474a4f5b8a3228824bcce23034a25e279cccdf09ae13346a04f0d8fbe15a276ec39f2fa93b0e8df95fd286200a4c014e51833a067c79c4e239ece388a702c197032a3d2a662cfdb092a44a265bcf35092a3ea2149cfbf092a414a01cc03905263b0a030c0611f15326640f955f036a28e2644c575126511861e6846098831b2c3694bc78e120994403843f0e6a2f1c4b2893913464e4c3bd9492978f1e143bc96188b271334393843f0932164c9524af98f5e69e257ac42d0a252b5e06c8fde94ab06e418982ec907f162c41f4a4383266c140154a3f8a364ffc94b48218b062082339c67329e528b622f89b0919f436c467467387f208cc03f867304c20d1a22fc6fd12c6238422f9a050eb5256e461895a927f059c07d8a6491b7528c95193e48213099c08448058e126caa38ac0471009192e085841f35ba15fa29ac15302ae056480c42e985420acc17443f3892a5c0443a83f28a2b03dc21697388a1b03f43b484350a190a7e0fa928b009610c4325927d053e230cb8944d582065a1a22dc1690b210f662ff8a290c050d8e72899ca843701e4ccd401d86c2086c3e8940f0f761ffc928801d06c6116cb2288430db6693c30592370b2201e40b49aaa870b38e431242918ae24894525427d8ae26a44525421b84fa00741c2839b071e116c3dd94b1268615bc33c83d904362f8c6408b4b199a50a457a8c9328320bc42df8cc084370f641b087d7281e52c400e838507360e3c3dd821b0522135456b94290b7e31b459b8a2d0a691356654942919090a4610d83d904fa00741c2839b071e116c1488b3b19522f4c63885bf05e2329a148c385043609f439283610fae503ca58839b071e116c3dd87cd15ae16fc30b861905222cd44e58b3d27d20e8c41f8b2685234d0c1488a4718e50a4614889fb17aa20f41d1883f178d0a462c6856f0cf2145c70287e5014e0bc451f8a45148632e4358883f26923c2c60a8edd01aa0e8c1488f8d1f5a3da411f84d511b5086e1ec87bb268619e4a58856f003a20a4a0c871b043632a466187151911086e3eb941904361eec414871b06c2503c9a194b1003a0e141cd838f08b614546368b37190a28b457c8535990e20f441f893e8a2b1eec22d838507360074a58827d283220a438d98f70dc24d0c33c856f071e310429a8cab17a631c470283d1014e0bc428a8fa3194e5fec2dc4535870a0074a58856f0f764d0c33c941908b60e6c1b087d704fa086c620838f0a2e381463b8a5517b20bc429a8cb898832cec38a8b4095f328b429a43d9a9620d843eb940f003a17ec2c8816908b601e41b1923707b26aaa57accd5196a324c38ac5171c090f66a5883610fae503c00e859102be05a43dd934306c63fb4032845b101e2be41dc83450e2a5064b2982e1045e0b9c32a8a850dea0f6422985c695af52c41b087d7281e00742c8815f02d21eec9a183631fda01e491b83850736116c4079349251e0d1419382e505ce2be491481c10e2a50642d49854954b1d24d2d483f8b1a0c4c113453583ce175c92083b915ea189213ec27d003a0e141c7836308b61eec6718bdd195e2d14a5887d72686099c28b856f086e19e429a8e05191a5e5c9e685911976143c1949a728a6b1eec9a18679296215bc1c2801d06c632bc28b845b17ba099c3eb8b45101a0d841c7880f199e6744319883f19ae18bc3958535193e2a9465d8a590a1e3234194928f07aa5492552c361107e1eec9a186b1296210dc00e87d7279a16fc56b859102be626c51c4a9db12604ca13ec38506c609f254ac5bf27a9143e0bb83790a1e259a526d00d210e06847ad49e78bfa42824d5c4d7350924fe6498c6d0746303a482d7ef23a51f6e0cd8197203905b60ef816c8ea342dc8a485fd228d1d3e39299c881db03b407783b88c9b0124025834486cf58f40e581c501da01fa00ec74f06c61f6c00e8c8d1356320c26685fb0a12468c8d28c41296107964a08602803b1d3c3ed81e50faa0e141b1845b0f761c2c00e91f506ce1ee41e8864d0ea22d14053890529b232ec8f597fb1f4d1d460f2874f0f7600741b383d10f72135c3a880a708c22416482893f13ce625a3a8c74f09ae116c1b181e50fb61f543dd801d23ea086c1b383d10bf6272c876918315725f1ca588fa70b0e156414791248c9b0f442fd8509153a17ec28483d10002203c5a2827d193e029c4068267098a6a3c7d08a950e4202e4413970686cf1d3c3ed81e5070a0e6c1b18c77168226ac133880d199e135c38585fb0a12326c33387270876240478690e88437116c10d95cb06ce4e9a00ec74f0bf61f6c3ea845b0f76203c38a94190c9a310c2e3851d2962) (ReplayFast.packedGroup 6 0x68c7aa5041a08242e40ca9098a1934854a2c92f29f575ecc80048e5a19241540d08faa8423084447253598df21bfc5ec5347804207ec4cb5345a1a63ed40cb90a4a67b10dcb2686b6a66f10dc95050e3a1c642ca99ad1f50f2a0d2a996c4330c3a55c2995c0dd01d23f6a8a4c20d22910fc61f8955e981330245ec40e381c2038c8964fd781c23f5a4fec9fd217d45368a690dca6334d84951ce0525464052878cf530342401a796d0f11e594c1691b89dea36f06940d18f4aa2ff185c2845089a36e41fa80fc14f0292401a807c41d082e45fa7b5c14f02aa40f22e2c74d0a1217127aed0a520be066c7da4f439e86403c7ae90889e873dac7ae81971e853dae7b5901ea6031d342848e9aa5ff52cc11b52679f72435c0d0906287e30fc4933514da4e6068492d43f18bc60fc277bc00125d645342088ef68c27184c1da526f86ea6c0c93752dd83423e2a309da5307710fc652b837507e206ec30952d5a982047a865d0cb1f5b3eb40d090569d37434c7da91a31d36417a8c1c75923050fc62f183f0a50f121438d94190912111c1ee43f187e21d3491b89df250e163a965d98b21f14a560ca81a3213548e638f82a90de941c64338a2aa097051c0a8907087e3163c3e89237368a0fc42f7881f252a48e400e884120963b4421792caa097163c00e858f0fa221042e492d5209660ca32cc659226944562e49144a17b43746fc90bd032a445296ac58f0fa221040e0815f0b2210bca0792cb8b9260ca94ac3f10b1e1f4452b83751082524421792950b2143c607290f0a567066c0ce8f9ca55b0dd493752a383423d8a94ac15f02d649ba945d08120de1d6483d4659a20a196489451498e3e09c41605103a292440a889d02b068940d681a8f8d2225401615698a88c270d8493745c58b8a451229bd5431f690fc62f1858f0a6e0fc4921453787e21d34309858f246e007464c92870bde1714a6e917922c642948d1836d0a6d3d7e7af9005217149de12c9434a4e73e2c7dc87591f5949bea599234a4d72eec8d3525ba4b640da1f8c3f124cf178c2c7525ba0c61d6482b43f1a9fe0fc28dbc1491f6a488c7fb5145a34644c43ac91b6a1df3c441d0508b856260d26fdd92121a53266219851287e31f443a69287103e17bc2f1850914ae48dc64c925b064e0ac4155839f075217141f890c92116408c7b6819b16c90fc63a685091bf62d947d59055228a0fc4877525ba69232662f187d110821cfc52b83ab1931447e07786a0a22b40dc3ac90629c7f5a6c71f51019bf6434a85ecdf921ba065482b4a038d4e01fa168c2d1140642f488f50e3a06e065484a50dda4b642ca86cc2e506892b662429587088a10bc56c83c1096d00ee371803a88fb5f6c23e4f71866207eca944f5f9ebe3e5c0cb90989ebf06647af4ddd9bba3dc27aec19503423d727ded2671f793d9eb0483371ecd42f616b9100a08b594ca1a8346a01309c49204f9b84e226627aac19d21153d2663684d718e93a6e0d08b649ca301f47284e9980ee01cc2ca4e5180f216526edcddb0909388e15993629bfb437487190d9048e44526fdd3832022065c7a2497992f2388c7288f55201137767a48f9b03424112304cddd1ba21bec30488229bef3a6c6fe8e991bee06546fd4f5f834a3d7a802cf6d033e422a7a7cf4f03424012057c0af25050b461688a02858b1b7437782c4a04f47d41a241f984ae07e494495289ae30a8c15a86f49aa767ac6b899eb098e354a80cc6db2dad400680c900120454066c2681a503463d12800d8491ed93dc685e9027034e3dc25ddc74d1775389e800901896cb1d345b28e27099a2d825ddd69117750ae6214840a854b0a9415c4f6b83363daa8efc71923bd499e0d08f32950b0cc45424ddf8c5a18bc6ef526183ee0862929c7252afd12ee78384baa4a3324426b8ccaa0cf1b84c5a4f399e7233226f1c14f23850b3614382cd01512fd637d86ff17e937766f198431bb940360aa97249e8300c401a802f1e813e1eba281f920191a2619c87ab0dde1a2279dcf871e7540668338fff0296406287bcf07096d437687190dc9f0f03947c34f3b9f0e03a40708f6a9c5700c4019802f1e75376e2198e2a8d130bcc96546838d121a343418ddaa1c34384122824d21ed48e62fb96a2a46b1f7451c5231810e030a8a6c03501ce45328a4c0e522912b5e0738ad6a207440c8a45001829e4002912c1493142074a881c0e92205438e125824304921584871522381024a0c7ef889f05f659a28fec0d50a263e1a86ec56121b9403631c87aa8ac308e42b0900ca1bb091412690dca29b106497550e1a1c2091c8a642958e460a528fac04b04a201fa2b1c5630ad1387629a8e1c9ba337446644fef81ce3fba833c151029e051c83351f381ce44b2146d0951f160a3489251e3809601fa8edc1ef2ed942c685891a7082e463a858c421082646627ebc0d701c63f5a7e4cfdb2a863e2a7c3cfc901be039c7c34fc99eca038c8584f2f9e0e48c2796cf2d1f8e035c7b24f2b9e5e3f2407180dd1e553f267b580d71f913cbe06f80e701b23cba800c155029240028e6c04701d601fa7f7c0d91fdd4526a8c93e31fad37463408dd09e5b037c06c8f2c8b2f10dc2cb513b8df61ebcc7548e38876238a715ce2b0a25441e3a198b6a0d3053c834510381b63f22212c04d084a01fa87fc14f03a5)) (q (ReplayFast.packedGroup 6 0x3d4c7ab848f094e11cc0858f8509c23e0a6ffc06b29fe1d342c38ec52ae637fa7aec1d31deb227444f887f24925c4409a4ec5a17a496c76280e523e53b16945853926f537fe951806b0e9a14e47ae8fe908ae3bd4762909502921d34911801d1f8a17246ff992a9deb419480f8ef49fd3171c8f585089ebb3d4c7628f629deb4a145154df9a1ba14e46fc819725163b160a4810b10f604d2752c10b2d0d3a3e83892829c3b15347804dff89564b526edc16b077135e68c3848490ef21dc43f89709aab442c1a44b658e4a3a92595c14f1c392b8640598e291771cec45d49ed829204da364c6ff0d91213e2de884e92b31becd0448ab86ba22aa458c23b2a21224e0a7900290cf18d44ac46b18e76689a108c6b104211e86023924e8eaf17bc976451f889a147a33fc78935f1156621985588b8b037c33f44dd8f6637fa1e2c0e911610cee391960e85df1f7c8b942d19af2131c6aa42bba29e417cc0790a484170cec7474121ae0e4d82035c06b2cb6048209dd71d0ad90486035816b024201ac09d80470b0e3b44078820a827701ac1d5813b00d605ac570813b00d6082e3fc9144827701ac0b5874d086604ec07b965921da11b4ab88ef50a3e4bd42f991473036023408e93a9055207fc0e1c1c9302a045c015413ba28e4dd40dd908882435f2c2cc8433228901aea7f81c304164c84090806b276a01ac090820b0a7237ec869905f214a451426e8f6b020a5f2c0e9815f113a673c83f406b827601ac3a6843321da11b44f69570835301148e1413b8242070c035820b26421d3409d93b50e9a082c0358121112604ee21995710b3205a409d4121838601ac10593210e9a161c2c487d50b8a03cc0d481b70366022c09091cd2dfa5c841e282bb05520b4488a935f306640ac17796a285a34cb425396f90f4215b20d4c5c500d6070c105932101e616242c387e50352445481582d12346417c8a79131214a3fdc995815104923cdc438866106b106a62e2806b041616242c387e50e9a5964876932d08f6123c2f9963d03965bec2aa82392f620f2493681a910ce417c8a791311fee46543ab91888b8b01ac10585c51656161c2c491cd1bf6434c8a2905f229e13747b5825b2596074a595c20b0b8a224e6fd910321a640ec44e886d00a2468c82f914f22623dac44980310492132c8e145c58b0e01ac3a690ed08da55c42e289ed895a5bf47908f1f247117163a6858700d655c42f985c491274294a8d8ff690cf011401f8fe88eaf054406d8ec48dcf40ec82f92cb229d070ed64880f00d60074b8b83b902d216641cf8433085e516492a94f53066112c38d86f4827717cc09d81c28b8b082cc4a44dd81ca039c89543c98dce1bc4260406ba9fe01aa179c8230f6e658a035c8ad0792082c99089ed05e601ac2e297cb02d24c02035c485085e16640b4815f241a434c8d1914f22623ed4852907f09ba092403542f38792082c5b285890b0e0bcc1e4820b090a0ee40db81b3078a0d9a179c3c904160bcc5b28457090a219c217975685e70f241058b6507924514ab5820b08ae219c2c395870b1215bc0f182f320560b448a28679234644c47ae85370eae224c59549ed87921d34a0c801d13d92d968d18f5d16c927b6c7d91448793082c3a6843313da17ccb1e83b902d203ec2cc807f19321f541e481b3019e129c1e2856d1bb61e4c3d48f3d0dc61ff4815825b03fd0f2610589ed0e9a0ee407d8c9908ae123c7ae8536878b1f549d687fd0d620f141e449ed8e9a496496a850908ae219e79690a521a6417c8a78fb52e96219c4f6539ba89e5cec2b65259886603ec2885227885e5dc2454d3d9115210bca3e9434a28f07042a881c68417082c0d783b8a18b1e34c8a507ba0560bba106d057228e3e3483d420b841617a4b16820d259a0ee2106c20b23da1d342f4962d0a12061cb23820d0e9a142474d816915c35f2c8a2420da5ea1bcc37085e9326614742c38589151e693c86283a105820834913807e8417591c9cd9717277a0234bc19259334a5c5cbc1828320be453c89890f90492082c0d68f8d20fd082e82f874d0a72434c105911515c222b62f991b484175f2cc7d815f0c7641fc1058103115a5a1a9ded39b2e2e4ef42f993d102d21664034807d23c14f469cd93bd027617cc0e4413b8be604ec2aa9a650b310f261e4856ca77b1d349cd93bd283263ec5709144a77b591c29c93bd091e0ee40d6889aa77b4e6c3a68ae107724ed60b497cb2229226e7da905f1fee41fc44d8970a1133cb4c869088a75b1f543c991c90ad94e6e9a481b123694226869908922614e5e8378b77206d4b5607889de9bfb203c1ce92d5032515862b08dfca72b153c2ab81c8a7071e540f5537f902a527a1bfc81506fd40ee87f81d302aa40ea1bfc37f1dc21eaa001c0032d0d4dee4b8887f113a43fa9bac1430391460e8c6918322494da6a7681fb2aad28960438a2495b3615cab586df15b14036124900c9f9f3f3caa18f72a6c7552cc86411f901e047c0469783073a064a487d05f229e44c483f90a5020a243a9b0d23924a94d7e222977ca37346948dc9132a13342648339af2a50f0d1481593428a6f14dc7fb5187a83210bc94398f6a1731d24a5097b89f6746847d9845d230d426683382c10dd612da820c6db0dc60bba808d10b31bd3d568208f55204606648084f55a082) (ReplayFast.packedGroup 6 0x1662035c74d000a10cc7169577075a02a4035801d0b3201e42f9880f088a0442035c0a9000a01acd29874d08660eb4abb84570a7202c403c814502ca063cc86907f20be3ed486980df0351063e3a695771c5a1114ba685c91026044607e81c9095a034471183268163001421980a9075203f481340a9800a057c21980fd0b32057c8fa80490aae0ea410386a080d701ac3a68005086638b41d69b3080d701ac002874d086655dc0af80a927ae1662054c00500d60eb491e90d3000a057c024895d04ae10cc788806b075a0ea407e83a101520cbc86440a99bf63ed406f86e680d71d3400284331c5a0eb4abb844508ee01ac407839f003a166410d82e3228d01ae3a68005086638b48f585c8800b001405494c10e9a02c46b0843300d655cc31986350c72007410c8f272a023022054c06b000a1e640588d61086653fc3a6957308ce000431986350f220e3c2b784d501523c9c7098111083a063c304820b1d21063e73080411c8e01540008035203e06848e140a98e9a35842199573000200d437286ed0aa23abc3d095a10982115c92c8ecd1e4e384c7488e4700a210740a780a881631d3403580052fb61e4436e8635267a3fb421b9403205618cc372848d2cae558c3cc87a7003a15542e785c9031e0e8405896551df1155603580052fb61d343c886dd0c6a152c99e451f89ae0b421e4cfe5059e0b4c7ea4005879200140b497cb0a3e1fd43fc8437035a078c943454b803a003228fc005079205a4be5801d09a90fce20983f289c341347cf819b21390186030903689ab01ac006c00d0b9d1206116834488ab1b7c378848680174e6c00543c9800a4d246ed97ca80172094413839f0016195219fc51d0b8d074e89091eb08aa034a08fc11f03a5083696e9036823f227444f887f2492047cbb78ef51f85047e7a589711ea5002ea1a9888800f15444214005800a001c03584330b3205acbac83b8800f047c002806b2e2e001c005820c800f552c00385c6841b01ac94580410a7249cc2e78825041a5d641d5840f085e1584a7f925b028e25c4442887f14c6562481a420da4e64a2c29c90dd1e7637e4b23925b09aa21fc44e8542823f050c002806b0a7246e42a7833f08fe17a494580412e2e4454a7f8825023e496c018814712e2221443f83c92eb20eac0db840f0ac22134995820c8793496c86e90bd113a00c43ac80e503a50cfe8dc85e924e600bc035928b0082001429c9115104a53fc92d814712e2221419f9759075606dc207842f0ac23f5c42f433f8a724a2c92d897110fe2274939854321b90bf612190fc83533bd42a1400580d61d342c387d50b1200140d4957301f64964bd183ab0be611cc00e87fd0a3e1724da4922f23d60e9c03f91492b0906a603580050352152c2a8801d035a01620d4c1a900d6001417e801d2be900264b8800911090bf63ea856d0f26082e1d587fc835315348dc400dabde1722002c0050aa2003486a40ad808a216402f88d311fe0cfa054c1a10a8667a444f83012b0500363a6806b001a00142aa85510faa02a464c850901e20f2410593a70b9d02a63a6858700d60034ab980050aa244cca7f84731e8215542c480ad1f72418c8cc918d029e0684022841133d208e417e83010e2a02a47fe40ad81ca11cca7f8f4108ae155429c900f049606a40568221008a213442c88f711a60cfc1e9cfa70342414219fc3bf2aca0fd2110d05303423ea20d4c54b029e3dac7248220815b092c07281a90aaa152c3f28f03015a08863fb833e815b03948069142801b0014005c5512371001e05a80912241001603594ff0b0e1d3429c800521ba41b4ab989c108e6289c0208f732052435c85990c3028e25c412580e12a090016240806b0e9a27042c3957329fe14e40028007206e3e2c0d09396800f11dc23990a90b0e53fc2c4853901ca052422b874d2ae6001c7dc906303423d72003c0e5029201043a6957308e63d0422b824b09c2277c7a59051083a216c42c884d116a4924469887f026a001c005800d015a5bc41e9828305f640bc33d927d044240c24efc149008225c40d088852ed63e9a4e0cc990a12171c07885e50391138607281490e9a55cc22b847309c23d747a544e1849603940a48971214221fc20e889d25063e9a002d4ff203e3d4c83780df29fe1d3484090f1049600144519282800b00bc439805b20f200142848693091e5ca47e1400590d600bc22b8473015641dc002976a890353fc92d803125160524020853912e2221443f848109c21d66896913501ce108442689c10482437c88282b72ca51386240928b0a7253fc92d897110fe22740a484e11e7645340ea912d099a135c8dc81bd1f911206945853900d653fc92d897110fe227444280310292138407289df251601043ac91a709025c842e385a90391120623f848121524634bb282490486454487e82b72c551d66125875900b6217c8c7841d230611fcb9d49df829249cc8a6928289c301aca7f85890b0e14e4270906d0e9a4374ab98dff1eca420c80b897111022214924887311f23b1406a8f2d23fa277c239848f094e42b447790ae9d8b5d2c22b8c990a1203c4247951b1f8d37fe8478f7301c2289c7b9902921ae25c40a3824b11022214850805b24921074863974b2f4e430a270c74d0b0e01aca7f8ec52ae614e46ff80d501be039479689df0a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ac3a54e1d8e3663926ffd9e316b137e63c697869bb7678c63d4dd1b0fa292c5c64d798df61bfc5914d538892113c2844d4999020e546744d43a8f22d1265bc0f72a9531a603b9a3898831f5c51c4c3b846a0d12582c57119692bae885960686970cc41a540c381b2030a531cc9119666a0465145038a0627ca2d2d0491139140e2d284fd0a062c122d2ca63118a16940978f55235615c459d4a63b25e16962d28aeb118a04a41da8361076a0d44261997732ae5f1c8008a6316961edc5a38c098f8a15e4cfa4a63978a2e3c5e087b30ae2298a5b3c42d084e0f2a582cad907692bae2f691b495b71da41dd4ad986be0d7403f4a8f872e2f32542c3931669298ecdb87c5290219b2513d6d3011a5ada4efc7250885275e65a8cd5194a23cc64949c18af239524c4c813089e17b480487de926b1edca1b48ff8a0613f403f48c580f6684a45fc24b10bd22b64099312915303649184859a586588a421c7b5286d20e649a99c2903f17e48d747f798d20e8c69847df8e264b7a3d0c6e10dd21dc23b7c6ef0f4e3b849794091adfa02e4be3809109791d66a339b4288ab1154a48986a81ff140c07f46f19e9e41aa32acfbd1f9913e618f84f90ca91b7e36f90251ede066c84646e78e7600b236fc6df2026065c7a346df834206547b046838e6e1a0a350cfb323662d9a341c561359919ee37286dd12461daa33bc5191881195613791cf0e7a41ea304c43708661dba260c73b0981158621b84330ee511de000841d08223bfa188c35d077103b6388847680d71bb47be9120800f007400380ed0b12161c2f48a8f062243ba003c253003a001c03580ed0b12161c2e489690032006c4eb8193016604ac1d691008aab011c02684b8864308cc0154007803a01ac0028dd5000a01ac3db8db7174634940bb8ae501da16242c3800706263c446eb8c5f18060e8c38493be863714649b64317a9221daa188d933031a0032035c25300d50a4e0bb89bc80d7001c03580ed0b12161c1d482578c9a25a20c7c311062e01fa088c31b064201fa035c01d01da01ac2f48a8f031d01ae07685890b0e00141c781111b92371c68e94771336471c56d831318b20e8c035411181da16242c38005071e0ea41d681110aa217cc1498b050626095a149c5890faa161c2aa816f228e03bc99a846684af37c401d8d8303b2190494b411181da0eb42c48587000a0e3cc0a8f1104ae0a4c3db81110f7a514c6038cd71036266c8e3932319c50446c0a85890faa161c2338111265d0a4e2c38589075a60541898df1007634b41498bbc8aaf22fc1a4425781da161c2c483ad302a0c4c12b45558a32231228fc3cd267d13e639e80c9295513563838202891b13e403f44898e22602a23ec8bb0dc24dda23bd4910ee111be96192c51039111e8e391f685c3510c4a040078faa001c1b093432bae1e5495540078faa1fe4003926e85a350b4a3b42938a3230ea123c8e9269103b62c4858726920eac0f1814303d61e5494340ad8ff20ee2035c8391975015e3989a8e807734b41d18c668017549c5754005800a002c9c686330c6a1d341d483ad25926654341803b000200d431986350e9a14e47538edb1d226654787824702aa013c6e884d7015a3874791403b8e9a4b2402b400b801603b403580050e9a0e7c00e8293115a203c41385f30e9200ec2e3844f05c6014a01dc44505c66332005c0ed0016153c01d80050e9a0e7c00e881f052500ee076800b29fe00ec2a6855100d600143a683ad073e0074a0c829331f65784223874d283263ec2b78d7905a2239493542d18e9a3ce416895091aa50aae13480368077002c2f4874d000a03b400e839f05260e6c1d4880f0016153c4129281104e0eb42a8806b0b8e0aac45482e10076111ed2983ddadfa0702170c42f08de0f7417189f9228d00eea4884870076352454242ab8a9a153c2a38437266e0aac3a1867708de0b8423e42ab84be4cdcbe487df0caa1eac155943484af050cd1a40978e8661aa005d1b501da00743a68005073e0a4c407882704ae27a417180970b8e002c2d699bb1311025e076801d04ae0014413880f0e9a0e7c14982e3012e27a40238447150d002e2e380050e9a03b400e839f05260c3c21b97cb266e5f240af87df0015119e023911e8897172c9a242e98896034a168c51f05a213346a1411f8df6080a076c0ed023e173c456411f81da111400283ad00d61d342f9811f302a4bf406780b315b2172440992e7031e0a4c1748eec852733c410d8598831f161c2c490ee823f17cc99740ed800a0eb403580ed2116047c0c7829302ca48f409481c48527173c74d411f800a03b484583ad00d614e4998914704ae1544d8c9647023d095e00283ad26e9047e7fb91952346125444d40ed800a01ac1d6811f01da063e2a881bd001a41fc86991a3214a039ca7f8dfb114d03b600283a9075a047c076818f03724364c8d418f801a46d208fc06b023e10bc00283ad228e694ca48848508aa17242248e23031d06a637486db0b92122208fc1a90aa200141d681c12c8e00141d6806b34a63cac2a6855108ae0ea429c8e2704ae047cba6990c823f047c7e742579e56508c08f8fad04170a4c0d08cb6835300141d681a90391081e37d90331c6906a6002804902be3c4484f992b031f06341d041118faa16242ac40b18df65e6471a40a98f76) (q (ReplayFast.packedGroup 6 0x23945088f3f063e0e847d54f3f8772158476848e5803a591c91b88e51e575e0c1d0900091cb4c14b239237368a239438f977d31ca10bc768861291cb552cc9b88e49c930c7c0568efe9baf375cd1e4dfd842a4d5a6dcc6c3104536363928d8d1b361bec9104c2f8f9a1c94221866d1ea636e25bad9492b590166a4b80588223472c0884a4d970a2e9c3e68b75275626bc2f592a707c630ba3edca4d0fb63da40ca8f3e8d771eec3eb808d1bfa5e0a350c6a10d753796a748dd7a3ce0dda150ca570541374e2e79362985f18fc1f78ba08fe3083485945af8b5e458a350cf7b1ede068c7a342b39c8201fa150d2370b224914d324059842a60546eb80590fe210dc3fc825f05420c5434f8c2f12d10a8602c87f91bae1fc400e86a1042a057c0e28073076a097cc0a8dd332a20c9c1cc82b3054228e448f9b1d0f2e49b4d5f89f89ba708540e28e030391310633496ef35191a8602c81f9886e164202cc21503f20d843eb8dd3369607e410a86a1038e033c6eb81c5027a0d843eb8dd302560ed400e80b31ebe016459f46a183f208541b087d71ba61a84620896c9ba7605403c8dd28d431f5c1b081f9042a1a844fc8557188348dc52b81b9248a12e2350c1f906c2626c91b8a57188107e66eb82150d420d840fc46a1b02a10cc07e8e2d062a68844b4405980b244020fcc1f91bae08540e38095227a07140af801d076a04bc1d082b10dbe2cfa0fcc7d71bae0854c0a801d1c0648a40fc8325063e0c8c4b483b50c260e848229245081e04bc79591190b9243d4724905d21a23e8c8a541f99bae380c91487d7003a08546f286130ffa1ef409785910b9207e4217848520ba1a82701c0931c0537966eb8215302a00744099119030e062c7be8e03245253fc1da86131ebe43bc1d08429085e0acc1858a43167e00a4acd874b1bca16b4c864e0381de06e486c80d29baf0d8410a83b88aaf60542ab4dd382be65446e949a9974636644d48dd69883491425c94c7037231026e9c15f123e28e41ff94c69a4b10bc40984492efa69442d5936b221508562c783610429165e6e99496842b08542cb4c5f845a5c22323c73b0aaa2ae4d9e87748b2f163c70186471e9e3d840b4963d18be23a42cb4c5f82d21dcc55c8775075a3d9c7b883868c8f191c2c74ab98dc21ba43b546479c06078c0b48ab9035e06b47a581690ee6191c19192450c7e310255cce03003a078c7a781692c7a49343b98f5f075a0c7c02c8ab922c126a66928db71352317a701ce03086e116a7b2c4290b21380e2c78f651c063d860d6896c9c07163c00e87e51eca06b47b08f4f02d204a458e9165226e41cc70190429ee31ea49b54d759bae2e8c6cc8dd51aea34947b5d3ab092f125cca24f658b1e3d3c00e8f5f00b246d27b0c3ad1e9e46e46634f5f8f261e6c3fe4f5d961a01fa7abc24d1f19374e2b783f10bee17bc40883751ba53d3e2c781b508b610dc3eb8f4e9ea71beca7d4f4f8ffa1e54b124f4b8fea10dc9434f39a5e60e8279ac8130dc21ba4224983c9ba736646db8d751ba61f3c799c3ef147d3c0e3268d548c93224c834902083ef07dc3244eff863e669a77cc42b2dda40aa77ac001079a4072778c25904253b8665e8575194d3b362bc85711961279e4f3908e9c5f38bc86a4ec589821a7c9d043c3885a0f0a757c083010e3cd274dc087060d3926022803f1fd53796bd486f51ee200aa6e8c3312c490af680c9727057910c6218902a9aa70d143eb962520561e544004c09859e08f49fd489581fa1da444a415380a66a9c25c87410a465d1cad7412782a6049a602c57119651f7e409844f1f361f7a156cf1f05592d565aa8b3e97d700749064a81b30619b2156c2ad15012d56665839717ad2ae655c8b55072e0e545f54b55980a0e446934b1d99962cfc1ca8c74823f0e5408f4aed8f6e1f34b0f4ab9974a2d5458e4a81876a0d84906496d8fae5e0229bc57117190ab64f983b7055a03f41da825d247a0a142169922855b46d415685f90a6e070425589f29137039c45345378a6e06ec8da4537acf646d415685f9037a123c44d845712da400429b496d855a17e444d89f3303612a41db82a31e42556a44dc9f3055a25b42fc848f037a2a048d5907f232a14ec44d496d996e27ca2dcc53b001102be06f80ae8a07037c06c8f32891b13cc246448b87464ac215ec31f0e2625b416182bd04e2085a156c2ad0916140c4f98d530b721e4c8f7448b891627ca422cb59177a0e4c58f448b89160ab428188131aa616e42db87930f362bb47aa93f100f601cc55c8511095221147af4aed855a140c2458ef1076a0d441b08aec852b15c414a4aeda2c637946a18b471ba21f144d7895115b9211698f9254891727cc15685031aa616e42db879b076a64bc284871f108a0edc28480fd06163f4492f8aed2d461d2c0e0833d0ce90ab64f982ad0a0646d4cd585ed0a110ab64f983b50a060ab4c0d8c09091646ecb2183b719e22b62604d1630f57434c0d28fb4891746d41568503076a0d84245466b8f6e3022245d1631bca606c6a984c3168e350cc3e87251362258c2f69643076e142428882f9085a1d8437b848a855b4a6c15645afa1a6068c82f42ad876a0d842818d53102646d4b2183b70b5e497c185818b030e17b42848e2d1fa21c7c216848b14860a8c156900506621bd40ff87c10f56) (ReplayFast.packedGroup 6 0x79cca0904112a230a4d718ec28a071bec61e92c718950f1e65a8cb3078e344456285d70f6e2e8c66f9085328a1f1462789a12aba46fcafe89510cf210ac01197f10fd6424c1a88502878f2e8c1e38d130f5e4a944cd91c714ce26844a889a312c61f843e28a7b19f61c9437d85d703ce26a467685bd2122213cb468233334526a6470866717ce65047d043c797461f842eb81e7302a0f1cd3885bd2122213c3d49b1d245608cc1a3900b30ea19d21e3c5d7072a1bec10189a9133648b48e389a112a2268c4b187b703ce605466183c7098e67f433c955d18a23e8453343c78fc21c9461a8d4b237e57f498e95bd0f8a5fc401183c704c661fc4cc4cc3935226844a889a312c6254c37d839504061c946b28c3d1a6e1f14c3d9ae332824c746618d5e85ff0bfc02c4ccd8efa143a464c8c911ad332e66f8b751a090bfe17f8ce905fe31fc17f8ba319464eac4d692bd14a6339465f8ce1275626bc4a885eb0fc2079c2eb8a6b14de650cc74941b304a483c3a1813102960f94347991b01aa5ba2663c19530b532a6b108cfc85ff32a46408ba31952329467183950f6e6c444d089510e4e1bec6738a7114ea15cc9078517304a0bcc33c868f0d1a0494aae96e91846134417f80b099871b8c7614ca98f6e32a4661947918061beca2e93aa99871edc63794f9275532a663a8f6b193d31d61ca84be989b146ca2f8c7c985357f4aae99412ff230ec01189f918d20e8491e925512f1302e1da90ef0771300e1ca8c6e974f0e546394ba38fa6079c1b09243269219341d0831d06323c2c3ff88030f2a1a941a39a7323e901665f580589727640490986b0970b05dc23486c70b41016602c920c963b1a041cb878985f644ea02ccb1d00b21b5ea4b896d0376532a2cfd6a3037a06dc98c44699036266c97d81770b42167c36b878908d12c766658059163a6444a3b899b25f62adcc834b558e8260aa585c3a31bc9016602c8b3e8dab1e743ff42c38daa168a156c71304e648fc90a831f07320ab4161405980b23332579c66711c2268c71a4aed87360e1c3ca92c095cb1cccd6d4a81873a47a2421c5c932090e9e098950280b301641d342ad8b965a9c96682ac80b3016441a920c869f607c1a743a797d60e9a24bcd771f5d0e9e65487cd092e2a045aa884315ca375460187b70e125884a1b8db7074e660a421ca8116aa1f34665872510852a360c6963d22312a0694d849694fb5c8498c4a098dfa282224bcbeb092d07de39d9a6d29820e7c77f953103ee22b252ac51b0daa259a287c1770a1e1b4422146d5901a1b52529c177308d29363408462906b1f5c1b087ff100619343ca86b311d22a32246c5ed091920764748b0a892f125c5268d291a1a29f4693881d241a588458e94771a32266c40991c7275633fc068844f0bda3844c4d937d09e66afc2e787930f521e6c29192411d8a4e841189556903b29346948d0d0f9a349c61487330f6e2c7441a881c949b332c6668a4d2419123618a80d132fa2c34914848c949b293424b805906c24d6c32688e9100529368428c1687d31fa411e815907d2294a24bc497241916c637d87af3611165e1d1999706ed125e6668c750b622bb42cb84971baa335c1ca872b263636dc2f68d74892f16c46658aed0e4a125c33645b198ea331c58e8ccb0e4a1bec1018c172f2616c471394368b2f2c742cb8cc7199633343db872515da302a32ad0eb354d16c63da8cc28b2f0d8432686550b2e30ecaae91bf02721a943538ed303c6406a2cbc5971b32366c6ce8d0d023e31322cbcb1d198e165c6948d270b6223963e688438df624d22cbc597182d19561b086552aba1a9428147678f9a210a32acb1d198e305c63a85978b2e332a2d3d709298e08cc1ff90ea8b2f1bec1018ccc8a07193461d82350272295217bc6352a2a5decbd48ed51e050a2e1d483151cca615408b95bb068908562b094090771016602c858e842738149b34095834e2bca02cc597003a025402c856f174a084c5c28ba72c4229342f68b9284272e943db8ba7170a2a5c5d14095999a00746c686550a060854540923714ae0254109910105ee5d8c24288e4842736345408dfc812b016410a85c90b9e169c3888dfd1c9237dcda291f10e2217b452b9237102a0cd479f821305160254243842f2d621644011815f36a10256b7a8767012a0702724ca57246e0bdcbb184869bfb48dc4289254822304449bc4d8d803a36326cbce3b1d01363654082150742490a617d047217e065484d4aed8f9a1f2c6cb4a819bfa195632a8503042a00742e494ff1bf5195632a8d8d2dba363402c85030bda48545aa9983150236646ea8aed18052a066178a809b1b007402c85ed1aea3634540ca811c4f1f346544d8d963a30be4d693091c6a332a472c01d242a173c05d94ff2201195628182150ca91bc69c490b28cab48dc00e85cf1bf60594095801f016a4d122d8c72529ad140e59f8059037a0854da292370b6217e424788e50e76591c0dd801d1e7e3924ba68fab0752694c71386550de2140cb9480d710e221b4441889d03b65b0481148e591ca33324d4c3951c6923964728059037625b2281cf451eda3e3c08185031259239647280590b6217e4b239237042a05bc00e8f2b003a677c58e89a9185e3632472c059003a5d322d8d647246e6d1402c82150b5217b40c6818b0b62))) (q (ReplayFast.packedGroup 6 0x13e41d0407382b201cc63f41918c5a004a039c15900b203040398ce90182016465f817704ae06446b38c531b6210fc1d188e70f8a20e20c8d9b70322328a0acc059018201cc1f38159093e348c6848d3309221a5224fc49f0996526c68944cb984a6d3cd9f8d04893f33f468f826b0923079c24f41598922132c0ac8cb485871e143bf878705850566652815919cd13465f18cdd063e66d44c844cb892201cc6604491872a124423784cb1aca30f43d78269074626e2265c3950f9a6d3c4da8c44892301cc64b839504d632f21f3c0590182095e0f3883506c24d242c6858b04ad0b563e68d39136a30ca039c3e700e5083e1e888611242396a039c20f19d2083c16a8d071a2a079c2eb89a900e631e45b3930c85ab32cc0f385d7135201cc5b38ca305aa45ac1f78cda85ab0e8c6239196841f0f9c10742cbb4d24eaa107c20f100e175c0f389a9302a66bc0398c7916ce18bc24f82cb1a2e33ec6138ced1a26309421d87070f5e507496d89a3264e2b2c91d82d517ce260418f8679044e0c443b983e986be3f8a165c62f100e0fa46188d0919f234cc397843b07de1c1c3d7881b13464c9c565923b10662fbc16582d5063e44721f4c49107d1127e1c78397076e0c7c5e644918e0e30943178c6f07de09ac8b58c2d0f6e206c4d1932715960b5441943e9a61a33aa17fc73d05fd083e10783e78e7a175c17fc1e731a60c54cec981504db079c188835f07423f8cbfb426b99866d0a107c20f135209ac62a8c51187a1cc41ca85d703ce66bc61a87072efd09ae2eb81e7335e42146b48d4f1b661ebc32f862f00e636a2107c20f1352308c2eb81e7335e0e544038c110e6201cc5b3826b0e0e10ecbbf8c630f6e145c31783ef103645ac4d189a112ca0dbcc2e426ba61a30e211ec3a31bad083e4d485d703ce66bc135820f00e6324c1ca87070f6e145c32f881b0c5e1e1c4d0899b1bda24749168573329662ec745407383ce08f40398139323508f639b87e1316e226411e426ba10a329211ed81d1fc6189a107c73504d20e543e683a32a6a4ca43be98c282b30e542a08a5281830164d3b805905fe03041078daf1b6a345c5678ad11ad236a492986fb072a05646d989a91b2a05dc21f80c482b318bc40386fb0f5e1a043e39b112276268c4d0932712c62544c56865b0eb6627c3f4823d07ce1344248815910b6259445a826904d6087a107c0c105fe01641368d671b4e083c68a932314f6364a107d10d1b4e2b346d68d6713520fa437b86ff0dfa1be45fe8d4d1b4269c4848820f0f261ea4138966103fd0fa668a8db1159a0fa4231d091004269c43d2879b0f26175cb1c85bd03ce6c74915900b0c423a64692859487d31ecc340862f0e6220246a6843b098e67f44bb897512e6254448191d1238e1fa456192d90a520dbca57426d81820bfc02c826d07d2344463c8d130f5e1c5a1f4c3e91b4658bcca243e9995a0e54b178e3484db26a41368d1119f64b5c685426d93520e541368d8f1b461f2c4da8c29189d09b61ca86fb040630a428140c185fe118c1f48def1b162c4469a8df10182373c68694171be503061f7872d0f9e18bc28d843f14a624e449b8911264e17ac24f849915a6264429e85450ea6132c34297bf1cde2b84438826d01811a5694b85418c822694a7043e980b20bfc23183e90d2a337c6c28de907de1f3c6978517328a15cc4d189a1264e17ac4a888330a82609410e813106a20d1234acd2f072a36146f483ef0e5a1f3c5838b090fca26a46e4851b087e4a5c9dd8a3f127224dc3208911264e17ac4d28499132220cc2a2936f08420374120814d0d290fa61f48d0918f2213c69189a9282e34ca427c6fb1cd10fa64278cdd072a0fa437d950f1036268c99399d519cd0fa637d92531b022ac45578d890f9e1ebc340913b1036268c4d0932712c62544c56865b0eb60fa4c4f484f935232941ca86fb12be3302231c2ff11ca118c6c187311a5a01644278dc703230644529484f9b06379c1f78cfe88c7239417f80591952118c6838c79149a34c2231c05905fe23946549253109e332c68193ab08c626b434092bd14a6372a681cdc51bd6294c1aac35530f9332e6d28d6e909f016417f88e51952332c66d83ef0bae4eac23189b10d0224445038d590b7a213c8c94ccb9b0e35fc3408e729953494c6548d0713526cfc6904ca9a4a626a43e6866d135a4af46518a53197d239665482ff11ca31e46658d0319be4eac1f789af0bd6506a665cc791a32118c3408cca9a331f346828c030b6123961ca88e519be327c9d58cc3935a4c24a704ca985fe330c63c8d0d0e5644444d692bd19524a5c6394d0d9352016267fc5d703ce2d9c8cb4cc385fe01644d488e5072a1f346148c1d136a32ea472c39524a62392614c1e71747490cd91934896cf0ae420691bd08163adc5b386269353175c1e3c1e724864d24c0a8a0d0b1a162c87742ff80b20bfc1e3938b135236bc6da8d171ad2365437d8727072a05dc21f8ba31b6653844d1899b12c64bec2d187851cde2594ca38c54935326a46c98d671b5a34545d18db130fa29ee4d692bd317926a64d48d8f1a22358c1ca846e93531bec4d48d0b258e33ea4d4cba30df60e5410185030e4a557411a867914f611bc4d48d9094f71bec1ca82030a06557433c82350e4a35944d4c7c50f5e44ec40d82f91342) (q (ReplayFast.packedGroup 6 0x50ac1e683ef18324f6434b8c1a824b170ca1484ff0f1a1e543149a73306101ce0c8803700e604942e19797118e5064a87838f194a669439a8269101a33040bb98bd087e24e4161896517c61c1466a412584d2329439a880d198262f43208125071e491c649886119a9049666098bd0c8205dc4068c932fa621843c38a5919c62f8c66a87bf34d901ce0c880732f2e231c1c783a304d205c41498cbd024a329a0b8c3a3192e20f464a4073806e064439983a304d220340b8838f248e09dc0ba823d0f8a01cc54f8ca680e701cc1078cb8847b007465e8073196105d600e8733074609a40ba87c527d2325a0bacd6d15522a9c5058d7a82e30abc16a812502e205dc6534171874609a44de8ca6824b1ecc3e283a30a2e08f42b99a3d02ea05c44d789ad123a17ac1b9985b1226506cc749a19065604941f58a9c85ab1ccc1d1826906f60b540398c9686f73574c468d36855f00741d18269055e0dec281c17719790dee1d18269137a08f46c842af9ada62346a04191803a175c2df81e708b20abcc98878d0f2a69ca01bcc4909ee00dc0c88c232f2e170c624837b02ee110c609437b98b6312c2b995092832315a0c8c37b0b863304134880d334a50649ac8cd5032232921bdc5c3074645e201bc4f7003a00dc6118c490a060dec21e98731272190447089b30a46131c73a987d08be3182291ca4b18790dee62d8c3f30c210ec2639b43145a315a01bcc49006e0dec64986fd071e491c66098730c7a33521bdc26919261bf42918cc0806f312401b82770dfa0e3c1d18269248e14a40bb837b0ef22b7a294c6fd074614a421d84c70b2e299cd1e8d908b2f0e8c4d889ad11c267b48f284650f0e067c95845299ada26746b542778746321c0bb8ec7190900de1d18269189209dc37e9539006d09de13b81770b2e0e8c1348ec7137a359213bc2771a89148e0bb8ac88a0730dc6d28c34806f501c28186fd006e325a281c2771a6d13de3a684598bae16fc0f3801d0c4668b4d05427785aa4eac4d692bd14a6321a029c27700a631fa039c7cd27d1014e0398ab700a50f1e85f8f9d032e426a04ad9c1012a27f2029c07300a6016417fc0c10a05076e7da9163034e417a029c07300b209dc17f805903ce016403983c70bc2014cd8f96c680a7016403983c700a613c427b85e1302a2b641dc84f5076a14a495084eb04ee185c0ed868518d6148c22c468580760e8c3fb8c5318ca15ccab641db89e213dc2f0981515b20ee427a83b50a524a84275908b21823e7c8bb913f22fa055c06f81db11b25ef2294c44f102618d43a0852880a70164029807304ee0bfa2aac1c5247a1f6a029c05903ce01cc02c85e104ee0f1c029862688b3203413483a31b6a37cc6f78d5b1be21554317872f0dfa264c4c6896312ca246c3ad84591cb515569078db48a4737cc6f786811be1118e29184b680a7178402986850bc2155423185e10d4e071ca7f8a7c8d4f3a64aa5964710a633a41d18c2080a7113c2aa87410fc2607402984b7027205ac06783ff15d6191a34ac1ad2c491a162f08619325e5f940d79a8d097119ce1c88be08cbf1d043e998b70b4e078432dc3f90d4a531a323d0eb1331169e3e986a718bd0f9e1fc8ad907cd0bfe2d38c6b18a631740bb82ff08861c9463345a7997e33a42a0c17707461ccc7388cb289f30e8c0bb8ec684ef01cc55b807304ee0bfc02c449f89ea17840f386270aaa3afc926864689231ac4d63937d2a3a5bf454542ff89ea17840f3862705fe095c72884910d624d3c2148c413019124612b84f50bc2079c3138e5133ce155439d85cd244e00542148341301a169cb77840884ef127c640849f00b201cc13b849109f229fc6888cdf0f6e118c67993cf1c02268448e85eb12a2616cc748f573049124624f805900e609dc24844cb8f8a1f3468944918df61edc2488c7909964a7a248c05903ce1bec03985e10a8231c462695ad174e268c4b184908a83016403987b70bc2079c37d9b111346258c248854118e1169e3f0835f123e6c7491483e7089a0f2a2a0cc4d18e512463a087e1302a113c24885a70cf267f426184b700a6148e1fc83e701962b62060c7e1018113e666f8d11369e3472265c7cb1336471c901449f80e601641e3849f0996338c0f384cb072a1bec27c87af3622148c4d189a11b52258c4a8989f3326611227cc4cb0a4636ca265c50309960e5428196ff09f1140e2f081e7302a03443a48503161a48a471c805289f30e5437d8203183d127e02c8073078e127c2f081e709f2338a24fc7e101820e5424f83a70a7b1bec1018c128a53388c1d0452399c6339c2b99b4719b9140e2f081e7302a676cca889f9022e1aaa27cccb5328a26844a8891d0e821f84c0a8ce714e229d4c2d9825241e049412686790d1a5c2433896e9045a0ffc1fc80d5123e01fa248c1c5027254bc2918490893f1f8406085e103ce127c265d0851839127e3db96230fc203041ca86fb040630541ca87b7362226844a887e101821d04c0a8c1f241e609433c83510ce2169c1f381c689231d043f098152a5e071c3d48525019e032c339802a87cf032c06787e107fe0fe448f9011045a01fa1e3c07304ee01621d3d085189d09de2f083c682b3232465740c1a20e09da039c0c12c36030402c815900e509b68df83a729a50566cec831531a61cf4136835f00d2) (ReplayFast.packedGroup 6 0xa4e97c896d03760a4a178c28b194e4a6c9d589ad26120a2c16ac19127ca2f52161c399242a0edc1da818924ca0c7405a8094855f0164012828b192d0a4e1b0883f14190a2e2eb8a8c850319e4364423d872e1bec5f192c717a106461cb8bd480a71c9437d977f1979009601b8ab7004a32040128c7100b200dc17f805900a600dc012823d0bc2079c00e93eb032213d4387873b33a64d44cf38627326a088c19184372e8216fca7f91d3028a057c6368bcd014e31cc28d9a851ea23e447b78f4701ce040c49641918bc2079c9f5801d101208f411180bb03220a0468e8c2b19e62fb421e91d70e660994053870b1c1a4ae2140c0bb050231b40538fb685031c945f287cd2fae2fa211ec5e103ce0074a61839f27d61e343ca87bf33c2677c0f385e1253207a41da83b7025e3c441ae831f09e2189c21498690972531c067972112f23d640c94025806e2adc01b8053004a01620b8c26730a622dc97d922d1075009601285e103ce4fac0b884f50e1e1cecce999e72fee189cc9a94ff06461c3c2cd880f0dbe1a841578825051505c6012817119c605dc65785e103ce4fac11e8967127a678c41b837705fe307211ec01d19be530c3df8caf191a50ac66741718bc2079c9f58025047a0a04649817117c50a0600e817729861efc6498ce7305e335211ec5e103ce4fac392823d1b4a2f4c0b88c84847b0074a6187bf0e4a05dc6d28cb1195660bc642402585020094660801d044617840f393eb047a02ec65d84f50e1e661c3138c1529fe0e8c429423d803a088c2f081e727d6677c1cf8c15047a0e8c1498554850316fcc9785e103ce00749f58623050201ca157c9f92bc50a0665b954b1d321882012c0250322329a092d2650769009600e82230bc2079c9f58025334a188c05d8072804b064400e82230bc2079c9f5874d055e0094d2e89f9047a049441388251b9a3544c1482c2804b17840f393eb003a088c05d880f33b64c64a7f923d025a04bcb2d81c70c4e009400f821b095a129c250828107763974a7341258f9a064400e82230bc2079c9f5816f34ba27e411e838f104e2094c148b0b05fe316c61b812518ad0abe00e82230bc2079c9f594c3073e1e3411e82ae858763b46e042af83ce17841498979025a04bccce8027123d0a4eb9081c6847b59ecaa5809484473a64a0541918bc216fc227992f34566564b3d86db0e3a02440f3990c80e76434b239344806f0164d3b8037190201cc01b805300b200740c8822319f615ac689422380b2014c01b8073003a0644d458c6e832331c463784cb101e145c0c8870f047a170cd1688c728326b2468f8af71a3615ccbbb8c790e6e088a11ec517047a347c67787b30ae64eac4d7891d12a214b43f483cd07a219e49ec8d1a847b16fcd90419194fe347466f85bf0bae5f94920802122164eac4d785eb12a263a4a0d982502620fbc1a88c790fc2581a039c03700a601640c880731a1234cc68b851709ee348c9c98937123a254472d83cd0ae61f2490796010cf24f64695407380b2014c01b819100e608f467d8d1304ef0d5494b423d89961c9488889ad257a4a5c3929111135a4af44d789510bd6247428d8d050f6615ccc12941b241e259c72d86d31216105c1df868102e619fa039c03700b2014c0c8874d00e608f42e184f71a3e15cca8494191a3501ce02c8053006e06443a6827700e608f622c8d0a80e71c949d589b1135e254c11e85eb12a20a4c21d84f71a3e61ec0398d1a852729e46778cf50bae505cc1298e9248231e41a881310fc208cc1a542778e9a116467e4191af2e06446848cf91a2e131c13b8d23252e24e44708911158639d450383cd052634aa13bd79719f216fc2eb97e527aa5064d2783df031634ac38e80b907a26b3c5f7419184ee0642149c3ef2b8e4f6213bc7252f2e1eec13b843f2ffa33b494b97d712721f0c03989f71a1d09debcb827719da342c2df85d72fca50641ef93e11a1d09de3929797275626c4470823d349e1c74d908cef0cce2fa211ec8e10b7e33bc21d84c700e639d468d41918e4a5e5c67d8ceb03226b6c67e4191af2e33ac2df85d72fca50641ef93e11a0105d637f82fb04ca0a6a01bc05934ee014c02c803702ea064400e823d196a543c6528277317a24dc4a88ce319ce671ccec85730f92662213bcdc915c609da11ec03702ea064400e8293192a1cc44068edd047a05dcc5e843f127232bc6588bd32f8a1ecc1c88267190a0b0c95f423d83ce363c55a823c852700dc0ba8191003a3b7428b82af02ee259c49c891105261c3cce3831533b25f14cc384350986141c16a8731087e127405e82ed00962b6216acc83350a2f42149c17712ce24dc2f58cdf193e678c3d993fd28360a4c09883ef0652534c66b42af9976291413b42938f9a05dc52a42778e1e671ccec998704c20fa211ec70f062a676418883e9330d064601b801d0bae16fc0f38459337e67620bac03702ea13dc65287271dba33045f18177317a10fc4784175806e13dc00e81750e4a3b740c88ca702ee62f421f864111e226ccc3e8bfa83231c940c88da5283232f45278cb883231c942e18da517aa321c65e987d22da199a0bac4f7192a1c946d28c9682e30e4417841258ae656e2039c4c708bd00de01b819100e6079c00e8c11182a4a5c49b891d0bd630740928c1d183e304c6078e5b2836)))) (q (q (ReplayFast.packedGroup 6 0x5e741928365a8b2210a1a5ccb5057a33a46608be319261c2c05393b1290e24e43da88e119aa147ca6c432183f2054c65a8ce30446330428d801d057a2f8c37f8ce9160a4c94179819511b50bae7cb97c722b10af66748ab317c5054e0fc82230bda007454698db0566054c65a42b3803a17b454683a101220acc276849085671cec00e85ed089e17ecd0082b309e66cf457f81af27310ace2fd844f0bda0a8400e9a010b9e6afcb3d82eb2001054e00e85ed151a0e8411185fb02a603443a48e1131360134213821b1c8248a47ae421baf4655dc1db4153803a17b454698db0742088c2fd87d706c20acc15e8153043601f46788a39035a0eda10dc3610bf6086c0f181df035a116c6a9421b8bf60edc10d85912a41054e2f682bd06c2193422788130b761e4c3d49b1d26965894190807700fa33c427483b7036647840a943218fae4e842c89291205613bcbf742bd86c219343a0865b0b4e39043c58327076d0ace00e85ed151a636c1d082b283f3007494d86bd33be07e4190873b0e2662ac18f8eff26ee4dc43c7935d0d6a6cd415e83418fae0d0215ec31f06d20af47688b0f07566602190d29b03f20c821a0c64d14721e2c09c8c0a864335246718ce91c6a1edc4cd92fb19022e14660430f93f219340c9813d1aa9091e39d831f1dfe091c150c047009a13020fcc5ed089e4a6ccef82230bf607e40c583210fae0d84326830f05421e54885833126861ffcbdd923714ae0d149c087a926d601fa150c3610c9a17ec1b296250d2a06e460582a109d238ba190c1f90e821f4cc5b82af061f17b411185fb0b9e46d2175c79303c6116c52041f98bda113c11185fb0b761e4c3cd836126866c740fc87fe856717b42fd85cf22c10abe38f818b030e17b422788130e8249b4138924121d616ac1ff8a4308e612da149c2732bed070e0e1839b004908b62eb898e844701640e1802503ce00741cd89bf2526522c04782230129070e0c28ab70479024639d96fd26fa02420c2c23d004a01641598059047a00940e182af19c2016411e8025055e070c94d8ce905260bac1578293065e17840f398150fc269cc0c2830f19c24a6c6598ce518422f8466987cd0f6208b2187c5e103ce605434e869b1c7224141a0862685d732cc6728c2119b62f8452586811de61b22159ce4b061d0a062ca8626845b0cbc2f081e7302a1f841169a73132606144b1828085274a6c14585e103ce60541498a0d26920acc465858b04a227a411b8fd3097209b6014840883870164012823d055e0a2c13682eb0386337c3d78cbb2c4632ba0e1c059004a08f4175929b064208c41bd9b111346258c0e1830f19622f4c6098cad0d021b220e1d29b06f608c4d8889a112a2268c4b181c319610c8602c8025047a0abc13682eb25360a2c3e69621032216c465e430f8bc2079cc0a830e85d74a6c428832f055e0a2c2f081e7302a0baa157c28b0bc2079c27a83df33ce12442e6426d8696009402c823d0bc2079cc0a832f25360c8406087e134e6061433c826d18aa36bc6d9837b17fe1ca43c4426d804a4a6c02c823d04da337ca3a87af0f920abca704321804a01642f081e7302a0c84187c93101a218c43a486ab061e48a42268e3909790d2e02c832b847a1784195849f064a11f2195c059004a0a2c11e85e103ce6054197885125360bae1498a0d06ca4d244658cf129fe59444f491f5321a0cac25c82eb2ee649ec2e6432b8c2e01ca159c7410fa662dc32d85e1065e0d942d382b30e821f4cc5b85e1065e197c1b285a70b9a0e12190c0252536308c6738cdd19c62f8c3978b1c84631ebc65841c3838617840f39815065e1f841169a730f8a061462a828117fd070e2f081e7302a24c40688a31300a08c40c481c307fe3cba136c0590df608f4012826d0f5e1f2494f82af93422544116c5e103ce60543a0832f0fc269cc0c286790fd60d441a38349045a08cc334813d1c7243da0c2c7e110a2531cb84827707f208b40c2813d06cd09de3f094c72e120ffc190426d84da5884673426d851632f211ec05934ee009402c82af047a0d2c13b826d065637c2136cdb51b160dcc6f987c9087e146c97c816f0b4624e449b93270bd667541368dee84ef0abc012834b00b209dc195c59b2f8a173449881e706560e04cec96fd27ee41740de910084ef08f4157834b08b2359c6d6802500b20dcc13b8db088b30abc11e802508b20d2a136c32f04d91166d458d830e4a62c4221434b847a33a411e834b19650fae13f973c87bf079c17f434b855e08f4cdb9b3f194608f6012823d055e01641a583de87d35c84944906687bf329494b864107bd0c765f1831d19cd0f7e4d2832b29be2f8a1aac16f03890d2e157823d06960d54d45846f06f70e5c5e94355855e08f41a58025192a0d54a6f8bd086e70cbc149804b26950d564cd92fb3162259a1a5c02500b20cae0f3948e863b1ebcd92423d855e009402c823d03ce0cac17f880b184632945f1843f252e1c2449c8641134a0c72195c80b194a10fc94b89390c8226946118ce30df60c7494d8be2847b0abc0128059047a325494d8c13178e2f4a11eda8b369e08f412b8ca0847b4a6c3e6851b2886266c64f823d1c690c76d92877924750bfe1cc995685e3320c3a79ada855f009402c82af051632fa157c02500b20abc1458cc0855f009402c82f1055d) (q (ReplayFast.packedGroup 6 0x9dc13e8cbb052713e460e427d9a3a33cc5728c2a84ef17ec3928a4b1366215410b857533ba6a4c7a48da5190d085e63e8da51979067eda78cba82eb17ec0ba871d073a171cbc7946282eb17ec2e58399242a0b0c0ef92cd0252076a0acc1530076088c2fd8813089e17b40cf81590e3a5304a54858f042e32c46578c85147a3e8476684d70dfa2bec656817522e1085e2fd858f1d9a085c13b8c1d18f60e8c8ba42778f9a292ca849a93135e322c138c5173191085e66f827d191d056611185fb033e054c01d99df042e32c46598fa10f8a056210bc1f90445081663e8ce5183e0e54585419f86ce0634d0041538076088c0a98cb519ce33046718a011925054e0a9871d101e00ec11185ed089e1af42fd8a7719ce338c64984d70dfa2bec66e874102ea118c25e41758bda113c3a086f504ea09c4d35864682a7054c01d82230bf63524cef81750b963c74674819f1b2a36bc6a78d1718aa1bec39482aa833f33a46738cc12792324a0bac2230bf668040c3818b196a33a453b8ce719c6324c611857528f61bec26b8729368e268c66e89632c0a09da0a9c273150248fc11185fb0b960e6414991628077088c01d815302ea067c38891cb003a0e849bc934f26e20c944748ed10769067e0cf85fb102a1c448e5873b088a00743b793790dea0c9413f92551085067e38884ed2396111440985ed15fe1ac4c0080cf0c661ef41eb83d50d52191cb87936882eb00ecc55815382ea32bc00e817502a6085c0cf821b0e4a0c84653834b0df60814910434b9a2a05dc4a592111b4e0304629432182a6085c0ba8223003a067c2fd8321126218c48dd85c9025a0eb4c8697b31bf50c860a98725003a05d40cf821b17a632cc51e8c1310960bec3bb87cb2a5632b433c885112da04f413b419f995e677c00e929b023e32ca0bac21702a60d2c00e87cd033e51d41b4801d0446067ca3a81750f9a371c60083211095067e1118175003a1c9452589b1135a258c98482d513be3694bfe816f0d8e067c1328c7e833f18c498197ff05f20ea43ca879d0eba19e43fe4175803a1f340ba9475033e0da628d944313360d04670419f98b2371c6008733109505d600e81f9003a292c4d693090bf6172416a89df02de05d41c7819f033a522c1c48f5507d63d120baca4b136621544d888bd097e2f846108c0502ea065c30142d585aa32fa1a5c1530446677c00e929b03f1085e01d8153042e0d2c00e85ed151a2f4c6598c71147a201460980d10e923844c4d8b0d24523904213807e8697007410b8153247e32cc1b499df247e0d2a1b4c39518e10d2e657853d18e1085e00e821702a617b454683a122ce51d412382658df60da210bc01d0446054c91f99df03f307e410b8c21072a303210bcc21097e30720fcc7cd0e6619b44d789ad136624748f2930910aa07e4a3c95ad18fe301430181990346122c3be94f683f31f34399866d136621544d7891d03f231fc6028517242254d4301877d317507e63e687330cda26b498494768077054c111803b04ca007410b81f90bf6172c10d834b06e60e848b143739c9e64a41b98c3535be2f221b9d9290e660dcc5f88d4d0e1248848da816f268a06d44b643738e66086c65993c326350d2e2fd85cb17ee35140538fb52ff653d42418dfa842f007410b4265803a0992159d8530da26b6a132c22302a600ec0fc85fb0b960acc13283a10696091c8b1434b869653d424185ae84cb17ec2e588091c9e64a41a58cbf192230845f093b1087a1ccc38580a704ca24e4705896486971f348da8fb505d6146ca21899b06821eac0cf81b121490d066dc931a85d7321c0538bd4856700ec10bc73b0e26677c18f8eff26e25c9c9ae86b5042e0d841a0421787322c0cb04821684370dec65941f9803a113c2f688bb0bf668040c3954b03f2086c15942478ce631fa10dcfb7034a069c86a959120c107e622785ed048d00ee00e803a821326c44d68f99136500ee0848153044617ec2e5834b007632bc10d99df07420dcc1bd8e351346266c4d288e125f621540fc8bf71a8a135c05382ea8437329c6598c851f42533a0fcdad910ae33b201dc34b0212088c0a9803b03f2350c10d43218e56030466b403bb3be0e046a1803b064231ec0bb8cba8077371c01d883d1a590e0652589ad257a0e0454b84bf0ef62e9c1ca93af18d90e0652589ad257a1c9465f8da5276233da1a5c10902a64a6c1a58caf04461c941b9837b17a6329c64293c310950dce5fa87251b262ff46a6843d014e26ac26b84650f026cba1a5d29b0212054c0fc9475043732ec6708aa1191907e639281f9197e6b6c64841f9949626b4984872505aa12fcd6d8397179d04260a9834b003a088c2fd9a0102de06341d0821b03f20dcc3928bf517a632cc6388fa102110dce5fc8c4f1b5a201468841f986e6350c0fc8ce086e72fd452589b1117a0da45f08c91184231fc1c899ac86d3292c4d69309097e56d4547421b9c22626c213821a869700741a5436784e60634af6839d0f520e2a1a5c153044617ecd00818d33be0d2c6598caf023f31c408f8c12869717ecd00818d02de0c84670925105210c862fd81f928f20e545258a9718da3d244d889b30f6a23844b1885518ee56fc30287190cf2069423090a883f31f3425f8c7b161630720a9c2230bf61af40fc8153003a0c843c7834b26f2) (ReplayFast.packedGroup 6 0x26b40a98c7107222c020a9ccb1279632ac7669508823f32c411185ed151a31c41c8811f3456321208fc6ff09ae230457d8c130213030465640a780a6005c01d821b196a029c0848bd31962329c65987c50f5e1c2442584690e6631c47278c128213014c01d81531969033e2f68091089e22ec15086b126fa0f9c5c940a7802e17b454683a100a6086c8b34053802e00ec11185fb019e0424407819100a60e3c053997725821e343c887950b8e5e748e59379269e0c8c1929459320269cc8e240a7844606441c787cd04fa146c10b94430aea250430185ff0332130c4ef844312ce376c5308733126e582419b8c1d0bd63c1cd7b8aa480a7088c01d8017019e04240c8880f0f9a17ec053873b0e1e047c28d944312322504029844526f2163c76683251e32457c301812132023ec41e681a10a5d014e3e6851b2886250445b870f0e76014c2ba82470bfe1eb43be84c32582143c373839b179a31b417c82b280a71f3428d8bdf00a6323a08fc73b0bf632f4770811f12fe30543d9873305be091a08fc70f05d664d47d88f9d023e53fc1cd821318e62c2c10a83151829029e111803b019e04240c887cd0bf6123c13e851b288625044c582170aea180c2ff80a708ae05c40b98c7b14be296c6668a2882e71ecc0b941718e3611141cd88cf0b1e522c81f819513be110c3998c1c814f088c06787cd0076005c084819104fa146ca218941042e15d430181cf03a217fc48088b70bf6029c13b82c902e21c946d28f4882e32f7463d8a5f14b632341338171348a509414e40a78f9a146ca2189410aea180c0e781d1120222dc9e5839b2c1264a410c829317ba297c52d8c8d35b6029c1599a450e6650947ba4293aa126a4c64542178f9a202466f872513be085c0b793cb07360e1c66883290f7219da13ec7cd1976292c0cf89ae848f25044c585ff0fd2130c33c89b683ef1c3c2ba99c7330e19e42618995259d05ce3e685750a36510c4c587e9128217fc210868102e506462fd858f3575042611180cf0f9a005c01d810903ee09942ba8191048e32fc28d94431282180c0cc89df088651d43998e4f18410646da7819084cb33941cb8bde83ef088c01d80cf002e0424132857503ed09963e68ce5197a0d0428d8a92840b25044c583d883ef17ec0ac41738f9a146ca2189410c06073c3928a4b13be5ff436989af02e611042f5867e8213088c2f68a8d074207dc2ba810903f3091c1ca8a8e821317b411185fb021107de2f68a8d19ca29a463e8bdf04ca201466f848d183d04262c7915c819f005c01d8223091e033c084845703ee01b46738a7514e233045f18c810f9215d4d198b0102ee099c4928943131a59bca9186030bfe24f420981d1039e20dc1bc877d259e1fb4514868f2dd107de01d8017019e088c674831d19ce29d45388cc117c61ebc4d089a50f9215d438485eb12a22154704952306fa1fb43018417029609341a941098076005c06782230bf6163c084411f875a5c14016410999ce15d42fd85c72355033e11185ed151a033c2b89a2b0bf6163c15e83a122bd033e35e82230bf6163c2b88be31926029c06797fb1f61033e2f6844f102616ec3c9879b022a3ec4851905b29ea06548674053814e1c2ca219a85283e22dc26189ad0ee219b417c86d10535005e00b87130e76014c40794c1063e69b41cf802d0f7e3bfcc559531054e096c3604053823e005c39d803b04460c7ccef80532396042406782710f9a08140fb8cbf18fe13e461041f78f9a6d3c3d781f703f2663460a40cf89da17b457f80cf0bf6163c8e58ecd1e2622b43ef82af2cf606bc5c99059219a0aa40d1915c82131dbc9694053b3be0c7c39d82230bf6042402982710f9a08140fc827d197e1504610427db69e0e5464384d51829081663e85030409014e90a8399144e014a084c2230bf6113c2f69a0105423df408441f98f9a31fc60687af0e6619b40fbc575135e26cc4a8885503f1047e00b82230bf6047c18f9379334a07dc2e3411f8d7a005c01d82230bf60c7c029811f091219e465a8d4919d2339ca7087c90aea1ebcb09411f996a088c2fd86bd00a6352408f8ce919822a8464941f9a59e19e4cfd97b4823f1af42fd844f0bda0a84084c5cf1311014e39d881504e64b4c1568399310e0bd4d9a4017802e0424222803b0446047c02994a903f24a6c138cca718e2304c7d0817711ce28820fcc44529524a6c0fc8cbb052631ea0fcc7cd0e4a292c4d789b3123a2154766819f13be180c6638216833f25440cf82711979067e65c8a0f1979014e08f801700764a6c0298153995e32c465987c50462261a029c05319be067c67040538e4a292c4d692bd02a6014cda78da518fd014e6398cbf072a014a0a9cc7d19ca6b6465e411f821217b40a985ed0212005c111923f03f2677c659811f074e344208fd9df023d07e60fc8f230e92498a00bc03b0446005c94d827d196a338c28b8c8119ce33043e49671348224dc50798c919a909f694d80170076338c6a48c8119d2339c66087af0df611a20bac57502b3163cc8f4017821200ec2f6923f002e054e1cf8830802f338c11185fb0b1e37646a4915f196a3524a8788130d7a11146738ce929c26d1c4d08cdd123a25443a08e5b141e4b3c15283cd002e3352084c03b0446054c0ac817533be09dc6578cb1194e3214084987c84ef))) (q (ReplayFast.packedGroup 6 0x268cc7c8963042d014e0388017047a014c65180cf19b61f3c1f78109197e301451f41099946336c1f785ef21ca525c6708ce507e215d434091912ade46b2067c73f0fb25134b22934d0bde33946708cbf014f1334644405380e2005c11e8053014e033c94b8939126e190448889630bd6269408481592c36337c5248cd682b310fc39384cd191212641f78cd88213146c408810919ae1f3c1f7894f0a8a08741b0821882131f441f88959254a19e43d687fa819f029c2fd80cf1c660424770815882131d5c872947919be335ca7087c90aea0fbc4d085eb254d033ea4b88110bde38cc65d40a78e7e1f64da0944d2c8a4d342f78091087e029c3578cde814f4a5c32089a5127218d437d84cd1c6a2824ada8c89071e09946478c7d2c120cdc4ad4091997a3b8457c8cba80a7005c11e80710bf6029c0298c9f102205d46504053847a029c0488c9d00a61bec64b86d718de300c3db8468814f024464e85ef21ca525c64f805380a63282048c73f0fb25134b22934d0bde328464f8c970f921ebc2ba86fb0a364a9470489a10cf217aca1f98f880e3005c11e8091192a32cc65a8a3d019e029c638839504d632c40848caf00e26a746564109996631c41ca8cb5146e1d3437d8e350406268c4cd89a51826258c8e3885512b262e410a40a7819e005c0488c95196a0424657929b0e6232cc51e821b17a609ac4258cb10f96029c656410986d6005c0488c95196a1cc411e8cb3146e28ec37d84cd258e329c91f821b17a602c434587b705a215dc18082fb0606073c5b2885f11d60e92067c017047a024464a8cb5196632143839127194e204c0848caf019e48fc6388395040609ac60981911961033e659821b019e2f4a084c0911966005c11e8cb5192a449c6538707098a1cc451b874d021248fc63883952b6a02c410189a31336269417c8c1312c6471c42a826f2b2e0852084ccb304362bcc5e940718e221f4c34f935d00e24d0c3ca8896812302446748109002e08f465193ab19ca15d44d98855135e25445378a6b0eb217fc0e881cf0992054e907811f304904260848091002e08f46518ce9275626cc42a89af0bd61f340a98ce10e22328c60285ff2466130c1f7962919b5054e00b8091194608f467493ab1366215460299ca8213005c0488ce914c608f2048c017047a04240b8817310b24eac4d789ad123a4c241238091044651dc1ca8c7d0f5e15d40a98758812317ec2fc8ee10121091e12393ab135a4c24a2d8b7504e251dc1c78397072a31dc5e6933f0d520c7c77f940108ea4062138d94518f5091e9d589ad26122164111929b05a9088ea2d923f031a0cd4a3b838f072e0cdcafd964917b227ec3ca829882e7005c11e810902e229d4538817319ce1f243d78575048e352411194e0848f339c3d787c9100e091c18e929f247e518c3628cc10652146ca099296848f1ebc2ba87c914e229d4111c9a1134a254442a92cf0fda17fc3018421049a133c0e796e882e708f40b88e3319c61c440b98d49190265144d28855134224744d19327117a2c1428b87b729ee6b14a309201317606841e684c3267e58a4cc38cd519ba134461187011066099c4ab82cf053505ce7198ce314ee4a6c0538be3057a33749f287cf07de26842f5923282e3115c6528a2f14661f340b88c9f02e632843d78575288e17fc3018a29131a51144c5417382e631bcca2899b238e4c8ccc68c9d26ca30420b9ca352536029c5e89465193905c652584bf135a0e3c1cb8c03257a2f44a7e923f02de49c464b4153834653da084c017047a04240a98173275626c44d689b311c24c2442a8223191e1ebc1358a97364a0e546468bcf02e231b20b9cc9319ce1ebca174153994a28bc5198c8319421f34a3d87af0aea2684a2385ff0c06254426c84d3039e4b3c3f6811f849a5ba2084c23d021205cc9d589b1135a26cc470930910aa516c1118c8b2f9e08f40848173275626c447089ad261226cc42a822312c621642fd850902a6047c6468c7518d9088e3838222823f48fc0c6992917e64a7c41187ad071e51d4afd83370f3a047a0a9c5fb197613340a9417399261c1c084843b0d7a08f440382470f1e09c494d8173063e1c4c6a48c8118464d7441182690c563372138cbe3057a033e06793e4848f042411e8e3319c5054e2fc8152821332946418707048e04246378c032b6a080c4cd8c11238e4c8c9b28c9c821308f464185fb253664a40848bd0848f327c17884bf192e0e5c601923f17a1088e90e92d1034a485a10cc13106890816a218204842f19e44ac4215a6461cc46d18abf0df613344ac99cb0d1602c421181cd03a2073c17c824b076e38949fd42138d6620720c8d0fb02e70c7c39e892733ae5f74b9383e882e309cc1cc82ff29fa4b34c4341538a12172c8d0411f8e6213345fa99cb0eb618142b78679039a20049fb8f428213173cd6f40cf9346238495d40a78fa61cdc34f8071346e0cbc44b40918b1e46a2029c575368d005e55b801680774de419291cb102a1dbc1b2979c802f005c01d82230bf6014c053811f0e1e2f4c04880cf27960e6c576920915d24984d63858f1d9a0624276937921e6054cb289af0819f329c65a822304e231c41c8894b021102465e985fb0bda033c048858f1d9a6874642415387362bb40d89398823f088c65a8bd3196232bc08f8ca730fa) (q (ReplayFast.packedGroup 6 0x30442b58c1484ff1d54169904b1f863fcc13f8ffc85d7516423c88672f761dca174c651002d0b0e2b080a884270ee40f181df03ce005c1618047036e084c14e42c3802e487c00b83b903be044c0da82c3121d044e089812a85bf1b8c9aa42138766001c1098802851f079c3ea80072f2a15a4401804d11d1028616f80a1051e0c1c7e042df9e523a6c7a642c38772079c16142d5abde44848f587a12c6a66f2168c0f505a10a460a187e304a60a4451c9a35080627e2168c171307907ee0fd98e6854f19a4bdd427f8fce2812069c3870f3a0e2413f93032c7a072c15380d280d744840358f34859f1f8c51c42c3801a005a15ec14303810ace40a8982855f3bd49bf84548517224c14542ad82962812155d69d1dd90aa61fb83fb0e950a9eb048337054b00ac79e9a9e854315940268f76853b050c0ba429b8f1a1e4c2b34299a336415429591808007010444e88a110fe000c42e429393f20a460a187e30aad04fec0a81430fc604fa145d0690c9205347ff42899df219a435f426b965614d41354273a51a09cc2438077270904fed7f813e84fb10ccbac42778fc608b2139d8ff05d2121a0bac7e303d608b43d4817484e3094c00b426ba16a05440aa902084633cc41188fca827f69747bb813f032509962c4858700fd091e8278642812f18d404b423d8d4a280a118c1a11f7508b60a1950b03d5086e906821b04461334302894312824af48e39297198261f465e422399c6337c3a7963e843748346528ca10e9e6b74ad44219b4ba06ec3f181eb068a1934187928f30d61ea417382511472230c04c927f14a1085e3f1835d23f62a1c3728688842b005c12983a0841f17cc2ee87e31b7a07ac198864d0f52230c24399170ad24a34240842483ef07d49a341e58bfa192a0e8c9f9080e109c94681c308a9073eadd8a86838734ec77a419f982e30546088c1d05b2307a0cdc4270a2105d62b68173a8fe49120b8c0f50c2256520b0d03d212e066c7c941098212426a0acc16127e104269599046814b05ac2c8409590be02464428e9c80e31334302894312824af422340538f9e386a01bd44303c9005e02980a500e201640e188c7002e00dc949870f10561e54a6281e7076e522c192809480e30294b0d807100a600746588053003a005c04885fb0bf217ec084409180a600742fd858f012201c400b8c9500e2014c00e8cb51d9a3954642408f8b1e023a052c07100a600746578cb1014a01640f38053002e00dc1cd948b137e4a4cc94806d27960074038809518d2486c1978ddd24161a04343987d0f1a357c6a38d9f141226c2052c053003a01c465880a500e2005c64a8caf05b2329a0a9dadd233d04262c79add235d029608480a500e2014c00e8cb08213005c02c828b006d02963f28071002e3b3464a8caf06c6644465a408f8af2467a038c053002e01c404785fb003a04240a98159197a4a5c49c893725f624442f589410b1e3b34b0d801d197a10fc28d80a50bf6203c67385f90e621f34789853f147e04c41f183ef19b21cdc0b884c3330e3fc4432802c82e3180424e81cd306d05660298153021201c4047801702b200742fd8c8f11e633443df817134da336435c8bde82a70424029801d00e2023c66f8727099a054c65e843f252e24e432089111366126452583ef19ce0dd466c4153811e01c40848053003a337c26685fb002e163c0b980cf19cd0426084961b00e2054c029801d0bf6163c2ba8017103d054e029801d00e217ec2c781090aea023c872815902a613146499b43276e1d6428b87b3135e46ac2d499712145054e08490e500a6007403885fb0b1e15d4047801702a623140978175073e0c7c923953113ae5f7c9448e55276e167c8878c0f280a44ba0bac5fb118a04bc00e858f2f8e05d20c8c267101a52d20bad1ab235e416c7d885a90336428a0a9c01d0bf6163c8cf41098f9201c42ba8053003a023c2fd815306ea163c0ba8109099a32ec7998cd6821315d40848cbb071a335a084c7c9021232240cf894482eb15d42f791ae82a701c4029808f02ea133426484cf19c6297c52d8731368658fc4d781cf12a2054a0bad9dd0f9225144a091c73686338c28b98c9142a33520b9c5fb0bde68ac2848571233905c639b870f0d2e54743df9aeb085a47fa0acc053003a01c42fd858f0121042626699dc819f1334148408f80a6023c1ba85f1003a01c400b80cf194231bc64e9671126e586cc7889511c1d033ec888c96811f005c03885fb011e166c2fc8053003a4cca047c08f00a6007403885fb002e163c2b8801d194a328463787cd0a2e1ecc0678c9f2a12292c64d98c9135d033e00e8ca103ee45dc1d18c10812317042248091279a66943c991f92ef227ccc0d990c812359ec096852523f1023e038805300da4f2c00e8017192e32847668c9b031a54245768c9e80e3014c00b8059004a070c949822d118e491c03881e7003a01b44048731105a023ca4586a10c166cfc5ea82eb190e32f465c85170f7215cc1078ad505123e52038cc971906326c00e942b1941014e00b823d00e2014c64a8cb3012232b40678ca7021232c41188159195e4d343ce926929c2086c1ca946318e1056634092a51ff22562084c811109e32ba067c091195a17ec2f790e5292e32bc26e8cb081231cfc3ec944d2c8a4d342f78231195e02442c992a507c6) (ReplayFast.packedGroup 6 0x17d410d403d802a068c00b85dd075600f40d941a3802e050c00683dc807b0034b7e8015247a4fdc00f973d03810036006801b86c20052006c00d037a06c400b85dd0bd200543f1825306ba0d7cd2e801b03461c74a61839f1d421e4c3ca8a99076e5e3401e92e51e22607c1fd94270ac5068e00a80170bba003493281b1003617a42e4990c8203416c83196e3205d006e00b85e9001a094cd2e801506be0d740de81b124ca17742fa98790036040410981fb101e1c74a6099a5073e3a84bd785c708e211fc1db81ab1ae23c440f5840f037a06ec0d8801524ca005c29c81a3217e3f8483a915522b6455c56b901f0431068e0de81bb002a499400b85f30bba17a42fa853904363fbc80f81a320a2401c7df905320ae08661df88891cb107ee00b8015001a17a40d892650bba07ecd2985c90b5d084e00d835d0fc6249c7ac873733625fdc07b8ad883f700340d883b7056e005c2f481bd0376005414185dd06a214e42e4990f22623fdc8bc907f21f225c416980db04860c14443409d8f523cf40fd92e4801b003400a80170bba0ebc1d5835d2cb602740d992470d81027600b8015001a17741d783ab03c6596c6de835d036e17a40b681b30b8e530c923809d08fe1e4c3ca8a9925ca4a244cb934724f2091c015400d802e050c2f981c1042a00341cf8213076d00362ee800c842b596c00a421386165a8c4bc420f87a6430a0e9c1d33372423a0e9c199034a3d8a0d3c7730ee210ac39b840680c31f8c6aa400d801a37ea01dd7af0229005601d8017002a01840f381a703a659ecd739a53073664342df829283a7617c98c8dfb01ea170c84599c1185e06a694a819d211d069e03081e7002a00ec00b9ae7302a09dc2c0858504a643ba08ac11513f9018613881a703c6077c00a8017041e069c10981af035a5a5401d83ad03c6077c00a8017042a06a40ed85c90b9e14742d6806106321c7c13b924503a5018600b853903f2018210ac2130076069c0f181df002a005cbd983190fc6193411682650539084e0d3969500760eb40f181df002a005c0d9820f803a0a720f5c30b05523c420b9c29b02e643120d9c00d02d9069e00b8143002e00ec00a92ef302a6bfc0e487e303d60cc419982a51c0504568db8f73034e40a2030d1391fc241d47ce904701ae02044b88887110a237443996df2e06439cb299108802b00ec00a80170bd2177408a880f003a01841d6839b073e050c3f1965f03d60d14199879504a227a409681c10c260c3cc86809b0132209c2e386f504320b9cb8b832680c3045400b85dd03d60ed43ca81b100c105660cc9014822b005c2ee85e90076050c3f182532cbe07ac3cb879502b20eb41d082b10b920454c864159802e050c0f587950f2e597c3f185dd0bd20ed40d881590b9205b201dc0170772079c0ef81e3007600740d9829c8403337c1118122836700ec1dc801d002a079c00b81138be617a40e6990b043501869dc882b23de171c3709120807700ec1dc81e7002e044c1d981b30faa001c030897b0ffe06b48e4854b324506ce1dc81e7002e044c0f181df053905b682f90a5033a458a089c3b9036a06c400b803b03ce003448740d382963962050c0a1225900ee00b83b903be044a00ac0170286034c00b801502da0c8c192803b03be0eb4960829b248a431201dc16d062a0c8c069803b0522005a0b0c04d03c6077c769878b084e1dca00ac0d30076005c0b08015009a154c2a4842903660c8c18a831f064a25a478482652b920ed40e4873b094e12bc1d0867b05660dfc38687c08367058400a8429002e01341dc822707661e2c147947e802b034c00b816d062a0c940d981e713aa679c00a86b10b9906ce0b6803b064a0c540b0964701a606cc0d79a350d62374a0d9c0d3039205b41d6831f0365074e2b687d504fa645c24341b3a36a172454681f922cd06a68268f9f034e454a0b6c01702c20ee411383b30ac2077c147859882c3034c13b801681a700ec00b85e90bba06c430980d302da591c2e3990c81a7005c2f4803b03620ed40b0839b13f26974387880f07720c9418a83230c2606f40dd967b01a605b49ca82e9046e1cdc17b416d807606ec00b81b107720c8c19281612cf617a41da839b062a05b41078b0e82c300ec0d883b9063e08541da40d38e2201342a6816d084a3b4c47f831680c3001c9c3403b802e01841918315063e0c940b080472dfa074c01d83ad03ce077c0db81b30f16034ccd8969502ea1c3c92399772582171cd6390c511fe09ca01dc06102c2011c1918017007617748a09185038900ee0308161062a005c01d880f0e1e0ba4a5b8143366264f439b88648077005c0308161076a0c7cb7e80470742080422580470ede080440a831f2dfa0c54388803b10ca1d940d4416180c20c9418a8323002e05840ef82e9028647d4107d9b1059d05d60fc810882c30af400b40618426005c1dc81e703be01840db81b3003a078c0ba4061802e084c0b08061002e0ee40f381e305aa171a050d1291fb6449443a909480c3005c1dc821303c6077c17480a100c205869c199308143671c70384fd205501861dc82132d2a005c6de82e9009607ac19888c303c6050c0ef81e7003a05d4903965326f21c3c16a874d05d6083c27e827d11fe40ac11c80170286642c29c84e102c2018413f82f117960ab405042f19846))))) (q (q (q (ReplayFast.packedGroup 6 0x3431a86370bf6160c3059a8d1d62000401a8e8d1dae390c0a88ef6822b1bbc36e82c100020f343198114835706accfb8eb0839700041e687990f4a1e7c319879104b23e1a0e4c6391de107160278e8501d239f20e1c9dd07a2273a0e0ce79047639ea0d9cea71cd63aea0c4c1892fc2090c74b4161a73e05820d5c045007e38820d4c0010832106c78241a7ad765b120d1c001079a59ca0d0c0070b21067e42387fc833b6c54a609b008327385c70c81951c290626bf08ebc82eb17ec0c24173890653042e641619d0e053472641598f321e44925413b9d6608ec74f41239b2e38ec731819d1c6100962fd85dd0049047607b847936690456772950117b1032e37286dd019503e637286dd01f21db2089c06900ce54ca084ce911c8e06540d08e7734a6384a080ce7b00aa000401a968510b622d4bc588b081ff03fc73f814b1c9903fe0a481551ca503e670f877081e748f40e040cb8aa2032a077c6e5256a0c7cb3a99a681db03e419340cb8c12421a064c34f069102a61a2964f046d02764f390a28133008400c801f04ea462a04bcc2f03520564814408d885a142a038c4790a11018e23c955080731dccabe87708037074c1e340178b8e20ba00ace371cfa0654733400d8036003401c8015075601c4b2d81da801b00e40f181e7002a0eac0b3800d002e018c0a187e302e665349dc833e80c700e40f38015002e023403140739ece06240154071807203cc00a800d002e0eac0f383af02861f8c129994d0f5214742908d7725ca61e40fb81cb01163cf201ec7c52baa1fb201cc071007201cc01e8039001a005404b801680e3005c00a800d007200f4038880f02d602642c086170b7e170c04e814304a60d74c409aff161e60541db89f934ba064c79e9899104a073a04ed72126e9026601c94ff002e0054006803d003a02641cd81430fc60714d7f82ab34be653204cc017002a003401c803d022a025e03883b7073e5bf49ba403d8036005c00a800d007201c401e8097013218940b5835d0e29026604b8047002e00e400a800d00e200f42c080990286094c56c81c535fe0edc06583a1015202742e68eed01de1d3400b800d002a00e4038803d012e011c04c8143038a6bfc2c08ad90196094c1db83a1015202742e68eed01de185c064835d2cb61f8c9cd85fb1e823cec3f88853219603b410740efaac60a2455140ed88320a0c38997f5034e1a0c3318029077a18ecc0f80ed155a2aac22e8041028e30247c040ed883223d4273409d84a61f8c0a195e90e3e27e404e813b150d02a600b8015001a00e4038809904a60edc1d08283007a16040a187e30c2e596c2fd914d1e7614e43f892672196092c2108309119a2344441891709ce115c9cd820f155a25c455540998072005c00a800d00e200f404b80470b0203ac56c4097802e00349ba407182d609740a187e304a607140e49aff01de49147769a5f0ad900f600b81430072025c0398097007a011c00a803902d6003400b96fd01d65c84045962d00e23c9408e946334ba3cf43f1902c812f00e400a8017011b0aac2e44071801a071201ec00d039100e600b800d00e200e4049803c80e302a4006801700e2023401ec1430fc6094cbc4803c80e30034977801680c75e242e44039802e003401c403db4ba0a8201cc253057a5e2409f400d802e094c00d80170bba00f400a800d007206c493297172f06018c00a80170bd21774006803924ca06c401e816b0b325c5cbc1842f0866153c2a383b7074264344128827055e171a031c3a9022900f600b80150bd217742f9803924ca06c40de800d007a018c1d083a900e21f8c407990d0fe2209441385c70132070c2ae81d10672025c1e4819e8133005c2f480150bba00e493281b1037a003401e806307420ea4038990d0b8e209c41287f100a20c443f18f2d101e69747788e2b03760a2c29c8a510f521e946bb8f3d25ca61ac04c80ed0592565cc0486b701fe11cc1079a4721e2088409b8411110a040442f8243215503fe3f88e2b2196453485883c505fa4fba076c0170bd2177400a803924ca06c4c8685c703760a2c29c981f0cae19940768473041e691c8788221026e10441df975081db005401c9265036206f479681bb002e17cc2ee85f50a72432c8a690b119be048c10090f1044217f410582310012416a038c01500c60ea400683a1002e17a42ee85f3007206c40de803d13f21c3c188835f00e2171ca0c88290f261e5452892e5034e109c21c9a2f080d01c607f8b0f00d213f43b9954101d9018e00b80150bd217740068039036206f401e9265022900f6d2e89f92f065ecc046981b00c60edc79e83a1101e085c41289f3241900e600b8253002a01c40b5803d001a005c2f985dd0bd217d408981cd075e0eac10a8175248e58ac01c82c3258101c600b8253042a044c00b85dd002a0eac1d781cd007a00342f985e90bea0d740ba92472c56058401cc1090072376c5eb8bd517c601c45e84161a58205843c98a5082eb00540898215075600f40068174822700f4054c215263100f60068017002a068c079973d003206ac01e85871da100f601e8015002e17740d183ab001a53d40d58167277202a41d78561022506ae00a8361001a00540d1973d002e0eac1d7802329ea06d40e685f3007a4ee438d878d0f2620bc2b49b01034e005c2f985dd0bd2) (q (ReplayFast.packedGroup 6 0x1e5436a40cb856a60d2030c64d00c1031e2f686548173065caa1407b82966c5a03bc5c11c39019623583c280bf24a49e1920280ab00d469f404f807e21a2023c157125d002e00586d2803303647ef400b8d9a1b2a000cf1f02021e643d2800100d2011c00c804b0016015430c9567367606c402794c12e7a3de2005c00100ca01a4080800b0b3201560009b550202044c026804b009218d478c8e612a4e2b04780404f801a000408086330c6a27bc4f589dd13c2013c3d7945b0f8e19f42b79612809f6d540808113009a0124319863513a627ac4ee89e10cfa3bea005c1010002044c026804b00921e643d2863500166cec02786171cba138a027c00100161e943cc9b3b00ca01a40808280801704040008113009a012c03486330c72182c306867b00aa358402f800b1e4e3ba4a83804f2cb9017e30681010002044c30580690cf601546b0804d00964e340054055b6aa0404089804d009218cc31a8ac515e22bf4c898efa802b4b0435b40019e46017c03b800100f60054a9681c2804b03f402a4015802a0672000c077075a01dc00a8101001a01ec01283a900be5ad49c6810100020f34319967f1dca2eb202ac4331275009603d805f02f611dc03b81ab271a00340008035004a0ea41918315296e4d4c05c895d028a057c02a91c301fd02e608080010c6a59fc5da8e470a563ad202fc101001a017c03dc07702021e643d386330c6a1adc03d83af296e0d1a03dc0770202211c75680152cca0404906407780f601dc08086350c661adc07c96ae80ef01dc03dc00d02021b9436e876d2d3101de08081a3086e54cc12a80150c6a18cc35b80cb2e1a54ea00ac0150c1a3c8a012c10102125a6200ac1d1004a005436e879100f620aa00ac19f004a1b743c8882b0c4e005403b80b9075206ecb2f40b98dba530408086e50c6603ba03bc62700ee06fc09e8f1a80ef1b743c8882b1bee07240e740158b7e170ca6081732ff65304c1a8101017601d403b9533038a069cb7e81a90bf6000401a86350c6e06240e78d611c7e00540c9803f01720cf475484e52382123c2038e831c7a065473640b9a98202e405d98350f321b943d386350c72031c06440ef8c6a1dc40c486b7022900960f3802480f70eac1d68188809f3a440d28e12804b0684027923d2cbe043c0278ffb02021b9436e80250ed65a647488ee9033239da012c10f009e3fec01280f502c618cc31c950702c2015437781a9020218d435b9683050607f40d940258c4e1bbc3d3838b02021b9431986dd0c6a1dc40c486b71dfa358415f80252cba2114773404f821e17ec0e59a250246069c0d481010c6618e40e7950701de248c21581ab03b60404491807b04be0cf402740ef8202017e37286dd07b5013e07a86330c72541c08086e50dba18d435b8ed30e9a03bc0d596fd326a115c02f804f1d0a037470c405f80be07040ee88a311f6139c09d405f800200d402f92eb122e139c74241cf8202000437286330dba18d43b886b72cba3c542958e448397043c0e583b72f661e9c31c87990c6a0c2c06441cb821e048c08086e50dba0f6c08086350c661adc3cc87a70dba18e4cc380c883930ea4b2f410f821e068677a8166821f043c0cfd65b2d5d062608086e50c661b7431a87710d6e35ca087c6270bf604043cc86e50c661b7431a8167021e694cd12877110821adc6b085e10311043e37787a7021e0ac479c410f88ae069c31381a90bf6040400083cd0dca18cc36e86350ee21adc6b08cdf2cfe072c0cf833d021e06840218aef1d263ae20d0c1010c6a18cc37286dd0ee21adc6b081c5000200d402f891709ce3c3a0cfc5fb0bc2178c0c4c5dd020218d431986b70c6e0614206965d1df62e2a0b3c6270bae1732080c10102b300344e541018312067c0ac816902ce04043cc87910ab20eca0b3c189033e03ec0b384331da1059e0c48167033e03ec5329390833f05640c487990f22067c0d08abd0ff906860ac819f0f321b943d386dd0f221ff43b8907d2695067e0c483af034104063cc8791033e04043fe419f833e10dc78f8007031205a46be419fad9e0622080c3ab031103fe23b819f01fe040473c419f833e09341208eaa833f3b6411f8eb883130d848ea8f1f033e1e643c883610ffa097c42392c903121b740ac800d00020f3437686350c6e54b40e49641090e49741329a8d03564ad4bd981da839307243c881890dba20ac2e741c9833e1e643c883610ffa056421b92c90b1a25a2005c001079a18cc31a8ee50015070e16280010c663ba47938e13052e3a9a0d0c00d0ff260846b08efd00020f343198ee5175504560e48114833f57cc0c4927502b1062678f8159000e1e643c8818902ca596c0e9819e800f160c003419f8b2210dc3fe41898f321e441b08189033e4d220c4c3610f321e443fe815906c210dc0f581a1031200041e686ed0dba694c24381c3003a00041e686ed0dba694cd5141c3a592056400680010c6616340e189688313056437286330dba18d43b88d570312001c52b418982b20d8437286dd0ee264fc0e281eb0312073a0f5c6e50c661b7431a952d04b61dc46ab41a1801a0d840ac81a10c6a18dc0e98007351a06ac0edc0011d223c3c7538e471cee3b6c12290db2de5074e0ac81d18c163c8a0d0c36102b210dc37286dd0ee206240e28fed03420d84c9f8159039f) (ReplayFast.packedGroup 6 0x5e62f88b34823b1c3c407839f334a0c7cbfa8a73023a1b0204ccb2702f2064400e8b27156e0dd4c8583f10af2026489782fb05b22c6204cc5790e9a17ec6788e2d2542467c0e984cd01310646394801d16420bec0c841d1b2162e320c8c6ff003a2adc1ba8b7d176a10fc266819125c105e600e85fb073e05e455b94c306ea642c923878d269a1adc2c781d11776074c5c68b7d176a2eb428d829483a715e48d841d19b56146466f8b8b16f62eccbbb8baa82f32c9c0c281791695067631686871d9105e61d1939d135e25440ec89210f8a17ec7ad87b30a323a54d6e933902f20934ac98530830b00745a34175874607640b1c5710c822154495966f0c0617fc44d837c82a3052cb7582d711aa21fc45790bb1d3905163e691110a36495a09fc145169104f62c0858512d1044e3d796148213182c00540b1862a661c11a9040815b1cec25e40998d022de2042c085001616342c585830c16205caaf9349027a490c788838f0162071c0b78099015a2c9446d8b9e81631f5c23389e90f2a4d2a056d243071e0214005858b0b1a4d2478882f9102e160c09e836117b6182c2b785fb0132173422b8c0b1196214459389e90166071c0b78733015a1bec0c980b108422cf496b85191f9e22940a782f2815b2e6446d8b1e813340e41d040858016185c2c5858d12d202b43ba4073874667b43bf88d68017002c04285bf015d002ed3b800d010a170c2df8073001604fc04c801d022605440848b6b0ad62d82084c1010e1e475c32089b3331a2c9ccec8109330d05465a89a8b169d02660898b6f01322f0c09f87b317022e443e4942b0ae62ec49b98a3f0f7e0f341f78a83177102663dd8098822713d499d400b80e6003404285c30b7e048c089813f020214640a88b69169a2dac5b187b30ae6277c005837122ed05465a2813f02021c94beb413f8bba04fa091c00d169501ce04285c302460cbc38793cb07364abc1c183b724160cdc0f4807307c21bcc19183250f263f8c1e58ed30ed5048e00680850b86044c0918b6f16d615ac5b085e104a64f1c5b14123887a094c036810125260cbc1cd94e3076e0ed49fa816f04ba0c9c07e81230c4d04e637e870b163d048e2f085a101f2124a089c01d01090426283850515b102663eb938f13ee2ec201dc03b012d021600980850c1a557a042c0130c1a021404c800d173a28345e09789278e2e3a07fd91d12e50266009809909ea1414283860d01fd041e5c68b6b05962df207fcad92e3e089cc8d813912d1026604280990b7a02be0068b3c81330264bc485cc8133021400985fb013216f4275818517322e0c5cf8b7516e5026604c817502c6201c009860d0b9a2834ad28101134626844cd8963123a25448e380af1716042466f87b70a2e15ccc2d98251e2e09340838984815f0404261872533fa235c3b0867905f240e40578b63171a2d4419d83a3024502be1dc835112a24eac188835f1c7260945be409982ea004c30681630bf62834ad289a3134223844b1891d12a227c45b789f517222efc07f8bc30ae66094347868d30b6433c0a88e8925d50216006859b002618342618085178a1734275850109f613fc0ce8b7f177a10fc94b89390c8224444b189b3093261f41f18bc11da225ec4018b8f0cf20fbc5db83b90d320be45d786f90ebd021600680130c1a044c22b84790bf643548d78fb702ae037c05781d72d161c2444f95a52492266c05592fb010a1682000c00101310476000811c82e300040b841cf80020b420e5c0011ae10486000812083930004c6b41c5800261aa0e1c001053d07060009b3483670004d8641ab800247ea0d4c00125a5069e0009598834b0004bee41a380025c1a0d0c0012df1067e00082e283330004ac74167800255a208cc00102310586000959e8227166c2e6401382ce003400985bd1679004e0cc800d02ce05840098bc516ba044c3138bc517821f1428c81a52f8a2cc41d195370345044e28c88210c4e044c5c7419d8e661c9459897c51779044e5ae87cd0bc22dfca9b83a317462cc2009c161001a059c00986270a321edc0ce945f033e5f142ee811302021784a9b8b7c833b17745af8bc30a321edc5c887c90ae6067c2f08b81252e28fc32083ef134a2ee4d8794688027058400681670c4e004c12b85dd0a321edc0ce8b5917161f342f08b7b252e54dc32083a3134a2cb4d87934906162c7a0cec6fb2c424b1c2f08b7080272d7c0ce8bbf0e222a6cbe296291762377c5998bb90e0209a4397880b0bc2004c5c0419d8df617840ce4161801a189c0d08bc50bc217740b041a597822f145de987d135a4af494b81a38bc22dfa0d0c00d0a32068c0d08b4a833f067c8ee85dd0201067e5df85e10df658640cf41a3906a059c00687b70fae0cbc94d924306c2232c1c788030ffe0ee44f487bd133e301c4af881b13364beca51816f25e61bacd968b388343517c5a3419f96fa517c5c0419d9cd22e020ccc5e30c4d04fe09f988083271c941034189877e0fd20bdc98b145105ce21d8ac3098e2404104849c82c71bec3838b6882c32e3cd458b7e828b2a1458a4073ac1201ca09dc7c7027504f62fd832a82771c8cc6a412397125574594411588023f62089cb5b07462cba087cff930c5042666f8b69177a38045c541018f8a6b5a07fcbc3178a2e447008b6e81f31c943988b7a81df))) (q (ReplayFast.packedGroup 6 0x3f6c01190b3041241bc0a5810b009e22cc048404f841241bc0a580d7009e44b420c841f224a44bca8b848f28621534899404f809e44942399130809f05440fe40239fb601447c5800308ae011410d823900f201d4024815501725a2c2e2848f099244b40cd871114e64a34892841d083644d4897811b2265000e022821b00ea01f4024805500a23f6c03580030a16128c8994003a16603640aa816f047201e403a807d225a019c01180b50006007c247951b10e22174018812b206d008e8598f8b0de2013a001d0b3017602d401184050a72000c04ad06f0abe44ca001c0d902aa042cb438003110a56741a6911b056e437a035c0551fb60144022821b047201d403e80491d9e0824837814b021601ac7c580b500460254896932b01c6101429c8135110a5d9410540e3a25a4cac10d820920de052c7ed848f2a2d02568769551094a0702035c21b041241bc0a580750092011411c807d005e035c035912d0a16123cb9d9729224a21c40a881fd10b901ae06b802f04360824837814b008a08e404a80678832082a02ac045043608e403c80492e421a4c7c5912d005e038c02a90b3041241bc020814b02163a74443888511ba5d9442f8359224a107c3f29917225d015602280490d2644b4b908f8b047244cc0df906f01ee5d52022c07d22520154112909500ce42cc10d820920de042c035888510e601147c5913100923b3c53680011fb65c048964045844a4254017821b2252019c859820920de042c03588850296015403a807d0092011407180d70a163f6c2559132808b011411c807500fa012402d885f226a10542088413225e449489698f70d5a144a035c2091d3a41ba033c2252252011410d823902aa01ac7c59389005e037c033912d0826470a033c07d00ce01d403c8239043644a402a8225212a01ac7c5938904623f6c02497a1226508c606f802f02aa012411d912d0a1608c4247975b226908ee209804e84630114024850b0a26123c926951b10e221744e88411225e645c892420d914e41ba035d1310462089403a806700fa0124767800100d644b402c85fd041908c602a80490b8d08961189129044a087c8594225a0de0124112821b20de052c11c96e713d908c6104822d84360d44cad90b280ab015489842258a7214ec106ca57225d01568948045043608e402a8f8b005e0834859820920de052c112912d01c6104c42f821f110a42540858e9c844b086c10690b3041241bc0a580551f1600bc8948473224a087c84a810b044a035c1108fda844b104402282390092217c4429559026a44bc29c8a56843f06c4899420d80aa3e2c01784572252011410d823900f2055406f821f225a11cc89284110b8a42540949037041a378a10fd129008a104c2e29589212a21b410f9729035f06bc7ed421f835e331202ac4572252011410d823908f211fc8969125083200d411690b302aa039c10f8055109a437c2478cc5115e096c12796a3220a19641648224845b44a410d820920de052c111805504424caa111ccc5044306dc899421fa2520efc01a8419008a086c11c807900ea01f40aa80e711da213446988af31a244d4815910503de01542478cc52d460b2410f4055808a106401a8239109a23dc03c807d00925cccc1380553559087e11c821e80c7012428a96590e76018a10dc35d222d086684a81af837a44ca0a8c07900fa03ec8159105041241bc10c810b212a06bc7ed815122450866104906f029608e4b738132842f295c2a58598842b001c22d4213800e1662104c1b52265081e21a902a809301248984201849a016a024c049042644ba0cad06f04020ee2024c19520de01242b7820700150656098820922620654896860d0c2e604c0054195842a06541049131333a002a0eac5a503a906560ca912f042b44c4109c60b2265065681b82092166039c26191310bf615bc20f8627032a42540de800b1fb601348948cc50b7106562b7903701ce5d740ca889d25ee21b429c853b349244a4107d6d928623f6c995848f2a35082eb9d9124841344c4103c60f2265080619e81b9224644147ed82ed05ae2c9a0fec41d226903de20f8413083244bc894912509661534a1840639d9e03dc23a81c080035ab4d80957300c61c4c000418f8e7a3f8c0c7877083f7141cb3641a38e22111439d93790346072cb284013802618a2027c081007e037c017804f25d507e6169801883ef17244f9413f83f204fa0f5c58307e107a60058622839f128caba4171839e05c406541dd94461ef4329855b24ee63120edc39b32ed07667778e7483af0364073849c8367003405340378a3200da08ec737073e491c08e41918e1e203ca1488c70b8668a43df81b315ed05e67f189690ee1029ea71839b237601b49e5816f105a2c9c2df8733014e2e1c2218b94814f0e6c1c1806d23762c9c399882d0b7e098ca71816f137e2cdc316870315be2cf204cc3750322029c04c85e7172d026605387470322586c5d9817901326c6c5d040a78322029c55b8b78814f557c0c8961b176600745da81d7172e2e2405385e31741075e2478bb307e22e24d188ba1099a15d450a919f175260442844191ac362d140c881d3a99a1d1459c419183a652cc59382fb0fba061400e87630321074e00e8b472c362d14b0d801d0d022c541cf94c3248e1e3435b990b07e2074c0c8da992419) (q (ReplayFast.packedGroup 6 0x5b92001c0231fb608640118fdb008e44b400490b3008a3e2c06f800f2492000c897803f20de0524024810b032e28ac22b8693225221ecaac4047808a003c9248003225e00fc83780231fb600248598049008e425414681e50a7214ec89996d922510116001912f001242cc022912d0bfa012a022c023008a3f6a025c0490066008c7ed9721000644bc00490b3007e41bc0248047212a07940284047804606ba007c881001242cc01f906f00463f6c0078218800753fc0118fdb001244cc0de90e3001242cc0118fdb000644b489981bd212a039c01f820c80070024859803f20de008c7ed80030e2a05940b59037222e040cb608887110221fc46e8879113a5b7c4e3854321be446ccbc8f8a808b022cb569130807f008c7ed81bf2265008e0048023076d00be2d290fe804700fc29c80092166008c84a802f2c8e40dc00680d9008a4dec8374045828600fe0068023212a00240ca8023212a00bc898800d009244cc2d4803f008a3e2c2c7974d246e1aea022d3152a8500fe0119095226216a4098802f017a000c024848f0bf20dd415c8cc5225a4ab421980a4805f00bc29c8023212a44cc0dd906f001242cc00680d9244900be0119095001242cc8988045225a5ebc7c58081225e055c00680c30046425400490b32262011489697af1f1602040179133224606ec83785a9225e055c006803f0006012424785f929662c9c1ba82d72f86441489482370a7607b49568b89026e49941f68881206e040c4244045801242cc897800d01b201242fe841f008e00ce29c80588047008c0b780bd001203ca011d037001242cc0a7816f21c622a400490b3206e05bc87180d921fe008c39a848f206e0024859816f21c600cc8378105010e02f4765889d113e222c924817d02fe166c28c81c7008a331489696f53492018c9c98f8b127228aca1095de808b01242af85f928620dd415c9a48806700248598033113a21fc0074033a06e0024859816f21c6036487f4023801242cc6e188711106008c007906e804748f400490b31b8621b444e816f01b240dc87190fe801f0524a8f4009a26606dc7ed91230012441417682d7001a2c9a004c0230012012c89740098046003c0048539041241bc89981b1212a042c0db814d0a7644a411a81330816221443980448047003c1648009041241bc89981b1212a042c0db8fdb004644bc0a6853b2252109c896932b2e9d008e89981b7001e52cc0048539036242547ed8087041241bc0858049086610a4896912921725c042fc886f0b362234006817e801f44cc0db8fdb03624254001800f225e00cc11b8657009610cc21784290045012e00485390092116a019c00f225e002429c820920de44cc0d89095021606dc7ed8041009200a40f681f521be00cc1199a8d2252116c0438433085e44b48929701077e4f7a011d129225a44941df83f2801f44cc0d89095041241bc085814d058e002429c820920de14ec894800f226a053489981b1212a042c0db8fdb0006012443980450046109c896932b2dc6437c0fa804a8047042c011804b9d4604cc440888d0bf2166c0068a24808b3f6c24784a32a364cac8964023805208cc204400f88560a9c334826c8013000c89981b1212a0824837810b001244bc36c888510e606dc7ed800f225a5c04894804d2656448c0439703220a3cdc16480230f1610ac1fd9135134e5b8c86f4023a26606c484a820920de042c004912f0db2003c89681b71fb6221443997012252083cb4a9a48801f44cc89181b71fb60114007804b0045003e00780030f15003e022820920de44cc0d890950216002489786d9110a23e40db8fdb010e01040018049081e10d42168427224a44a401a83bf11de0624007848f0cae19640f692ff0bf2166c0069b32808b08248379133036242540858009225e1b6444288f910e606dc7ed80870082000c02485f3008a01a42078435085a109c8929129006a0efc0c4800f0cae19640f6823714a20b2479e8dbf04f63e2c48680712261011689985e901f6082483781b1212a042c004912f029a448c0db8fdb0006077c3c591e3220a0bb416b8a1b138605dc45c4009a26606c489181b71fb6000c024856f02d2013c00484c301f601fc8f1910505da0b5c50e8a190bd217cc50d8933142d002689981b1036e013c0018009009a1e2a004d133036e44b4995820920de06c484a810b1fb6012476791290142088c20980450012221481b8e9d0fe6445a027c433085e10a4050404590e623e4b94970111de3e2c89680632249008e88282ed05ae2862001c003212a087c1164003800642cc104906f0216013c899820920de086c0a58539026a221c45a804506a208e403c807500fa06dc2a68fdb2246008c9d1825b2056437c88282d723b5013e00190b3041241bc085807900ea086c1a8823900fa013c01191132745014689884792259013e00190b3041241bc0858049043608e403e95670fca008eb96906e8007008c001804f08f244c2027c045009e44b402485fd226644bc2a68a56809f013c7ed804500920164006853901b24bdc04a404f843607340118003008a0d4403a8ecf2dfa1c7c028804f2d4612d409083ba80a311c4898404f81a2011410d835100fa3b3c0b381990e86194420540238006115c0b7821b1f16008c85986f102aa3a3a011c2211f16000c022821b0472) (ReplayFast.packedGroup 6 0x3e2c1801300b2003c2c0858500ce186430585bf101e62040a19375346a0edc0499a5d13f2209404880bc801f2d242c180450f6e00ac0098059008603e40079941164e15bc3e2807f0bba079cc40814335fe05bc4fc806106a200f43f683a3131a38a45a9407f802601ce2e881e73102050c7769aff030e100408a80f28087004caec8b4a80472f145c08b9f253e266c0f39afb3101003e01580132bb20164011800f16be2efc5c08b6f164a2f141c98d792bd22e7c21f80c502de079cc40400f9692160c2c085850026019c593802b001e2d644028b1e801f160c00980590046010c2c0858500ce2c9c6bc813f0406257c0078b4c80cf02048df83432b2e152420087950f4609ec05e404396322d3c4028038804700ac00995d900b204e4021941d1346258c0338b7b17022c645a78725100a008a033d41d1346258c0158139002657640398bbf164a618c46f806680e710eca0e899b238e268c4b1802b0272004c2c19b4319be2d6cc31807300cf19e4aae8b26808700ac2c180132bb201645de8bc116ba2f14591804316fd01662ec84508087033459388df074603fa01cc0cd164d00ae009889900562c9c2c2858100ce004c39b9a292bb6018c05281fb005a00e45b78b4d162e20145b640398b0a1604033801330961cdc03181fb014a00b43b9867900562c9caed8b49008600e4d748b5680876ba45ec403987263b7c4028bb080571614009802b014a02c2015c7370d4608aca4240138b0a16042c1801300ce00ac39e8043014a00e2021c73d04520d7482083b90c3a1dc2015c0130b0a1604033802b016a187418880a4805700ac00985850b02019c113402b808600ac1d598808087004c2c2858100ce0ecc1db8261020900ae0f380130b0a160403383b900566974bdd89f9002616042c1970d0022101c0f8402b80fe1ecc00985850b02019caed856f00861744af4851d0cf200ac042870d00221ab40828131014a04ac59387a10e4216ec0b783b7071e0ee41a887e31dda050c1f1840700520324194809b16be2ee402c8b6f170209a4317870711c5026e3e287ef1326263499391e535ea0ddc63c4085802600ac28e95e90ba2010c2c2858100ce160cb3e970d00ea096c04286170c320b7c3d085bb2a9665a4cae40858a3a57a42e880430b0a160403381830b66552c37086f30f420b0430e83a115b500ae28e85d1008616142c080670b06674c2df8a9532625064cd297e50b661e343ca967d2b96101c379809b04aa15b40ff8117005501fe2c180448027004c2c18b4680272d140098b4280b36c6c5e240138f8e1c8c34087b30ade1fa44c993270cba087409d83e303e1003eaf48b52800f25b446583610fae0cbc94d8815000e003c00983b904a2050440197952f4a02843b48a23046a3f9a009c0fb02b6081c4e684330c3a0852007c00711960d8494d91bb07665e94128813c800f004c0f1896d0026001c0d692f8800f4a6c465836112da0164009815b32760ecc007807d04aa273400381e70b21003e4b6801302b6232c1b087d7065e1a5497983350dd608dc085800f139901664b68013065e06b49798387075a0b7a009c96d11960d8400e929b076a0ee4b2982510296004c4e693430f7a0164b8f83251572019c03f9245085e18fc11b8021066a06340dc80b3037617240568ff523665b6c7d98d3c80b3004c1b089cd12da232c1dc82512536594c00e805900fe03d404e8085001a2d2204ed23d0c4a06ec88090e1057501661b083b50026273400388cb077209444b6801d253648dc19392f903762a3484f40138296232c1b083b904a20ed44b6832f102a004c003843702c20464040849700b21a6411b80290a4d01661b083b50772052c009800d119609443fa80c30cf20be41c7801d158e2d245a581931689004e1b083b911964a6c0a580c313d225b491e82510fae007419788152f2a004c511899f00b210c419392f905ce08bc08b9783023602744f98485326e0a6204ec18d0b9101661b088cb0772052c061929b13d225b491e9653003a1f9406a80f500b2004c135836b029a173c2e484570b36054404e875126323abc0c0888f112219844358359015609147bf4151a6322cfa0a6c9f322022cfa02cc01304a606340fb805881870c94061414b8fae0cbcd39414182be038a09ec9cd06c210cc03583b48047008c59341378e666ae2023c159008d010e0ac804280470564011403f82b200fa099c15903d1004e0ac8012819b0564066413182b2063a042c159010904ae0ac817880170564005402582b20092090c159127d046e0ac84ba8217056411e410982b21e2a082c15903c1031e0ac80c681ef056456c401182b20042079c159150d038e0ac895c81a3056455e40c382b2493205ec159035502ee0ac92408173056476040b582b21dd2052c1591fc502860ac8fa4812b05647c4409182b23cf2040c159062501fe0ac8f0a80d70564784406982b225aa033c15912d100ae0ac802a80c7056403f403b807616ba02ac2e10bfd014639c987c809f1c1cd0a95a4809b1c9ccff404bb5ba14da024c5d50b6e16d4374879b2b99011e3078108808b00345a34043827a16142c08775337a185c985403f8faa0844a00938f0b1223fa011c7e3263a08d48df87432b7a09ec20082ef22160504a69401f80864fe2007d2450ce10026b568001003e)))) (q (q (ReplayFast.packedGroup 6 0x42fc04583b50376426c8a981bf1fc202440a7923d208d024652e802b85ae01aa00cc087217e44e40aa88a9003207e424a82d72236456c015910880e744e4122807321cd023e06c81bf1fc1022e91e81bb012d022692385ce80cf106c211841500ce45548b4915722ce11cc4a484a3039e2254c258508810b53ac141808b01d63bac05b82a3056a439c0d096a30a1a0b2418682e522d2177c47e910922aa455c0f793a52a925632040ceeb01ce039406c915b22363f84b9096fd0e3e11b415181a1033e5a8a039d1391dd608fc124824d2212446c8b4954f038501ae19e910880cf105420d915707824552026c04d0c3a05a4109404d8866187422d404984ba10b407e8284807b0944035402b84a2038a011c13711ce65fa002c08116720014015803d009201343a686fd08ae01cc5e18b9f0f5e4f145c8802300cd01ce0248b39000a00ac01e804d224e2cf2026c727178a2f04d308b9c809300145a48b39009a395c0268807000a1d3401e8b3908761c9c04086fd08ae041ca0e89070092019c4d18bad0cf2238448889632f3611943b083cd079e0384125800f00e62c8446f80a3050e2c9cc478bb50d2257844b083e3093501ce2e8855b02860a6a026c0050e9a020422b804d00cf1424d61404d8dfa2ce4393874d005600f4040941d1346258c3b089a112a2012417c864f1786079c0398b913322609201ec02b000a2ce4040803d178a201c21d87270dfa5074483804913462ec433c88e112c61ef4bcd84650ec20f342ad8b25050e623c6218bb8807b001459c808100ce01340428b9d127210ec3938911093a258c28c9ae10efe00f2026c06710121f9459c843b0e4e020437e9127120e0124a0e8b950cf2268c47089632f3611943b083cd009a0a1cc478c43172d019e03380051672020437e874d011250749d589a3167601fc2f4843b11c2119404f979b079a115c28485cf1f65022603380051672020422b874d27562e3c2f4807f0a12173c8d0407f8bd2079c007813280cf001459c8081136226b44d988e1264e4af49848855283a021403385e90a3a1f5440986fd1cea5e6c5d783cd00fe58340ee83e30cf21a644b78bb680ff15bc2c199cb00fd021694b8b9c80cf26cc42a89ad261226c44b18911000a2ce421d872701021bf422b874d0eb6507433c8b8f276669fc24c8bb700fe0f8c3e980670bae19d411980ba8057001401584570b9e011caaf40498dfa043ca0e402b8102115c3a6808f005600140248bc10fa22ce404081eb0e4e1bf422b874d2346687c0979923079a63f4bcd87bd12121fec4be9604809300ac59c872701021bf422b8085283a1edc4d188e112c62b0c3ad83cd0cf202240248b9b278a0742024c74d234601249879a1f07e204a4c91408983d6200cb2d9922809b2e6c5ca90b7163500ae59c80810dfa115c3a687e500560134284920d35ba2bec16c919b172e512c2c7404d9672001401586fd2abe176c1f891ab0ae62e3c7348b828057020422b874d011e001404085d500560cec987944d07e264945c4402ba61e2e3c1f89924800b0264002801d102e2ce439380810dfa02445e1809300fe02745d69a0f00560f4448088e1121205cc8e3894712fa022497899cb242e01342bd81f8813b205c03f80cf171a10ec393845715ce117c2e38947357a672a049d7910b7e2e6c923929703b22eb2048c0051672020422b874d01260244033c067008e4692048cae7105e66943708091002e4c2c0534093902e2ce421d8727010201fc049845f128e6b742ff4093902e01fc59c98f313822ec2047c5092345001600287bf16720154c308b40800b015400e808108ae1d340498509011e00140a940938102024c41380470e9a115c8d2917f2d2e002a047c817011e01fa04dd55d1685024e00e8b3901020e6c1cf9419008a024659a843b0dfa0244133986117b102464068727033a2d02042c4570e9a142404091a280cf14248bf80668103131c59c407f97d62e92038c171095201c2037c733164d01b60608b2680cf186c0054055803a011200bc017015e01b400e8725001a020403f40518a321c943e29add1d2a0144b1f80552a1209340aa868d09be27644ed91c2802f0034036801d002e115c4df920d00ce2cf4036839b25821e549fa8b270e661eb400e920d00de0612040c253020101fe036866d135a4af4c8194e280df14643e2963f0af26b84a2180551232262cd5089c91451019e66f8b9913ca278c3e2857935c21ecc28c820480af003c0f3800a802f094c1cd91e90dc606cc00b404b8fca6a0a01bc7b10f8a146401b9411288605ec02a4043b64e115c021839f001a66ac5f5801d008a2ce416c8b3c8087048c0219b270e4a007402b920d00ce17b40068101240626c44d789b3253a254442a804b06a22b745cd81631719012ed93801d073e015c40781a7001a012c59385ed241a4a6c38e806f068a087403f8df90c0607341d882f9063208dc3f0926d0e82098c0e2920505b501fe01480211e061e34a61406f873e06d41da4067b64e015c1cf929b003a203c0d38831001a48342c78b270202012c901917513660e8c5a9816316a1012e025920c80af00742f998852985010e0068b36807b1bf48b79307059a1912015c80900ad004e39b850500dd003e12985810b0a160c009806700b2003c2ee81e702864dd431280f113a9) (q (ReplayFast.packedGroup 6 0x2d0c5a296e9237e010c5938b13162a0e8c05f82dc803f2ce40008b490b82076c0108b4b368626c44b18b4530ca4f2c5a0400780024fb45a44001967200940008b3b005657a459f80211696001c022801f3685001eaf480068057000459d8025005600a4022402b966e00845a58e57167100a612b8006800300845a58b3900522cfc00093aa80532ce401280211696095c0229b430ae626bc013c5eb00a666145a1402580422d2c5a28b39000a2cdc01295e916ea2cea012cb45000a2cdc2248b39167e009471992e71675009659c8b4500422d2c0028b370df6205c59a8025027e009c59399f9168669ec99140278df600845a59a7b026d00960108b4b0df61cc4bbf8203008a2c9c0128b43019a5e4c59d8767168100960108b4b0df61cc43e589348043074c0109a77167d0086b0d8b4532162cec266991106ea2cf45a185710719001e00e961b1696001c0018b38800f2cfc5a48007166e013c1e683d1267e2d02003cb4b16921edc388800726ba2d0c99189ad2612516ca498b41007e2c52000c9ad261251dc1c7801f0002011200fc9ad2612569436387b7135e25444d889110bf61cc44e289c90f8a5144335933915ba2a440eb84c9023d006e0368b4280072d243db80030f062d0c00d85890b0e4b8c96d8df5166e1c245a281111629006e2f992a88007094c59a83a3164e677c0014019968a04745a28279008a1d040c89add167e203c276848f138a27240d1951d00ee2d04c008b3d006e17dc091401581362c9a005c02d0132010c5a24003803a0e8400140098002001c004800b106a1584084400b800e4d22004c00700fa01d403c86b5012a1dcc026934880030d841d980010769001e1b08001076a001c18f801d07410006006800901320eb400c837500020ebc09f955f29660c640da92348013003400d83ad00020ebc4558df9068a007c00a9247003a20ac9dc92c12992002c94480cb13d237fc1648c3b00122eec87e8ffd1bc23ee200fd609237602a200ac01b115604241d7834503ce2cfc1d68001039a007c09f831f1696350c01082370fc20d243d48015168e1f140128b3b07f63c342b68eed0ade10bc0db81b10b92181c8c48ff7214a21d48ca4025839a292c2ba94668043350c1a28df9005200846e8823303ea01845a38b3b0aea54248ef8b40803f0eb4000830b027d006e00681ad036a0eb4000801b214e45ec1b68b3480370eb40d691d880334adc0d894dc802b03bc3ca879d01a21ff2005c3ad29864b040764009a48e0052001c13f0006000401a90be8003000c775801b1fc2037406b80db22b63e7488d80010c2a458c0b8876500e10006001801b1fc203748ad80d5000200248b1861b0049000e0159139001600048af8571004e459c9cc801f1fc2006483a8009208e040c1d7800303621b6484d9153110a021c169992c8057002400099190016457c2b8802722b6107c00c9075208e040c018835100e6034a013c00b0bf6130c000915f0012411cc8c852b22c611cc0448fdc803f459c0058001003e03c425585fb000200248b1991908e6023200fc1b72731002e0058027005600048af801920ea0024823810322c615fc00f9adc805700048af801920ea00248238103028e017420f842322b645a401d8121227204d444388dd0afa0d5a013c00122be0024823801920ea040c09380090016411c00c887720e9002e000915f003241d429d91570a720024c8c857300160124664400ba2ce011c8b14001803241d40049047028e00042fd800b217e00ac0ea8001001600242d7801f808e459a005c01f0003000400c90750012411c0138429086e455cb60916922b6006483a8009208e051c018888510fe22748b3800b00b60804125913922360ebc85f800d21fd002e07380dd001642fa013c00122b6006483a8009208e040c0a3802702d2116c2cc85390fca04d4443888511ba00bc89c807b221200f4001824906b500be00c90750012411c0a38031008201a43fc800322d203a421088be804f0034000915b217e039c0174001a2c610cc0138001217e05a407d821700c50006013909b0866000400c9075006a229a000d09b0012411c775800102d9009e00680270a720024823801916ee41d2013c58f004e1eec4ff93b9246e3262017c01920ea00240179046804f459cba69162803706dc8b3400b836e3f82004d695003241d485f800b024a426c00485fb00565b82004c1252136002ca7f915f22ce42fc00c90751dd6458c59f939900123e7400d85390a76455c2518427080a009c096401b9d4a22049248149010628aca9e84570b39002eb3d94ff1dd6426c00d91630016002485f91630016006483a915f22b64e6401981e48057039c015915a809350c490991c92a8a19bc5aa403581be02047ce402b81ca037c06c802b22363e747f084eb010900ae77580e501be036488d8f9d1fc25c84b51846d08f6067a000c00125650096c8c8065085a11cc57a850b2e76130200fc61922c500668b381b5217e022c04780910bf600648af939922c6019c1da81bb2136454c0df815d02ae3f8404381f922360124050915522d200d40158f3710e2007c0354019837e06ec84d90bf01163f84043809322ae53fc823814f0032454c0fc911b004a456c24a88a88033024c8ab81bb21363f840af808b0032454a049c15f012217ec0a18f648123) (ReplayFast.packedGroup 5 0x2cfc0028b4900062d1437e8001167a10f40108b4b0e4a202400e99a52832011458a8b4104ce291c0ce8b3b09861764007861e800b000c5a280211696000402f8b3c80073c8439d8003000e2d2400284ed088a64140e5800a800b001c5a480050f7e64c2002c001167a2cdc0028b3f00422d2c0038b490006284c0108b4b00122c9c1d192931669002638981a504de249c1869311034212c4257972125124262003c0211696000459e80030e26001c59b892927864c8c3368b430e662c9c0d2826f124e0c3498881a1096212bcb90909932124a22003c001167a00845a580030e7611140d48167166a2c9c39983a310310016cf7800380022cf40108b4b000600145a48009008a69bcda78b3b00de00845a5932324322d0a002c0211696000c9918b43162a1cec3a6870f1422006402281c934de1ccc59399c7062a1a5cae58ee2800726b495e8001167a000c8eb8b368007068cc8240018022001c59f8003000a1ebc0108b4b0f8a000424789c51392004c59d8575288e17fc301801f264619b436181130e6619e400a401f8f5e26bc4d68951261251ec5144013800247ac2f28011168a113c0c588bb0fc63bb40a183fd07ee03dc7814011800600143d7802116961f144c34007800e000400180050f5e00845a589c5139216f459b941d13462684993895100222d145448b3b00b22d0cda3989f06764f042be84db137500460018005000216f459b941d1346254c0098b3b00b200445a18dbb1681004e2de8b370002000c00285731c0250cc33c96f71681001e00085d300061f9422791ed000e2d1439d84f50c3e1894d9e81690b29001e00091ed167600140108a89169500160108b4b00061f140008b49000a4d04d2b85bf0ba61e4c59d99310ae62d14d159419166e56e45a04005800600142e08b37167e00040038403168656dc5a087bf0a3a204c72f8eed07fa031a003cb3f0006000459d85ed009500160008003167e47b459d85750fca4c5a001c0450012011400e8b45169200040108b4b1512000c59d400180022d2402a8007166e2ce40108b4b000a270459f400580022d240038b37000a2d1438785bf32621e343d687bf1682007c229807f07a21c0c316802116961f140028b45167210ec39888091676145c2b997771686004c202977b0cf24ba44a68955238e24548748863124268f4c74836f021a07cc196853310fa2aea00fc007166e00045a485bf000a2d1438785d732b1001e0008b49000e68b459f400780022d2402a800116922ce40038b3b003e2cd40108b4b0aea6d0c4d789510bd626c494e87c50bf627144e48add0a2e48cc9078053004e093448583e307ca))) (q (q (ReplayFast.packedGroup 3 0x1724b1f8054801300241298b34801300845a58001167a02e459383550045001600180050006000459e80211696002459b85c32c422d22004c003001601140008b3d00422d2c00e8b490012017c5a2400b80022cf40108b4b369e2d242e18b37087a475c3d98573126e0c6c2f594f131d100260008b3d00422d2cda79623008a1ed450f8b40800b015c59d40038002001459a8003002e2d22003c001002d001600180051691000e0018b450f6e000459e80211696588c4c38b3b0f9617cc2288b42800b00140018b4500422d2c0008b3d003a0114c3e89af0f8a17ec28c98c900a1001659f8005166e13ac2f099c4800b) (ReplayFast.packedGroup 2 0xc0028009166a005c2e4400980162cdc22280211696000459e8005167e002459d851b0f9a510c4a085710bfe130c00783e3154a05d4593400f8ae21f349198145124a1b3cd0d400b80022cf40108b4b00122cec21e97fd0e661cac00d40098be6050c2288b4300422d2c0008005167e00240e680030e56)) (q (ReplayFast.packedGroup 1 0xc59c929735c26a2c32087cb167626cc5a18137007100160008b3d00062ce40108b4b000e2d2496b8b45087e1cc4bfe8b3b005215ac02240038002) (ReplayFast.packedGroup 0 0x68005166a00845a58001167a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41315 : (runProg 6 (evenMask 217) (s41315,get4 s41315 0) p41315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h42 h46 h47 h64 h78 h79 h90 h91 h96 h106 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41315 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3102,Z7042,(R u1 Z4 1)⟩,⟨Z864,Z4146,Z864,Z864⟩,⟨Z1805,Z5168,Z1805,Z1805⟩,⟨(R (R Z2476 u46 46) u47 47),Z5978,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩⟩,⟨⟨(R u1 Z176 1),Z3424,(R (R Z7292 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1070,Z4409,Z1070,Z1070⟩,⟨Z1970,(R (R Z5339 u26 26) u90 90),Z1970,Z1970⟩,⟨Z2671,Z6310,Z2671,Z2671⟩⟩,⟨⟨Z387,Z3671,(R Z7574 u46 46),Z387⟩,⟨Z1195,Z4713,Z1195,Z1195⟩,⟨Z2071,Z5536,Z2071,Z2071⟩,⟨(R u53 Z2758 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z622 u15 15),Z3833,(R Z7804 u46 46),(R Z622 u15 15)⟩,⟨Z1481,(R Z4858 u78 78),Z1481,Z1481⟩,⟨Z2273,Z5746,Z2273,Z2273⟩,⟨(R u57 Z2921 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3183 u46 46),Z7077,(R u65 Z29 65)⟩,⟨Z940,Z4243,Z940,Z940⟩,⟨(R u4 Z1837 4),(R (R Z5206 u26 26) u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2502,Z6074,Z2502,Z2502⟩⟩,⟨⟨Z236,Z3471,(R (R Z7387 u64 64) u128 128),Z236⟩,⟨Z1104,Z4537,Z1104,Z1104⟩,⟨Z2007,(R (R Z5370 u26 26) u90 90),Z2007,Z2007⟩,⟨Z2698,Z6382,Z2698,Z2698⟩⟩,⟨⟨Z436,Z3713,(R Z7658 u95 95),Z436⟩,⟨Z1224,(R Z4765 u78 78),Z1224,Z1224⟩,⟨(R u121 Z2125 121),Z5564,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z663,Z3876,(R (R Z7837 u46 46) u47 47),Z663⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z4884 u78 78),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5805,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 Z2940 121),Z6857,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3259 u95 95) u128 128),(R Z7133 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4282 u26 26) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1888 53),Z5263,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2582,Z6150,Z2582,Z2582⟩⟩,⟨⟨(R Z302 u15 15),Z3534,(R (R (R Z7460 u64 64) u95 95) u128 128),(R Z302 u15 15)⟩,⟨Z1125,Z4604,Z1125,Z1125⟩,⟨Z2029,(R (R Z5396 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2718,Z6470,Z2718,Z2718⟩⟩,⟨⟨(R u91 Z535 91),Z3758,(R (R Z7711 u64 64) u128 128),(R u91 Z535 91)⟩,⟨(R u91 Z1381 91),(R (R (R Z4793 u26 26) u78 78) u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2213,Z5660,Z2213,Z2213⟩,⟨(R u117 Z2844 117),Z6740,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z3978 u78 78),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u65 Z1689 65),(R Z4901 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2382,Z5827,Z2382,Z2382⟩,⟨(R (R Z2998 u90 90) u106 106),Z6903,(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3357,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),(R (R Z4300 u26 26) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1946 u46 46),Z5300,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2639,(R (R Z6230 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z346 4),Z3591,(R Z7518 u46 46),(R u4 Z346 4)⟩,⟨Z1156,Z4646,Z1156,Z1156⟩,⟨Z2052,(R (R Z5413 u26 26) u90 90),Z2052,Z2052⟩,⟨(R u117 Z2740 117),Z6550,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3793,(R (R Z7763 u46 46) u47 47),(R u68 Z583 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z4838 u78 78),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2235,Z5720,Z2235,Z2235⟩,⟨(R Z2883 u64 64),(R Z6776 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4032 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1764 u106 106),(R (R Z5086 u26 26) u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u79 Z2436 79),Z5858,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3116 53) 57),Z7053,(R u1 Z14 1)⟩,⟨(R Z888 u26 26),Z4170,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1815,Z5184,Z1815,Z1815⟩,⟨(R (R Z2480 u46 46) u64 64),Z6010,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z187 1),Z3430,Z7301,(R u1 Z187 1)⟩,⟨Z1081,Z4482,Z1081,Z1081⟩,⟨Z1974,(R (R Z5356 u26 26) u90 90),Z1974,Z1974⟩,⟨Z2678,(R Z6334 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z396 1),Z3677,(R (R Z7596 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R Z1208 u32 32),Z4719,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2077,Z5541,Z2077,Z2077⟩,⟨(R u53 Z2762 53),(R Z6662 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z639 79),Z3854,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u79 Z639 79)⟩,⟨(R Z1497 u95 95),(R Z4871 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2278,Z5751,Z2278,Z2278⟩,⟨(R u57 Z2928 57),Z6827,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3205 u128 128),(R (R Z7081 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u91 Z948 91),(R (R Z4265 u26 26) u90 90),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1853 68),Z5228,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2506 u128 128),Z6094,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z249,Z3489,(R (R Z7397 u64 64) u128 128),Z249⟩,⟨Z1110,Z4543,Z1110,Z1110⟩,⟨Z2011,(R (R Z5383 u26 26) u90 90),Z2011,Z2011⟩,⟨Z2703,Z6402,Z2703,Z2703⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3721,(R (R Z7672 u64 64) u128 128),(R (R Z487 u78 78) u90 90)⟩,⟨Z1235,(R Z4775 u78 78),Z1235,Z1235⟩,⟨(R u42 Z2138 42),Z5571,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u53 Z2810 53),Z6714,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z677 u46 46),Z3880,(R (R Z7843 u46 46) u47 47),(R Z677 u46 46)⟩,⟨(R u96 Z1643 96),(R Z4889 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2325,Z5810,Z2325,Z2325⟩,⟨(R u121 Z2944 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3319,(R Z7137 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4286 u26 26) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),Z5267,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2601,(R (R Z6168 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨(R u79 Z315 79),Z3540,(R Z7475 u46 46),(R u79 Z315 79)⟩,⟨Z1129,Z4613,Z1129,Z1129⟩,⟨Z2035,(R (R Z5400 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u53 Z2725 53),Z6487,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3762,(R (R Z7726 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R (R Z4797 u26 26) u78 78) u90 90),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2217,Z5675,Z2217,Z2217⟩,⟨(R u117 Z2848 117),Z6746,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R (R Z3987 u26 26) u78 78) u90 90),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u65 Z1700 65),Z5064,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5834,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u57 Z3002 57),Z6940,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3375,Z7197,(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),(R (R Z4304 u26 26) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1950 u46 46),Z5310,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2649,Z6250,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z353 4),Z3609,(R Z7537 u95 95),(R u4 Z353 4)⟩,⟨Z1165,Z4674,Z1165,Z1165⟩,⟨Z2057,(R (R Z5417 u26 26) u90 90),Z2057,Z2057⟩,⟨(R u117 Z2744 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3803,(R (R Z7768 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u96 Z1439 96),(R Z4845 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2239,Z5724,Z2239,Z2239⟩,⟨Z2904,(R Z6784 u95 95),Z2904,Z2904⟩⟩,⟨⟨(R u96 Z803 96),(R Z4039 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1773,Z5107,Z1773,Z1773⟩,⟨(R u79 Z2440 79),Z5865,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R Z3073 u64 64),(R Z7018 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3142 117) 121),(R Z7064 u46 46),(R u65 Z20 65)⟩,⟨Z903,Z4182,Z903,Z903⟩,⟨(R u4 Z1822 4),(R (R Z5197 u26 26) u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2485,Z6022,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z208 65),Z3446,(R Z7316 u46 46),(R u65 Z208 65)⟩,⟨Z1089,Z4498,Z1089,Z1089⟩,⟨Z1978,(R (R Z5361 u26 26) u90 90),Z1978,Z1978⟩,⟨Z2690,(R (R Z6346 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z418 65),Z3684,(R Z7634 u95 95),(R u65 Z418 65)⟩,⟨Z1215,Z4729,Z1215,Z1215⟩,⟨Z2081,Z5555,Z2081,Z2081⟩,⟨(R u117 Z2782 117),(R Z6674 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z645,Z3861,(R Z7824 u47 47),Z645⟩,⟨Z1508,(R Z4875 u78 78),Z1508,Z1508⟩,⟨(R Z2290 u106 106),Z5793,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2932 121),(R Z6836 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3209,(R (R Z7106 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,(R (R Z4270 u26 26) u90 90),Z956,Z956⟩,⟨(R u68 Z1860 68),Z5234,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6110,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z264,Z3500,Z7428,Z264⟩,⟨Z1116,Z4551,Z1116,Z1116⟩,⟨Z2018,(R (R Z5387 u26 26) u90 90),Z2018,Z2018⟩,⟨Z2707,Z6422,Z2707,Z2707⟩⟩,⟨⟨Z493,Z3729,(R (R (R Z7684 u46 46) u64 64) u128 128),Z493⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4782 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u42 Z2159 42) u46 46),Z5584,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u53 Z2820 53),Z6726,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z735 79),Z3884,(R (R Z7848 u64 64) u128 128),(R u79 Z735 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z4893 u78 78),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2336,Z5814,Z2336,Z2336⟩,⟨(R u57 Z2948 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3333,(R (R Z7151 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),(R (R Z4290 u26 26) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z5282,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2609,Z6182,Z2609,Z2609⟩⟩,⟨⟨(R u79 Z327 79),Z3551,(R (R Z7483 u46 46) u47 47),(R u79 Z327 79)⟩,⟨Z1135,Z4619,Z1135,Z1135⟩,⟨Z2040,(R (R Z5405 u26 26) u90 90),Z2040,Z2040⟩,⟨(R u53 Z2729 53),Z6506,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3778,(R (R Z7732 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1394,(R Z4817 u78 78),Z1394,Z1394⟩,⟨Z2222,Z5686,Z2222,Z2222⟩,⟨Z2869,(R Z6761 u47 47),Z2869,Z2869⟩⟩,⟨⟨Z773,(R Z4008 u78 78),Z773,Z773⟩,⟨(R u42 Z1729 42),(R (R Z5077 u26 26) u90 90),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2428,Z5838,Z2428,Z2428⟩,⟨(R u121 Z3026 121),(R (R Z6958 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3385,(R (R Z7247 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),(R (R Z4309 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,(R (R Z5331 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2660,Z6274,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z367 68),Z3620,(R (R Z7556 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1178,Z4680,Z1178,Z1178⟩,⟨Z2061,Z5525,Z2061,Z2061⟩,⟨(R u117 Z2749 117),(R Z6593 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z605,Z3823,(R Z7782 u95 95),Z605⟩,⟨Z1459,(R Z4850 u78 78),Z1459,Z1459⟩,⟨(R u42 Z2243 42),Z5732,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z2909 u128 128),Z6791,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4045 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1787,Z5129,Z1787,Z1787⟩,⟨Z2444,Z5871,Z2444,Z2444⟩,⟨Z3086,(R Z7028 u47 47),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3179 u46 46) u64 64),Z7071,(R u65 Z24 65)⟩,⟨(R Z915 u90 90),Z4220,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1831 4),(R (R Z5202 u26 26) u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2493,Z6042,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z218 65),Z3456,(R Z7358 u46 46),(R u65 Z218 65)⟩,⟨Z1099,Z4522,Z1099,Z1099⟩,⟨(R Z1998 u47 47),(R (R Z5366 u26 26) u90 90),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2694,Z6362,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z427 65),Z3707,Z7650,(R u65 Z427 65)⟩,⟨(R u96 Z1219 96),(R Z4757 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5559,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2786 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z655,Z3868,(R (R Z7832 u64 64) u128 128),Z655⟩,⟨(R u96 Z1528 96),(R Z4879 u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2294 u106 106),Z5798,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2936 121),(R Z6845 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3234 u47 47) u64 64),Z7123,(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R (R Z4278 u26 26) u90 90),Z970,Z970⟩,⟨Z1871,Z5253,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6126,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3528,(R Z7449 u46 46),(R Z279 u78 78)⟩,⟨Z1120,Z4597,Z1120,Z1120⟩,⟨Z2025,(R (R Z5391 u26 26) u90 90),Z2025,Z2025⟩,⟨Z2714,Z6442,Z2714,Z2714⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3738,(R (R Z7696 u64 64) u128 128),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1369 91),(R (R (R Z4788 u26 26) u78 78) u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2189,Z5655,Z2189,Z2189⟩,⟨(R u117 Z2834 117),Z6733,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z742 79),Z3950,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u79 Z742 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z4897 u78 78),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2346,Z5821,Z2346,Z2346⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z6883 u64 64) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3351,(R Z7164 u47 47),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R (R Z4294 u26 26) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1925,Z5288,Z1925,Z1925⟩,⟨Z2623,Z6214,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z339 4),Z3583,Z7501,(R u4 Z339 4)⟩,⟨Z1151,Z4634,Z1151,Z1151⟩,⟨Z2045,(R (R Z5409 u26 26) u90 90),Z2045,Z2045⟩,⟨(R u53 Z2736 53),Z6526,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3786,(R Z7755 u46 46),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4822 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2226,Z5705,Z2226,Z2226⟩,⟨Z2878,Z6769,Z2878,Z2878⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4025 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1760 u106 106),(R (R Z5082 u26 26) u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2432,Z5851,Z2432,Z2432⟩,⟨(R u121 Z3036 121),(R Z6978 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3413,(R (R Z7277 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),Z4376,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R (R Z5335 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2666,Z6294,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z377 68),Z3645,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1182,Z4689,Z1182,Z1182⟩,⟨Z2066,Z5531,Z2066,Z2066⟩,⟨(R u53 Z2754 53),Z6634,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z618,Z3829,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z618⟩,⟨Z1472,(R Z4854 u78 78),Z1472,Z1472⟩,⟨(R u42 Z2254 42),Z5737,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z2916 57),Z6801,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4126 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z5161,Z1797,Z1797⟩,⟨Z2448,Z5962,Z2448,Z2448⟩,⟨Z3098,(R Z7034 u47 47),Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3103 u128 128),Z7048,(R u1 Z5 1)⟩,⟨Z877,Z4154,Z877,Z877⟩,⟨Z1808,Z5174,Z1808,Z1808⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5986,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3425,Z7295,(R u1 Z180 1)⟩,⟨Z1076,Z4469,Z1076,Z1076⟩,⟨Z1971,(R (R Z5352 u26 26) u90 90),Z1971,Z1971⟩,⟨Z2672,Z6322,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z389 1),Z3672,Z7576,(R u1 Z389 1)⟩,⟨Z1198,Z4714,Z1198,Z1198⟩,⟨Z2072,Z5538,Z2072,Z2072⟩,⟨(R u53 Z2759 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z623 u15 15),Z3835,(R (R Z7807 u64 64) u128 128),(R Z623 u15 15)⟩,⟨Z1490,(R Z4868 u78 78),Z1490,Z1490⟩,⟨Z2274,Z5748,Z2274,Z2274⟩,⟨(R u57 Z2922 57),Z6821,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3184 u46 46) u64 64),(R Z7078 u46 46),(R u65 Z30 65)⟩,⟨(R Z941 u27 27),Z4249,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1838 4),(R (R Z5207 u26 26) u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2503 u128 128),Z6078,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z238,Z3472,(R (R Z7391 u64 64) u128 128),Z238⟩,⟨Z1105,Z4538,Z1105,Z1105⟩,⟨Z2008,(R (R Z5371 u26 26) u90 90),Z2008,Z2008⟩,⟨Z2699,(R Z6386 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u42 Z447 42),Z3716,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u42 Z447 42)⟩,⟨(R u96 Z1226 96),(R Z4766 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2126 121),Z5565,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2807 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z664,Z3877,(R (R (R Z7839 u46 46) u64 64) u128 128),Z664⟩,⟨Z1568,(R Z4885 u78 78),Z1568,Z1568⟩,⟨(R Z2320 u46 46),Z5807,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z2941 121),(R Z6859 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3260 u95 95) u128 128),(R Z7134 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4283 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1891 53),Z5264,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2583,(R Z6158 u47 47),Z2583,Z2583⟩⟩,⟨⟨(R Z303 u15 15),Z3536,(R (R Z7467 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1126,Z4606,Z1126,Z1126⟩,⟨Z2030,(R (R Z5397 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u53 Z2721 53),(R Z6478 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3759,(R (R Z7717 u64 64) u128 128),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1387 91),(R (R (R Z4794 u26 26) u78 78) u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2214 u47 47),Z5662,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u117 Z2845 117),Z6742,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z753 79),(R Z3984 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u65 Z1692 65),(R Z4902 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2388,Z5829,Z2388,Z2388⟩,⟨Z2999,(R (R Z6916 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3359,(R (R Z7172 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1023,(R (R Z4301 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1947,Z5304,Z1947,Z1947⟩,⟨Z2645,Z6234,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z347 4),Z3594,Z7520,(R u4 Z347 4)⟩,⟨Z1158,Z4648,Z1158,Z1158⟩,⟨Z2053,(R (R Z5414 u26 26) u90 90),Z2053,Z2053⟩,⟨(R u117 Z2741 117),(R Z6553 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3799,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u91 Z1429 91),(R Z4840 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2236,Z5721,Z2236,Z2236⟩,⟨(R Z2884 u64 64),(R (R Z6778 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4033 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1765,(R (R Z5087 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u79 Z2437 79),Z5860,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7005 u46 46) u95 95),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3122 53) 57),Z7058,(R u1 Z15 1)⟩,⟨(R Z890 u26 26),Z4174,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1816,Z5185,Z1816,Z1816⟩,⟨Z2481,(R Z6013 u46 46),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z202 65),Z3441,(R Z7303 u46 46),(R u65 Z202 65)⟩,⟨Z1082,Z4486,Z1082,Z1082⟩,⟨Z1975,(R (R Z5357 u26 26) u90 90),Z1975,Z1975⟩,⟨Z2681,(R Z6337 u47 47),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z398 1),Z3680,(R (R Z7601 u46 46) u95 95),(R u1 Z398 1)⟩,⟨(R u96 Z1210 96),Z4721,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2078,Z5551,Z2078,Z2078⟩,⟨(R u53 Z2763 53),Z6666,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z640 79),Z3858,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u79 Z640 79)⟩,⟨Z1498,(R Z4872 u78 78),Z1498,Z1498⟩,⟨Z2285,Z5752,Z2285,Z2285⟩,⟨(R u57 Z2929 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3206 u128 128),Z7087,(R u65 Z34 65)⟩,⟨Z950,(R (R Z4266 u26 26) u90 90),Z950,Z950⟩,⟨(R u68 Z1854 68),Z5231,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2507,(R (R Z6098 u64 64) u128 128),Z2507,Z2507⟩⟩,⟨⟨Z250,Z3493,(R (R Z7410 u64 64) u128 128),Z250⟩,⟨Z1113,Z4545,Z1113,Z1113⟩,⟨Z2012,(R (R Z5384 u26 26) u90 90),Z2012,Z2012⟩,⟨Z2704,Z6406,Z2704,Z2704⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3722,(R Z7674 u46 46),(R (R Z490 u90 90) u106 106)⟩,⟨(R u57 Z1253 57),(R Z4777 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u42 Z2151 42),Z5576,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u53 Z2817 53),Z6716,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z678 u46 46),Z3881,(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z678 u46 46)⟩,⟨(R u96 Z1644 96),(R Z4890 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2328,Z5811,Z2328,Z2328⟩,⟨(R u121 Z2945 121),(R Z6870 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3320,(R (R Z7141 u46 46) u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4287 u26 26) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z5277,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2602,Z6170,Z2602,Z2602⟩⟩,⟨⟨(R u79 Z316 79),Z3545,(R (R Z7478 u64 64) u128 128),(R u79 Z316 79)⟩,⟨Z1130,Z4614,Z1130,Z1130⟩,⟨Z2036,(R (R Z5401 u26 26) u90 90),Z2036,Z2036⟩,⟨(R u53 Z2726 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3763,(R (R Z7727 u46 46) u47 47),(R u4 Z554 4)⟩,⟨(R u91 Z1391 91),(R (R (R Z4798 u26 26) u78 78) u90 90),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2219,Z5677,Z2219,Z2219⟩,⟨Z2857,(R (R Z6747 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z3988 u26 26) u78 78) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1706,Z5070,Z1706,Z1706⟩,⟨(R Z2398 u78 78),Z5835,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u57 Z3010 57),Z6941,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3376,(R Z7198 u46 46),(R u68 Z164 68)⟩,⟨(R u53 Z1041 53),(R (R Z4305 u26 26) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1951,Z5312,Z1951,Z1951⟩,⟨Z2657,Z6254,Z2657,Z2657⟩⟩,⟨⟨(R u68 Z361 68),Z3610,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u68 Z361 68)⟩,⟨Z1174,Z4676,Z1174,Z1174⟩,⟨Z2058,Z5521,Z2058,Z2058⟩,⟨(R u117 Z2745 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3806,(R (R Z7779 u47 47) u95 95),(R u68 Z592 68)⟩,⟨Z1447,(R Z4846 u78 78),Z1447,Z1447⟩,⟨Z2240,Z5726,Z2240,Z2240⟩,⟨(R Z2906 u128 128),Z6787,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4040 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1776,Z5108,Z1776,Z1776⟩,⟨Z2441,Z5866,Z2441,Z2441⟩,⟨(R Z3074 u64 64),(R Z7019 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3148 117) 121),(R Z7065 u47 47),(R u65 Z21 65)⟩,⟨(R Z911 u90 90),Z4185,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1825 4),(R (R Z5199 u26 26) u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2487,(R (R Z6026 u64 64) u128 128),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z212 65),Z3451,(R (R Z7319 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1090,Z4501,Z1090,Z1090⟩,⟨Z1981,(R (R Z5362 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2691,Z6350,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z421 65),Z3691,Z7637,(R u65 Z421 65)⟩,⟨(R u96 Z1216 96),(R Z4751 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2082,Z5556,Z2082,Z2082⟩,⟨(R u117 Z2783 117),(R Z6678 u47 47),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3862,(R (R Z7827 u46 46) u47 47),(R Z650 u78 78)⟩,⟨Z1509,(R Z4876 u78 78),Z1509,Z1509⟩,⟨(R Z2291 u106 106),Z5794,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2933 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3211,(R Z7109 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z958 91),(R (R Z4271 u26 26) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1862 68),Z5247,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6114,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3503,(R (R Z7433 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1117,Z4590,Z1117,Z1117⟩,⟨Z2021,(R (R Z5388 u26 26) u90 90),Z2021,Z2021⟩,⟨Z2709,Z6426,Z2709,Z2709⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3733,(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R Z514 u15 15) u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4783 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u42 Z2160 42),Z5585,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u53 Z2821 53),(R Z6727 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z736 79),Z3885,(R (R Z7849 u46 46) u47 47),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z4894 u78 78),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2342,Z5815,Z2342,Z2342⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z6878 u46 46) u47 47),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3335,(R (R Z7157 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1004 68),(R (R Z4291 u26 26) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),Z5283,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2610,Z6190,Z2610,Z2610⟩⟩,⟨⟨Z330,Z3560,(R (R (R Z7485 u46 46) u64 64) u128 128),Z330⟩,⟨Z1137,Z4622,Z1137,Z1137⟩,⟨Z2041,(R (R Z5406 u26 26) u90 90),Z2041,Z2041⟩,⟨(R u53 Z2731 53),Z6510,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3780,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u4 Z561 4)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R Z4818 u78 78),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨Z2223,Z5687,Z2223,Z2223⟩,⟨Z2871,(R (R Z6763 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4016 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1735,(R (R Z5079 u26 26) u90 90),Z1735,Z1735⟩,⟨Z2429,Z5843,Z2429,Z2429⟩,⟨(R u121 Z3027 121),(R Z6967 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3386,(R Z7254 u47 47),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R (R Z4310 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,(R (R Z5332 u26 26) u90 90),Z1961,Z1961⟩,⟨Z2661,(R Z6282 u47 47),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z371 68),Z3633,(R (R Z7560 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R Z1179 u95 95),Z4681,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2062,Z5528,Z2062,Z2062⟩,⟨(R u117 Z2751 117),(R (R (R Z6597 u64 64) u95 95) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z606,Z3826,(R Z7785 u95 95),Z606⟩,⟨Z1469,(R Z4851 u78 78),Z1469,Z1469⟩,⟨(R u42 Z2245 42),Z5733,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z2910 u128 128),(R (R Z6792 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4046 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,Z5134,Z1788,Z1788⟩,⟨(R u79 Z2445 79),Z5872,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3088,(R (R Z7030 u64 64) u128 128),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3180 u64 64),Z7072,(R u65 Z25 65)⟩,⟨(R Z916 u90 90),Z4224,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1833 4),(R (R Z5203 u26 26) u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2495,Z6046,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z219 65),Z3458,(R (R Z7361 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1100,Z4529,Z1100,Z1100⟩,⟨Z2000,(R (R Z5367 u26 26) u90 90),Z2000,Z2000⟩,⟨Z2695,Z6370,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z428 65),Z3708,(R (R Z7651 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1221,(R Z4760 u78 78),Z1221,Z1221⟩,⟨(R u57 Z2095 57),Z5560,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2787 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z657,Z3873,(R Z7833 u46 46),Z657⟩,⟨(R u96 Z1530 96),(R Z4880 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2295,Z5800,Z2295,Z2295⟩,⟨(R u121 Z2937 121),Z6846,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3235 u47 47) u64 64),(R Z7124 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4279 u26 26) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z5255,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2560,Z6130,Z2560,Z2560⟩⟩,⟨⟨(R Z280 u78 78),Z3530,(R Z7450 u47 47),(R Z280 u78 78)⟩,⟨Z1122,Z4598,Z1122,Z1122⟩,⟨Z2026,(R (R Z5393 u26 26) u90 90),Z2026,Z2026⟩,⟨Z2715,(R (R Z6446 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u79 Z526 79),Z3739,(R Z7698 u95 95),(R u79 Z526 79)⟩,⟨(R u91 Z1370 91),(R (R (R Z4790 u26 26) u78 78) u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2198,Z5656,Z2198,Z2198⟩,⟨(R u117 Z2835 117),Z6734,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u79 Z744 79),Z3962,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4898 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2347,Z5822,Z2347,Z2347⟩,⟨(R u121 Z2973 121),Z6896,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3352,(R (R Z7166 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R (R Z4297 u26 26) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,Z5289,Z1928,Z1928⟩,⟨Z2634,(R Z6218 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z340 4),Z3585,(R Z7503 u95 95),(R u4 Z340 4)⟩,⟨Z1152,Z4636,Z1152,Z1152⟩,⟨Z2046,(R (R Z5410 u26 26) u90 90),Z2046,Z2046⟩,⟨(R u117 Z2737 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3787,(R (R Z7758 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z4823 u78 78),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2230,Z5707,Z2230,Z2230⟩,⟨(R Z2880 u64 64),(R Z6770 u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4027 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1761,(R (R Z5083 u26 26) u90 90),Z1761,Z1761⟩,⟨Z2433,Z5854,Z2433,Z2433⟩,⟨(R u121 Z3037 121),(R (R Z6981 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3417,(R (R Z7282 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),Z4388,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,(R (R Z5336 u26 26) u90 90),Z1966,Z1966⟩,⟨Z2667,Z6298,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z378 68),Z3647,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1186,Z4694,Z1186,Z1186⟩,⟨Z2067,Z5533,Z2067,Z2067⟩,⟨(R u53 Z2755 53),(R Z6638 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z619,Z3830,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z619⟩,⟨Z1473,(R Z4855 u78 78),Z1473,Z1473⟩,⟨(R u42 Z2255 42),Z5740,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z2917 57),(R Z6802 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4128 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z5162,Z1799,Z1799⟩,⟨Z2454,Z5966,Z2454,Z2454⟩,⟨(R Z3099 u128 128),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3104 u128 128),(R Z7049 u46 46),(R u1 Z8 1)⟩,⟨(R Z885 u26 26),Z4158,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1813,Z5176,Z1813,Z1813⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6002,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z182 1),Z3427,Z7297,(R u1 Z182 1)⟩,⟨Z1077,Z4470,Z1077,Z1077⟩,⟨Z1972,(R (R Z5354 u26 26) u90 90),Z1972,Z1972⟩,⟨Z2673,Z6326,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z392 1),Z3674,(R (R Z7577 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R Z1203 u32 32),Z4716,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2073,Z5539,Z2073,Z2073⟩,⟨(R u53 Z2760 53),Z6654,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 Z637 79),Z3837,(R (R Z7811 u64 64) u128 128),(R u79 Z637 79)⟩,⟨(R Z1495 u95 95),(R Z4869 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2275,Z5749,Z2275,Z2275⟩,⟨(R u57 Z2926 57),Z6822,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3203,(R Z7079 u47 47),(R u65 Z31 65)⟩,⟨(R Z942 u27 27),(R (R Z4257 u26 26) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1848 68),Z5224,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2504 u128 128),Z6082,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z242,Z3475,(R (R (R Z7394 u46 46) u64 64) u128 128),Z242⟩,⟨Z1107,Z4540,Z1107,Z1107⟩,⟨Z2009,(R (R Z5372 u26 26) u90 90),Z2009,Z2009⟩,⟨Z2700,Z6394,Z2700,Z2700⟩⟩,⟨⟨(R u42 Z453 42),Z3718,(R (R Z7666 u64 64) u128 128),(R u42 Z453 42)⟩,⟨(R u96 Z1228 96),(R Z4767 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2128 121),Z5568,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2808 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z666,Z3878,(R (R (R Z7841 u47 47) u64 64) u128 128),Z666⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z4887 u78 78),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R Z2321 u47 47),Z5808,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 Z2942 121),(R Z6860 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3261 u95 95) u128 128),Z7135,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4284 u26 26) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),Z5265,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2585,Z6162,Z2585,Z2585⟩⟩,⟨⟨Z304,Z3538,Z7468,Z304⟩,⟨Z1127,Z4608,Z1127,Z1127⟩,⟨Z2032,(R (R Z5398 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u53 Z2722 53),(R Z6482 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z546,Z3760,(R Z7719 u46 46),Z546⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R (R Z4795 u26 26) u78 78) u90 90),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R Z2215 u47 47),Z5672,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u117 Z2846 117),(R Z6744 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R (R (R Z3985 u26 26) u78 78) u90 90),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u65 Z1694 65),(R Z4903 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2395 u106 106),Z5830,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z6931 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3372,(R (R Z7187 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R (R Z4302 u26 26) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1948 u46 46),Z5305,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2646,Z6238,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z351 4),Z3595,(R Z7522 u95 95),(R u4 Z351 4)⟩,⟨Z1161,Z4660,Z1161,Z1161⟩,⟨Z2055,(R (R Z5415 u26 26) u90 90),Z2055,Z2055⟩,⟨(R u117 Z2742 117),(R Z6558 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3800,(R Z7766 u47 47),(R u68 Z587 68)⟩,⟨(R u91 Z1430 91),(R Z4842 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2237,Z5722,Z2237,Z2237⟩,⟨Z2895,Z6781,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z793 79),(R Z4035 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1770,Z5103,Z1770,Z1770⟩,⟨Z2438,Z5861,Z2438,Z2438⟩,⟨Z3052,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u53 Z3123 53) 57),(R Z7059 u95 95),(R u1 Z16 1)⟩,⟨Z891,Z4177,Z891,Z891⟩,⟨Z1817,(R (R Z5194 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2482,(R Z6017 u47 47),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z206 65),Z3443,(R Z7304 u47 47),(R u65 Z206 65)⟩,⟨Z1087,Z4490,Z1087,Z1087⟩,⟨Z1976,(R (R Z5359 u26 26) u90 90),Z1976,Z1976⟩,⟨Z2683,(R Z6338 u47 47),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z401 1),Z3682,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u1 Z401 1)⟩,⟨Z1212,Z4722,Z1212,Z1212⟩,⟨Z2079,Z5552,Z2079,Z2079⟩,⟨(R u117 Z2780 117),(R (R Z6669 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z641 79),Z3859,(R (R Z7817 u64 64) u128 128),(R u79 Z641 79)⟩,⟨(R Z1499 u95 95),(R Z4873 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2287,Z5789,Z2287,Z2287⟩,⟨(R u121 Z2930 121),(R Z6830 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z3207 u128 128),(R Z7091 u46 46),Z35⟩,⟨(R u91 Z952 91),(R (R Z4268 u26 26) u90 90),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1857 68),Z5232,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6100 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z251,Z3495,Z7426,Z251⟩,⟨Z1114,Z4546,Z1114,Z1114⟩,⟨Z2013,(R (R Z5385 u26 26) u90 90),Z2013,Z2013⟩,⟨Z2705,Z6410,Z2705,Z2705⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3725,(R (R Z7677 u64 64) u128 128),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1256 u26 26) u27 27),(R Z4780 u78 78),(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨(R (R u42 Z2157 42) u46 46),Z5582,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u53 Z2818 53),Z6719,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z732 79),Z3882,(R Z7846 u47 47),(R u79 Z732 79)⟩,⟨(R u96 Z1646 96),(R Z4891 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2330,Z5812,Z2330,Z2330⟩,⟨Z2946,(R (R Z6873 u64 64) u128 128),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3323,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4288 u26 26) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),Z5278,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2607,Z6174,Z2607,Z2607⟩⟩,⟨⟨(R u79 Z321 79),Z3547,(R Z7480 u47 47),(R u79 Z321 79)⟩,⟨Z1132,Z4616,Z1132,Z1132⟩,⟨Z2038,(R (R Z5402 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u53 Z2727 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3775,(R Z7728 u46 46),(R u4 Z555 4)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4814 u78 78),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2220,Z5678,Z2220,Z2220⟩,⟨Z2859,Z6748,Z2859,Z2859⟩⟩,⟨⟨Z758,(R Z4002 u78 78),Z758,Z758⟩,⟨Z1712,(R (R Z5074 u26 26) u90 90),Z1712,Z1712⟩,⟨(R (R Z2399 u78 78) u106 106),Z5836,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 Z3011 57),(R Z6942 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3382,(R (R Z7201 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),(R (R Z4306 u26 26) u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1954,(R (R Z5328 u26 26) u90 90),Z1954,Z1954⟩,⟨Z2658,Z6266,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z365 68),Z3611,(R (R Z7545 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R Z1176 u95 95),Z4678,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2059,Z5523,Z2059,Z2059⟩,⟨(R u117 Z2747 117),(R Z6573 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z595,Z3808,(R Z7780 u95 95),Z595⟩,⟨Z1450,(R Z4847 u78 78),Z1450,Z1450⟩,⟨Z2241,Z5729,Z2241,Z2241⟩,⟨(R Z2907 u128 128),(R Z6789 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z811,(R Z4042 u78 78),Z811,Z811⟩,⟨Z1777,Z5111,Z1777,Z1777⟩,⟨(R u79 Z2442 79),Z5867,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R Z3075 u64 64),(R (R Z7021 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3149 117) 121),(R (R Z7067 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z913,(R (R Z4190 u26 26) u90 90),Z913,Z913⟩,⟨(R u4 Z1827 4),(R (R Z5200 u26 26) u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2489,Z6030,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z213 65),Z3454,(R (R Z7342 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1091,Z4506,Z1091,Z1091⟩,⟨Z1984,(R (R Z5364 u26 26) u90 90),Z1984,Z1984⟩,⟨Z2692,Z6354,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z422 65),Z3692,Z7641,(R u65 Z422 65)⟩,⟨(R u96 Z1217 96),(R (R (R Z4752 u26 26) u78 78) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2083,Z5557,Z2083,Z2083⟩,⟨(R u117 Z2784 117),Z6682,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z653,Z3863,(R (R (R Z7829 u46 46) u64 64) u128 128),Z653⟩,⟨Z1510,(R Z4877 u78 78),Z1510,Z1510⟩,⟨(R Z2292 u106 106),Z5795,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2934 121),Z6843,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3232 u47 47) u64 64),Z7112,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z961 91),(R (R Z4272 u26 26) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1863 68),Z5249,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6118,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3505,Z7439,(R Z276 u78 78)⟩,⟨Z1118,Z4592,Z1118,Z1118⟩,⟨Z2022,(R (R Z5389 u26 26) u90 90),Z2022,Z2022⟩,⟨Z2710,Z6430,Z2710,Z2710⟩⟩,⟨⟨(R Z515 u15 15),Z3735,(R (R Z7687 u64 64) u128 128),(R Z515 u15 15)⟩,⟨(R u121 Z1279 121),(R (R (R Z4785 u26 26) u78 78) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u42 Z2161 42) u46 46),Z5586,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u53 Z2822 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z738 79),Z3886,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u79 Z738 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z4895 u78 78),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2344,Z5816,Z2344,Z2344⟩,⟨(R u57 Z2951 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3337,(R Z7159 u46 46),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R (R Z4292 u26 26) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z5284,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2611,Z6206,Z2611,Z2611⟩⟩,⟨⟨Z334,Z3581,(R (R (R Z7487 u47 47) u64 64) u128 128),Z334⟩,⟨Z1140,Z4625,Z1140,Z1140⟩,⟨Z2042,(R (R Z5407 u26 26) u90 90),Z2042,Z2042⟩,⟨(R u53 Z2732 53),Z6514,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3782,(R (R Z7747 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R (R (R Z1416 u26 26) u27 27) u32 32),(R Z4819 u78 78),(R (R (R Z1416 u26 26) u27 27) u32 32),(R (R (R Z1416 u26 26) u27 27) u32 32)⟩,⟨Z2224,Z5692,Z2224,Z2224⟩,⟨Z2872,Z6764,Z2872,Z2872⟩⟩,⟨⟨(R Z780 u15 15),(R Z4018 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1744,(R (R Z5080 u26 26) u90 90),Z1744,Z1744⟩,⟨Z2430,Z5848,Z2430,Z2430⟩,⟨(R u121 Z3028 121),(R (R Z6970 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3390,(R (R Z7256 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R (R Z4311 u26 26) u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R (R Z5333 u26 26) u90 90),Z1963,Z1963⟩,⟨Z2663,Z6286,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z372 68),Z3635,(R (R Z7561 u46 46) u47 47),(R u68 Z372 68)⟩,⟨(R Z1180 u95 95),Z4685,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2064,Z5529,Z2064,Z2064⟩,⟨(R u117 Z2752 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z607,Z3827,(R (R Z7788 u47 47) u95 95),Z607⟩,⟨Z1470,(R Z4852 u78 78),Z1470,Z1470⟩,⟨Z2248,Z5734,Z2248,Z2248⟩,⟨(R Z2911 u128 128),Z6796,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4047 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5136,Z1789,Z1789⟩,⟨(R u79 Z2446 79),Z5954,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3092,(R (R Z7031 u46 46) u47 47),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3181 u46 46) u64 64),(R Z7073 u95 95),(R u65 Z27 65)⟩,⟨Z917,Z4228,Z917,Z917⟩,⟨(R u4 Z1834 4),(R (R Z5204 u26 26) u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2498,Z6054,Z2498,Z2498⟩⟩,⟨⟨Z225,Z3469,(R (R (R Z7369 u64 64) u95 95) u128 128),Z225⟩,⟨Z1101,Z4530,Z1101,Z1101⟩,⟨(R Z2001 u47 47),(R (R Z5368 u26 26) u90 90),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2696,Z6374,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z430 65),Z3710,(R Z7653 u95 95),(R u65 Z430 65)⟩,⟨(R u96 Z1222 96),(R Z4761 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2121 121),Z5562,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2788 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z658,Z3874,(R Z7834 u47 47),Z658⟩,⟨Z1535,(R Z4881 u78 78),Z1535,Z1535⟩,⟨(R (R Z2316 u46 46) u47 47),Z5801,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 Z2938 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3237 u47 47),(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4280 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z5259,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2576,Z6142,Z2576,Z2576⟩⟩,⟨⟨Z281,Z3531,Z7451,Z281⟩,⟨Z1123,Z4602,Z1123,Z1123⟩,⟨Z2027,(R (R Z5394 u26 26) u90 90),Z2027,Z2027⟩,⟨Z2716,Z6450,Z2716,Z2716⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3741,(R Z7703 u95 95),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1375 91),(R (R (R Z4791 u26 26) u78 78) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2210 u47 47),Z5657,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u117 Z2836 117),Z6738,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z746 79),Z3966,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,(R Z4899 u78 78),Z1659,Z1659⟩,⟨Z2376,Z5823,Z2376,Z2376⟩,⟨(R u121 Z2974 121),(R Z6897 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3353,(R (R Z7167 u46 46) u47 47),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R (R Z4298 u26 26) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z5290,Z1937,Z1937⟩,⟨Z2635,(R Z6222 u47 47),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z341 4),Z3586,Z7510,(R u4 Z341 4)⟩,⟨Z1153,Z4637,Z1153,Z1153⟩,⟨Z2047,(R (R Z5411 u26 26) u90 90),Z2047,Z2047⟩,⟨(R u117 Z2738 117),Z6542,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3789,(R Z7760 u47 47),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4824 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2232,Z5717,Z2232,Z2232⟩,⟨(R Z2881 u64 64),Z6773,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4028 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1762 u106 106),(R (R Z5084 u26 26) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u79 Z2434 79),Z5855,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3418,(R (R Z7286 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),Z4396,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1967,(R (R Z5337 u26 26) u90 90),Z1967,Z1967⟩,⟨Z2668,Z6302,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z379 68),Z3649,(R (R Z7566 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1189,Z4696,Z1189,Z1189⟩,⟨Z2068,Z5534,Z2068,Z2068⟩,⟨(R u53 Z2756 53),(R Z6642 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z620 u15 15),Z3831,(R (R (R Z7796 u64 64) u95 95) u128 128),(R Z620 u15 15)⟩,⟨Z1478,(R Z4856 u78 78),Z1478,Z1478⟩,⟨(R u42 Z2256 42),Z5744,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z2918 57),(R Z6803 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4134,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,Z5163,Z1802,Z1802⟩,⟨Z2472,Z5970,Z2472,Z2472⟩,⟨(R Z3100 u128 128),(R (R Z7036 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3110 53) 57),(R (R Z7052 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z887,Z4166,Z887,Z887⟩,⟨Z1814,Z5179,Z1814,Z1814⟩,⟨(R (R Z2479 u47 47) u64 64),Z6006,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3428,(R Z7298 u95 95),(R u1 Z186 1)⟩,⟨Z1079,Z4478,Z1079,Z1079⟩,⟨Z1973,(R (R Z5355 u26 26) u90 90),Z1973,Z1973⟩,⟨Z2677,Z6330,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z395 1),Z3675,Z7586,(R u1 Z395 1)⟩,⟨(R Z1207 u32 32),Z4717,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2076,Z5540,Z2076,Z2076⟩,⟨(R u53 Z2761 53),(R Z6658 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z638 79),Z3840,(R (R Z7812 u46 46) u47 47),(R u79 Z638 79)⟩,⟨(R Z1496 u95 95),(R Z4870 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2276,Z5750,Z2276,Z2276⟩,⟨(R u57 Z2927 57),Z6823,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3204,Z7080,(R u65 Z32 65)⟩,⟨(R u91 Z945 91),(R (R Z4258 u26 26) u90 90),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1851 68),Z5226,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2505 u128 128),(R Z6086 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z248,Z3488,(R (R (R Z7396 u47 47) u64 64) u128 128),Z248⟩,⟨Z1108,Z4541,Z1108,Z1108⟩,⟨Z2010,(R (R Z5382 u26 26) u90 90),Z2010,Z2010⟩,⟨Z2701,(R (R Z6398 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R Z461 u26 26),Z3719,Z7668,(R Z461 u26 26)⟩,⟨Z1231,(R (R (R Z4768 u26 26) u78 78) u90 90),Z1231,Z1231⟩,⟨(R Z2131 u106 106),Z5570,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2809 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z669,Z3879,(R (R Z7842 u64 64) u128 128),Z669⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z4888 u78 78),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2323,Z5809,Z2323,Z2323⟩,⟨(R u121 Z2943 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3263 u95 95),(R (R Z7136 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4285 u26 26) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z5266,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2600,(R (R Z6166 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨Z310,Z3539,(R (R Z7473 u64 64) u128 128),Z310⟩,⟨Z1128,Z4609,Z1128,Z1128⟩,⟨Z2033,(R (R Z5399 u26 26) u90 90),Z2033,Z2033⟩,⟨(R u53 Z2724 53),Z6486,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3761,(R (R Z7722 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R (R Z4796 u26 26) u78 78) u90 90),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2216,Z5674,Z2216,Z2216⟩,⟨(R u117 Z2847 117),(R Z6745 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R (R (R Z3986 u26 26) u78 78) u90 90),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u65 Z1698 65),(R (R Z5057 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5833,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u57 Z3001 57),Z6934,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3373,Z7191,(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),(R (R Z4303 u26 26) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1949 u46 46),Z5308,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2648,Z6246,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z352 4),Z3596,(R (R Z7530 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1162,Z4663,Z1162,Z1162⟩,⟨Z2056,(R (R Z5416 u26 26) u90 90),Z2056,Z2056⟩,⟨(R u117 Z2743 117),Z6562,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3801,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u96 Z1438 96),(R Z4843 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2238,Z5723,Z2238,Z2238⟩,⟨Z2901,Z6783,Z2901,Z2901⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4037 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1771,Z5106,Z1771,Z1771⟩,⟨Z2439,Z5864,Z2439,Z2439⟩,⟨Z3072,(R (R Z7015 u64 64) u128 128),Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3136 117) 121),Z7062,(R u1 Z18 1)⟩,⟨Z897,Z4178,Z897,Z897⟩,⟨Z1818,(R (R Z5196 u26 26) u90 90),Z1818,Z1818⟩,⟨Z2484,(R Z6018 u47 47),Z2484,Z2484⟩⟩,⟨⟨(R u65 Z207 65),Z3445,(R (R Z7306 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1088,Z4494,Z1088,Z1088⟩,⟨Z1977,(R (R Z5360 u26 26) u90 90),Z1977,Z1977⟩,⟨Z2684,Z6342,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z415 65),Z3683,(R (R Z7626 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u96 Z1213 96),Z4725,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2080,Z5553,Z2080,Z2080⟩,⟨(R u117 Z2781 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z644,Z3860,(R (R Z7822 u64 64) u128 128),Z644⟩,⟨Z1500,(R Z4874 u78 78),Z1500,Z1500⟩,⟨(R Z2289 u106 106),Z5792,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2931 121),(R Z6835 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3208 u128 128),(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z954 91),(R (R Z4269 u26 26) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1859 68),Z5233,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6106,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z254,Z3498,Z7427,Z254⟩,⟨Z1115,Z4549,Z1115,Z1115⟩,⟨Z2016,(R (R Z5386 u26 26) u90 90),Z2016,Z2016⟩,⟨Z2706,Z6418,Z2706,Z2706⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3727,(R (R Z7681 u64 64) u128 128),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4781 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u42 Z2158 42) u46 46),Z5583,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u53 Z2819 53),Z6725,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z733 79),Z3883,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u79 Z733 79)⟩,⟨(R u96 Z1649 96),(R Z4892 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2334,Z5813,Z2334,Z2334⟩,⟨(R u57 Z2947 57),(R Z6874 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3331,(R Z7148 u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z999 68),(R (R Z4289 u26 26) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1911 117),Z5281,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2608,Z6178,Z2608,Z2608⟩⟩,⟨⟨(R u79 Z322 79),Z3550,(R (R Z7482 u64 64) u128 128),(R u79 Z322 79)⟩,⟨Z1134,Z4617,Z1134,Z1134⟩,⟨Z2039,(R (R Z5404 u26 26) u90 90),Z2039,Z2039⟩,⟨(R u53 Z2728 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3776,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z4815 u78 78),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2221,Z5679,Z2221,Z2221⟩,⟨Z2865,(R Z6760 u46 46),Z2865,Z2865⟩⟩,⟨⟨Z771,(R Z4004 u78 78),Z771,Z771⟩,⟨(R u42 Z1723 42),(R (R Z5076 u26 26) u90 90),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5837,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 Z3013 57),(R (R Z6945 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3384,(R (R Z7237 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),(R (R Z4307 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,(R (R Z5329 u26 26) u90 90),Z1955,Z1955⟩,⟨Z2659,Z6270,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z366 68),Z3613,(R Z7553 u46 46),(R u68 Z366 68)⟩,⟨(R Z1177 u95 95),Z4679,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2060,Z5524,Z2060,Z2060⟩,⟨(R u117 Z2748 117),(R (R Z6589 u47 47) u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z599,Z3809,(R (R (R Z7781 u64 64) u95 95) u128 128),Z599⟩,⟨Z1458,(R Z4848 u78 78),Z1458,Z1458⟩,⟨Z2242,Z5730,Z2242,Z2242⟩,⟨Z2908,(R Z6790 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z814 1),(R Z4044 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5114,Z1782,Z1782⟩,⟨(R u79 Z2443 79),Z5868,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3076,(R (R Z7026 u64 64) u128 128),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,Z7070,(R u65 Z23 65)⟩,⟨(R Z914 u90 90),Z4212,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1828 4),(R (R Z5201 u26 26) u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2491,Z6038,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z214 65),Z3455,(R (R Z7352 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1093,Z4509,Z1093,Z1093⟩,⟨Z1990,(R (R Z5365 u26 26) u90 90),Z1990,Z1990⟩,⟨Z2693,Z6358,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z424 65),Z3696,(R (R Z7642 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1218,(R Z4756 u78 78),Z1218,Z1218⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5558,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2785 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z654,Z3866,(R (R (R Z7831 u47 47) u64 64) u128 128),Z654⟩,⟨Z1520,(R Z4878 u78 78),Z1520,Z1520⟩,⟨Z2293,Z5797,Z2293,Z2293⟩,⟨(R u121 Z2935 121),(R Z6844 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3233 u64 64),(R (R Z7117 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,(R (R Z4277 u26 26) u90 90),Z966,Z966⟩,⟨(R u68 Z1864 68),Z5250,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6122,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z277,Z3527,(R (R Z7443 u64 64) u128 128),Z277⟩,⟨Z1119,Z4595,Z1119,Z1119⟩,⟨Z2024,(R (R Z5390 u26 26) u90 90),Z2024,Z2024⟩,⟨Z2713,(R Z6434 u46 46),Z2713,Z2713⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3737,(R Z7694 u47 47),(R (R Z518 u15 15) u27 27)⟩,⟨(R u121 Z1280 121),(R (R (R Z4787 u26 26) u78 78) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u42 Z2162 42) u46 46),Z5654,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u117 Z2833 117),Z6732,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z740 79),Z3930,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u79 Z740 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z4896 u78 78),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2345,Z5819,Z2345,Z2345⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3341,(R (R Z7162 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R (R Z4293 u26 26) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z5286,Z1924,Z1924⟩,⟨Z2613,Z6210,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z335 4),Z3582,(R (R Z7488 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1146,Z4630,Z1146,Z1146⟩,⟨Z2044,(R (R Z5408 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u53 Z2735 53),(R Z6522 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3784,(R (R Z7753 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z4820 u78 78),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2225,Z5700,Z2225,Z2225⟩,⟨Z2875,Z6767,Z2875,Z2875⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4024 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1750,(R (R Z5081 u26 26) u90 90),Z1750,Z1750⟩,⟨(R u79 Z2431 79),Z5849,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6976,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3412,(R (R Z7271 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R (R Z4312 u26 26) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1964,(R (R Z5334 u26 26) u90 90),Z1964,Z1964⟩,⟨Z2665,(R (R Z6290 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z373 68),Z3642,(R Z7562 u46 46),(R u68 Z373 68)⟩,⟨(R Z1181 u95 95),Z4686,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2065,Z5530,Z2065,Z2065⟩,⟨Z2753,Z6630,Z2753,Z2753⟩⟩,⟨⟨Z609,Z3828,(R (R (R Z7790 u64 64) u95 95) u128 128),Z609⟩,⟨Z1471,(R Z4853 u78 78),Z1471,Z1471⟩,⟨(R u42 Z2253 42),Z5736,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z2914 57),Z6798,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4125 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,Z5157,Z1796,Z1796⟩,⟨(R u79 Z2447 79),Z5958,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3094,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3182 u46 46) u64 64),Z7076,(R u65 Z28 65)⟩,⟨(R Z938 u27 27),Z4241,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),(R (R Z5205 u26 26) u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2501 u128 128),Z6062,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z228,Z3470,(R (R Z7376 u64 64) u128 128),Z228⟩,⟨Z1103,Z4534,Z1103,Z1103⟩,⟨(R Z2003 u47 47),(R (R Z5369 u26 26) u90 90),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2697,Z6378,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z431 65),Z3712,(R (R Z7656 u46 46) u95 95),(R u65 Z431 65)⟩,⟨(R u96 Z1223 96),(R Z4764 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2123 121),Z5563,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2789 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z660,Z3875,(R (R Z7836 u64 64) u128 128),Z660⟩,⟨(R u96 Z1541 96),(R Z4882 u78 78),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5802,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 Z2939 121),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3258 u128 128),Z7132,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4281 u26 26) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),Z5260,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2581,Z6146,Z2581,Z2581⟩⟩,⟨⟨Z291,Z3533,(R (R Z7452 u64 64) u128 128),Z291⟩,⟨Z1124,Z4603,Z1124,Z1124⟩,⟨Z2028,(R (R Z5395 u26 26) u90 90),Z2028,Z2028⟩,⟨Z2717,Z6461,Z2717,Z2717⟩⟩,⟨⟨(R u79 Z532 79),Z3756,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u79 Z532 79)⟩,⟨(R u91 Z1377 91),(R (R (R Z4792 u26 26) u78 78) u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2212 u47 47),Z5658,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u117 Z2843 117),(R Z6739 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z749 79),Z3970,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u1 Z1663 1),(R Z4900 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2377,Z5825,Z2377,Z2377⟩,⟨(R u121 Z2977 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3355,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R (R Z4299 u26 26) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1945 u46 46),Z5294,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2636,Z6226,Z2636,Z2636⟩⟩,⟨⟨(R u4 Z345 4),Z3589,(R (R Z7511 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1155,Z4642,Z1155,Z1155⟩,⟨Z2050,(R (R Z5412 u26 26) u90 90),Z2050,Z2050⟩,⟨(R u117 Z2739 117),Z6546,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3791,(R (R Z7762 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4825 u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2233,Z5719,Z2233,Z2233⟩,⟨Z2882,(R Z6775 u46 46),Z2882,Z2882⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4030 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1763 u106 106),(R (R Z5085 u26 26) u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2435,Z5856,Z2435,Z2435⟩,⟨(R u121 Z3039 121),Z6995,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3422,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),Z4408,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,(R (R Z5338 u26 26) u90 90),Z1968,Z1968⟩,⟨Z2670,Z6306,Z2670,Z2670⟩⟩,⟨⟨Z384,Z3651,Z7567,Z384⟩,⟨Z1192,Z4700,Z1192,Z1192⟩,⟨Z2070,Z5535,Z2070,Z2070⟩,⟨(R u53 Z2757 53),Z6646,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z621 u15 15),Z3832,(R (R Z7802 u64 64) u128 128),(R Z621 u15 15)⟩,⟨Z1479,(R Z4857 u78 78),Z1479,Z1479⟩,⟨Z2267,Z5745,Z2267,Z2267⟩,⟨(R u57 Z2920 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z859,Z4142,Z859,Z859⟩,⟨Z1803,Z5164,Z1803,Z1803⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5974,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3101 u128 128),Z7038,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41315 ok41315)
