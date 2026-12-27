import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s18461 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9150548917749667250206) (lf 286725) (lf 286725)) (node (lf 3825606697) (lf 6124985643284297842702) (lf 3825606697) (lf 3825606697)) (lf 66526426882133) (lf 3473723)) (node (node (lf 11476885643) (lf 1144027563506122804) (lf 11476885643) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 6936804515414115024916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8523538463) (lf 774706006252159006)) (node (node (lf 2214797335) (lf 17046683732) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860061) (lf 6789140497428692369440) (lf 68723570860061) (lf 68723570860061)) (lf 15906676941) (lf 1144026464464650316)) (node (node (lf 34636831121431) (lf 972859989528608790) (lf 34636831121431) (lf 34636831121431)) (lf 15638012101) (lf 139104127525053) (lf 113255335444508))) (node (node (node (lf 1597587) (lf 102266124582956) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 6789095451536813932558) (lf 3959808043) (lf 3959808043)) (lf 14765744282) (lf 3342681)) (node (node (lf 6420178585566483398790) (lf 119858981978166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661720085) (lf 7010456384819777716246) (lf 33538661720085) (lf 33538661720085)) (lf 107598678076773038304280644) (lf 1134993976442454046)) (node (node (lf 14564139161) (lf 136354475212896) (lf 14564139161) (lf 14564139161)) (node (lf 34638576082975) (lf 8117414157129253093408) (lf 34638576082975) (lf 34638576082975)) (lf 17114718383) (lf 1026938371710943318)) (node (node (lf 88521357615247) (lf 6124985642184786214924) (lf 88521357615247) (lf 88521357615247)) (lf 12249124504285601153092) (lf 3416479) (lf 1144040757645852700))) (node (node (node (lf 1171591) (lf 102266258800686) (lf 1171591) (lf 1171591)) (node (lf 103915728511147) (lf 7010609502809062080526) (lf 103915728511147) (lf 103915728511147)) (lf 53332555702301) (lf 3391851)) (node (node (lf 11879456909) (lf 123157785346106) (lf 11879456909) (lf 11879456909)) (node (lf 66524279136309) (lf 7010609507207108591638) (lf 66524279136309) (lf 66524279136309)) (lf 15638257865) (lf 139646903238708)) (node (node (lf 981871590588432522) (lf 9372081008709192351820) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019321196298414) (lf 7231952430489609371686) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 8389566565) (lf 11543085084)) (node (node (lf 123705863954577) (lf 6936669403027247153164) (lf 123705863954577) (lf 123705863954577)) (lf 113813078204559) (lf 3293463) (lf 9371765731446508404766))) (node (node (node (lf 1384593) (lf 9372062977818008420398) (lf 1384593) (lf 1384593)) (node (lf 105015240155307) (lf 6051252713483388846100) (lf 105015240155307) (lf 105015240155307)) (lf 8523620443) (lf 3219847)) (node (node (lf 10201768068) (lf 139651667968076) (lf 10201768068) (lf 10201768068)) (node (lf 94905178124557991190806554) (lf 8117315074638915878938) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1958091) (lf 14630821978)) (node (node (lf 51129505521685) (lf 1135026961187029076) (lf 51129505521685) (lf 51129505521685)) (node (lf 98530627489893313900199942) (lf 7969885255928744820796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2039929) (lf 13825064988)) (node (node (lf 1368103) (lf 8117360102938608271372) (lf 1368103) (lf 1368103)) (lf 51133264076869) (lf 3309873) (lf 138549069316126)))) (node (node (node (node (lf 286739) (lf 9298140884738121613342) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 8117234003248553295886) (lf 11879653543) (lf 11879653543)) (lf 123709622509769) (lf 3547567)) (node (node (lf 42333143965709) (lf 1144031961552699444) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 8117396136133673811988) (lf 11879702701) (lf 11879702701)) (lf 794713) (lf 10603446279)) (node (node (lf 5972893717) (lf 126458199326806) (lf 5972893717) (lf 5972893717)) (node (lf 68723570745373) (lf 6936723457217891975200) (lf 68723570745373) (lf 68723570745373)) (lf 15906480301) (lf 981897977390645326)) (node (node (lf 4228128799) (lf 972878681226281016) (lf 4228128799) (lf 4228128799)) (lf 5302231115) (lf 139104060407996) (lf 1144027563506122780))) (node (node (node (lf 106501) (lf 123156845821996) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 6493974567954688507918) (lf 12550774955) (lf 12550774955)) (lf 1810525) (lf 3490139)) (node (node (lf 7600842271574514024582) (lf 138550679928886) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638441930775) (lf 6789122477532624715798) (lf 34638441930775) (lf 34638441930775)) (lf 129757943210148) (lf 11543814188)) (node (node (lf 50029859676187) (lf 136354877866086) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823216672815) (lf 8117459193125526880288) (lf 69823216672815) (lf 69823216672815)) (lf 1941737) (lf 1008926172358901850)) (node (node (lf 105014166282383) (lf 7010429357724455305228) (lf 105014166282383) (lf 105014166282383)) (lf 14832738507) (lf 3383707) (lf 6862972508620426952734))) (node (node (node (lf 598033) (lf 113261375242286) (lf 598033) (lf 598033)) (node (lf 130304812884109) (lf 5903633724897170210836) (lf 130304812884109) (lf 130304812884109)) (lf 68725718556701) (lf 3285391)) (node (node (lf 1450129) (lf 138550948364346) (lf 1450129) (lf 1450129)) (node (lf 136901614297257) (lf 8117423158830949711894) (lf 136901614297257) (lf 136901614297257)) (lf 16712016041) (lf 927843786745823290)) (node (node (lf 18143888236565) (lf 9150548944137946316878) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 7010609525898806263864) (lf 13356277955) (lf 13356277955)) (lf 7852564533) (lf 125351036878876)) (node (node (lf 1008894837821472912) (lf 6493974566855176880140) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1695949) (lf 3490077) (lf 9150422816960100646942))) (node (node (node (lf 1646761) (lf 13690830900) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 6936696429023057936404) (lf 131403519221903) (lf 131403519221903)) (lf 6510272543) (lf 3441021)) (node (node (lf 84023517438318590189256710) (lf 123159127523406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 7010591495007622332442) (lf 105015911211163) (lf 105015911211163)) (lf 1941613) (lf 15436128358)) (node (node (lf 33537050976269) (lf 1144052852273938516) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093574) (lf 8117540278809540624454) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13872496542763149099064) (lf 15033171996)) (node (node (lf 96218610196643) (lf 8117396131735627300876) (lf 96218610196643) (lf 96218610196643)) (lf 102762974726248130400632900) (lf 3506485) (lf 9298077834343338311710)))) (node (node (node (node (lf 1335429) (lf 9150620975343705309214) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 6493929531958414721038) (lf 12416524453) (lf 12416524453)) (lf 1117015867454570696) (lf 3490125)) (node (node (lf 918828891447050372) (lf 1144050653250650164) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 8117414150532183326740) (lf 11879686289) (lf 11879686289)) (lf 123709890961569) (lf 927828393717252126)) (node (node (lf 10805780631) (lf 123159932829786) (lf 10805780631) (lf 10805780631)) (node (lf 16912982202) (lf 6936768493214165762080) (lf 16912982202) (lf 16912982202)) (lf 8523735087) (lf 1135020364721520718)) (node (node (lf 34636696870927) (lf 990910671921840216) (lf 34636696870927) (lf 34636696870927)) (lf 14698520779) (lf 17114718399) (lf 139646433132572))) (node (node (node (lf 1155205) (lf 139649520484396) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 7969714093854136991758) (lf 11745452171) (lf 11745452171)) (lf 68725718605909) (lf 3375461)) (node (node (lf 2214731789) (lf 9371927874227233570870) (lf 2214731789) (lf 2214731789)) (node (lf 11437260579666835947542) (lf 7969714098252183502870) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13208364209916567371846) (lf 1008900883457245228)) (node (node (lf 85231410240267290920763402) (lf 139654620758136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 6789149506826970382372) (lf 105015911309471) (lf 105015911309471)) (lf 958563) (lf 1144039658604183652)) (node (node (lf 720663361889681550) (lf 5903633720499123699724) (lf 720663361889681550) (lf 720663361889681550)) (lf 15906480269) (lf 3293449) (lf 9371729702649489375262))) (node (node (node (lf 1253511) (lf 123156980039726) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 7969669061156398088212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 139103053766861) (lf 3424627)) (node (node (lf 10134659219) (lf 113263388508236) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475160) (lf 6493974574551758274586) (lf 136351858475160) (lf 136351858475160)) (lf 892971) (lf 13691297868)) (node (node (lf 15944730714125) (lf 9298140911126400680014) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 7969876246530466807864) (lf 1613893) (lf 1613893)) (lf 2040023) (lf 963870381587218460)) (node (node (lf 11476967587) (lf 7969714092754625363980) (lf 11476967587) (lf 11476967587)) (lf 1843401) (lf 3260711) (lf 113260301500446))) (node (node (node (lf 1812062219) (lf 14630469684) (lf 1812062219) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 6125057704176870785044) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6107619407) (lf 3383707)) (node (node (lf 118209782210711) (lf 138552290541646) (lf 118209782210711) (lf 118209782210711)) (node (lf 103366643761306) (lf 8117414153830718210074) (lf 103366643761306) (lf 103366643761306)) (lf 8389501005) (lf 16912539772)) (node (node (lf 85837127663781805736280084) (lf 9372062999808240975958) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5973286981) (lf 1024123) (lf 16912449564)) (node (node (lf 8486322024707362447494) (lf 8117414146134136815628) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1761367) (lf 3424567) (lf 9150512888952648220702)))) (node (node (node (node (lf 1204363) (lf 95669054717996) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 7969669057857863204878) (lf 15637881001) (lf 15637881001)) (lf 1794139) (lf 3490133)) (node (node (lf 81604190059559036492267526) (lf 112162400469046) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959873587) (lf 8117540251321749930004) (lf 3959873587) (lf 3959873587)) (lf 827491) (lf 1008893186875850782)) (node (node (lf 12416393365) (lf 138553095848026) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 7010591498306157215776) (lf 1564735) (lf 1564735)) (lf 1958095) (lf 136348502523988)) (node (node (lf 2080563215) (lf 6936615359831718608908) (lf 2080563215) (lf 2080563215)) (lf 14698504387) (lf 8523817057) (lf 1144031961552699420))) (node (node (node (lf 122887) (lf 6863008546213539004462) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 7969786151448175050766) (lf 1417261) (lf 1417261)) (lf 68725718605853) (lf 3359079)) (node (node (lf 10805715087) (lf 113262180548666) (lf 10805715087) (lf 10805715087)) (node (lf 105015642742935) (lf 6936804516513626652694) (lf 105015642742935) (lf 105015642742935)) (lf 1908841) (lf 1089588)) (node (node (lf 120407194820747) (lf 1135019264605585484) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015642808479) (lf 7231952429390097743908) (lf 105015642808479) (lf 105015642808479)) (lf 13651140117477859147826) (lf 1134993975837704220)) (node (node (lf 855771350710796430) (lf 5903651734897633214476) (lf 855771350710796430) (lf 855771350710796430)) (lf 5302181903) (lf 3162391) (lf 100066161770526))) (node (node (node (lf 1253509) (lf 139649654702126) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 6789095454835348815892) (lf 34637904994319) (lf 34637904994319)) (lf 138553297944780) (lf 3252619)) (node (node (lf 46732801187861) (lf 123158993305676) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 7969714100451206758426) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 109412288176133264657432618) (lf 1106004)) (node (node (lf 51129237069837) (lf 9150621001731984375886) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026930679425286276) (lf 8117423179721670639676) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2089143) (lf 927843783054671900)) (node (node (lf 55528894275619) (lf 8117306059743079727116) (lf 55528894275619) (lf 55528894275619)) (lf 6107603027) (lf 3408175) (lf 123155906297886))) (node (node (node (lf 13624254603) (lf 16912449588) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 6936723450620822208532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6107553823) (lf 1105948)) (node (node (lf 7896026205551489900678) (lf 15033172052) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33539064504349) (lf 8117540254620284813338) (lf 33539064504349) (lf 33539064504349)) (lf 2072813) (lf 112159246417996)) (node (node (lf 18144022454287) (lf 9372063002007264231514) (lf 18144022454287) (lf 18144022454287)) (lf 14564270279) (lf 2072701) (lf 981896874993221660)) (node (node (lf 3825541159) (lf 8117459182130410602508) (lf 3825541159) (lf 3825541159)) (lf 47834326425623) (lf 3309881) (lf 1026907583170641950))))) (node (node (node (node (node (lf 155659) (lf 9298122870339612098590) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 6789068429939049660430) (lf 7046832169) (lf 7046832169)) (lf 66526963769431) (lf 3506491)) (node (node (lf 13624369291) (lf 125351037141044) (lf 13624369291) (lf 13624369291)) (node (lf 1369121227842846736) (lf 7010591491709087449108) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 8523472927) (lf 86870344499230)) (node (node (lf 3825410071) (lf 119861129461846) (lf 3825410071) (lf 3825410071)) (node (lf 33538661785629) (lf 6936714450018637217824) (lf 33538661785629) (lf 33538661785629)) (lf 15906676909) (lf 113258623828046)) (node (node (lf 2214846487) (lf 972862188551864346) (lf 2214846487) (lf 2214846487)) (lf 1777865) (lf 16980476124) (lf 963883575726948380))) (node (node (node (lf 1597603) (lf 112161729380396) (lf 1597603) (lf 1597603)) (node (lf 3959775267) (lf 6936669404126758780942) (lf 3959775267) (lf 3959775267)) (lf 120960977551514) (lf 3359067)) (node (node (lf 7600770206283894702214) (lf 123157516910646) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337364) (lf 7305604289999667413014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 107598678076773038304280612) (lf 1144001175697211422)) (node (node (lf 7969822190145161576596) (lf 138553498501216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705583) (lf 7969849211738563002400) (lf 69823216705583) (lf 69823216705583)) (lf 16040714415) (lf 1035945570965700694)) (node (node (lf 105014166282395) (lf 6493920523659648335884) (lf 105014166282395) (lf 105014166282395)) (lf 12249124504285601153036) (lf 3449251) (lf 1144050653250650140))) (node (node (node (lf 1237127) (lf 9150422825756193669166) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 8117414147233648443406) (lf 103915728511141) (lf 103915728511141)) (lf 68725987057693) (lf 3457387)) (node (node (lf 1187981) (lf 125356808634426) (lf 1187981) (lf 1187981)) (node (lf 11511025036863824265240) (lf 7305757412386998288406) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15638257833) (lf 12214902838)) (node (node (lf 981886983952621714) (lf 963883575726997582) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1144019321196298398) (lf 8560118003799113007142) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 8389566549) (lf 11677319196)) (node (node (lf 88521290481808) (lf 7969687071156861091852) (lf 88521290481808) (lf 88521290481808)) (lf 131405532684431) (lf 3326231) (lf 102265185058846))) (node (node (node (lf 1646737) (lf 12214255668) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 6125039689778361270292) (lf 97318524510351) (lf 97318524510351)) (lf 6510305311) (lf 3375485)) (node (node (lf 1237015) (lf 13825114190) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 6936768489915630878746) (lf 105016045559979) (lf 105016045559979)) (lf 1958059) (lf 15033475168)) (node (node (lf 33537319477261) (lf 1144034160575987796) (lf 33537319477261) (lf 33537319477261)) (node (lf 7896134315035445444742) (lf 8117459208518689669180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121032793) (lf 688156)) (node (node (lf 56628540203047) (lf 6936804511016068513804) (lf 56628540203047) (lf 56628540203047)) (lf 51133264076821) (lf 3375413) (lf 139648580960286)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371927861033094037534) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 5682272792713718054926) (lf 12416524455) (lf 12416524455)) (lf 136904298930391) (lf 3260743)) (node (node (lf 42334217805837) (lf 1144034160575987764) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702697) (lf 7010609506107596963860) (lf 11879702697) (lf 11879702697)) (lf 6510288929) (lf 10604306462)) (node (node (lf 5972959257) (lf 136353804124246) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021037) (lf 7969741125347505913888) (lf 139100906021037) (lf 139100906021037)) (lf 7449927759) (lf 1008919575154917454)) (node (node (lf 17044242358287) (lf 972878682836893752) (lf 17044242358287) (lf 17044242358287)) (lf 6107537483) (lf 139104060407996) (lf 117653516222492))) (node (node (node (lf 172037) (lf 125355869110316) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 6789122473134578204686) (lf 11611234443) (lf 11611234443)) (lf 53332555817045) (lf 3539291)) (node (node (lf 1140973581) (lf 139650191573046) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 6936696430122569564182) (lf 31339772698647) (lf 31339772698647)) (lf 1062977070777794724) (lf 11543830572)) (node (node (lf 32437539397643) (lf 138553901154406) (lf 32437539397643) (lf 32437539397643)) (node (lf 69823216672799) (lf 8117540257918819696672) (lf 69823216672799) (lf 69823216672799)) (lf 1941681) (lf 1144034161046044762)) (node (node (lf 87421577519247) (lf 7231790286609372577804) (lf 87421577519247) (lf 87421577519247)) (lf 13758980237) (lf 3178761) (lf 95668115193886))) (node (node (node (lf 79791760605869320014184452) (lf 11677630510) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 6789077440436839301140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 68725718491165) (lf 3482023)) (node (node (lf 1543675923) (lf 139650460008506) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297241) (lf 8117459187627968741398) (lf 136901614297241) (lf 136901614297241)) (lf 9150634525732254580904) (lf 963872583764852794)) (node (node (lf 18143888236557) (lf 9298122896727891165262) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8117414170323392626744) (lf 13624713411) (lf 13624713411)) (lf 7852433461) (lf 139646432870428)) (node (node (lf 123156108083344) (lf 6789122472035066576908) (lf 123156108083344) (lf 123156108083344)) (lf 1843407) (lf 3522845) (lf 9297996769550045495326))) (node (node (node (lf 7379454317793767374980) (lf 13825065012) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 7010483405318030360596) (lf 105015105904783) (lf 105015105904783)) (lf 8523620431) (lf 3473789)) (node (node (lf 84023517546404981246148614) (lf 125358150811726) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466222637226) (lf 7969822186842263846938) (lf 104466222637226) (lf 104466222637226)) (lf 8389501029) (lf 16644087928)) (node (node (lf 51129237020685) (lf 9371927891819419615318) (lf 51129237020685) (lf 51129237020685)) (lf 8486466157489704943750) (lf 16712016089) (lf 15301640220)) (node (node (lf 6715398561535624495238) (lf 7010609501709550452748) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 102762974726248130400632852) (lf 3522869) (lf 9371864810638310735902)))) (node (node (node (node (lf 1597573) (lf 9298275992726942973982) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 6789077437138304417806) (lf 15637749925) (lf 15637749925)) (lf 1008925627905540248) (lf 3375445)) (node (node (lf 918828891648401540) (lf 102266795671606) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 797232803100295312) (lf 8117423157731438084116) (lf 797232803100295312) (lf 797232803100295312)) (lf 15101304993) (lf 86870344761374)) (node (node (lf 12416393367) (lf 125358956118106) (lf 12416393367) (lf 12416393367)) (node (lf 138551150198956) (lf 7969786161343779700768) (lf 138551150198956) (lf 138551150198956)) (lf 7449731119) (lf 1144027563976278094)) (node (node (lf 2080595983) (lf 5460875833932270125068) (lf 2080595983) (lf 2080595983)) (lf 13893198019) (lf 17114710206) (lf 981902372551442460))) (node (node (node (lf 1220741) (lf 819750793317351470) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 8117288046444081840142) (lf 12550758563) (lf 12550758563)) (lf 51133398294557) (lf 3424613)) (node (node (lf 3288473613) (lf 9371981917422762115126) (lf 3288473613) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 8117288050842128351254) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13208364209916567371814) (lf 1144008872278605868)) (node (node (lf 102815008776339) (lf 139654889193596) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911243935) (lf 6936723459416915230756) (lf 105015911243935) (lf 105015911243935)) (lf 811091) (lf 1144040758115811430)) (node (node (lf 855771900802187414) (lf 6936651388628737638412) (lf 855771900802187414) (lf 855771900802187414)) (lf 8707854107422429315212) (lf 3162383) (lf 10603626526))) (node (node (node (lf 1384583) (lf 126455514972206) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 8117243013746342936596) (lf 1433647) (lf 1433647)) (lf 139103322218701) (lf 3473779)) (node (node (lf 10403094675) (lf 13690896460) (lf 10403094675) (lf 10403094675)) (node (lf 1116994424628641944) (lf 6789122479731647971354) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 811083) (lf 13825515598)) (node (node (lf 33537051025429) (lf 9371927887421373104206) (lf 33537051025429) (lf 33537051025429)) (node (lf 55531042086981) (lf 8117450199120411656248) (lf 55531042086981) (lf 55531042086981)) (lf 2039991) (lf 1116992771199516700)) (node (node (lf 11476983971) (lf 8117288045344570212364) (lf 11476983971) (lf 11476983971)) (lf 1843345) (lf 3375405) (lf 10603888670))) (node (node (node (lf 9597722763) (lf 15033172020) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 6936714443421567451156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8523571287) (lf 86870344318983)) (node (node (lf 6715326495144419672198) (lf 139651802185806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104466155389082) (lf 8117423161029972967450) (lf 104466155389082) (lf 104466155389082)) (lf 8389500973) (lf 17046741118)) (node (node (lf 85837127663780156267462668) (lf 9371954915616207143002) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7047159881) (lf 1040507) (lf 17046683676)) (node (node (lf 8486322024707295297670) (lf 8117423153333391573004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5973401671) (lf 3473719) (lf 9298086841542593069086)))) (node (node (node (node (lf 1335435) (lf 11543150636) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8117243010447808053262) (lf 1400875) (lf 1400875)) (lf 104576584816600607743361050) (lf 3539285)) (node (node (lf 81605370651179753903570950) (lf 113261912113206) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538930286629) (lf 5903651740395191353366) (lf 33538930286629) (lf 33538930286629)) (lf 843875) (lf 1008893187010068510)) (node (node (lf 14563877013) (lf 139652607492186) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 7969822190140798730272) (lf 34638576148527) (lf 34638576148527)) (lf 1958063) (lf 139646903238740)) (node (node (lf 4228112407) (lf 8117206980551277395980) (lf 4228112407) (lf 4228112407)) (lf 14698504331) (lf 8389599329) (lf 1135026961187029020))) (node (node (node (lf 188423) (lf 100067235512366) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 6936804512115580141582) (lf 26941055082509) (lf 26941055082509)) (lf 53332555767885) (lf 3408231)) (node (node (lf 11879456911) (lf 12482936890) (lf 11879456911) (lf 11879456911)) (node (lf 12819292311) (lf 7010591492808599076886) (lf 12819292311) (lf 12819292311)) (lf 66527500755045) (lf 113258623778868)) (node (node (lf 120409073901723) (lf 9371909871923351961676) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833775) (lf 7010609514903689986084) (lf 140200551833775) (lf 140200551833775)) (lf 8389599349) (lf 1144001175226662940)) (node (node (lf 53328528793629) (lf 6125012663782550487052) (lf 53328528793629) (lf 53328528793629)) (lf 13893197967) (lf 3211543) (lf 7896026205547059920926))) (node (node (node (lf 1384581) (lf 9150512897748741242926) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 6936669407425293664276) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 138553499295948) (lf 3449251)) (node (node (lf 83572884127876) (lf 126457528238156) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550665754) (lf 8117288053041151606810) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1958125) (lf 14362386518)) (node (node (lf 51131384569883) (lf 9372062995410194464846) (lf 51131384569883) (lf 51131384569883)) (node (lf 1026932878448541828) (lf 8560145037491505184828) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1892567) (lf 963872580610506780)) (node (node (lf 55528894341157) (lf 6936723446222775697420) (lf 55528894341157) (lf 55528894341157)) (lf 5704933443) (lf 3457327) (lf 125354929586206))) (node (node (node (lf 10403045515) (lf 17046683700) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 7010510426915794632724) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8523571231) (lf 113258623778844)) (node (node (lf 7896026205551422750854) (lf 15435874388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 68723570860085) (lf 8560280126788628873242) (lf 68723570860085) (lf 68723570860085)) (lf 1941709) (lf 963882479369502796)) (node (node (lf 34636831121435) (lf 9372081016405773746266) (lf 34636831121435) (lf 34636831121435)) (lf 15638012103) (lf 8389500989) (lf 1026932871938015260)) (node (node (lf 3288670245) (lf 8117540246923703418892) (lf 3288670245) (lf 3288670245)) (lf 5839052823) (lf 3359035) (lf 1116979577060229150))))) (node (node (node (node (node (lf 286731) (lf 9371909846634584522782) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 6936642382528994508814) (lf 7046897705) (lf 7046897705)) (lf 66526963769429) (lf 3522875)) (node (node (lf 1155085) (lf 139646433132596) (lf 1155085) (lf 1155085)) (node (lf 1369121227708629008) (lf 7231952420594004721684) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 1843297) (lf 837756401035460638)) (node (node (lf 5972893719) (lf 123159664394326) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810925) (lf 8117306070738196004896) (lf 68723570810925) (lf 68723570810925)) (lf 16980484301) (lf 963883578881130574)) (node (node (lf 34636831121423) (lf 972865487086747680) (lf 34636831121423) (lf 34636831121423)) (lf 1908937) (lf 16980476092) (lf 981897974504865820))) (node (node (node (lf 7158066364012550996100) (lf 117659287601196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 7010456380421731205134) (lf 11745468587) (lf 11745468587)) (lf 120960977551514) (lf 3440987)) (node (node (lf 7600842263877932630150) (lf 126456051843126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 8117261029244364079126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 107598678076771388835266596) (lf 1144001175831429150)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 8117423164328507850784) (lf 69823216705567) (lf 69823216705567)) (lf 1958121) (lf 1144031962022789206)) (node (node (lf 88521357582479) (lf 6789068428839538032652) (lf 88521357582479) (lf 88521357582479)) (lf 100344827939107644646129676) (lf 3482023) (lf 94568603549726))) (node (node (node (lf 1368199) (lf 9371783754641110941742) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 8117423154432903200782) (lf 103915728511117) (lf 103915728511117)) (lf 68725718556749) (lf 3506539)) (node (node (lf 11879587985) (lf 126456320278586) (lf 11879587985) (lf 11879587985)) (node (lf 11511308765289750364184) (lf 7969840199041750106134) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 16712016101) (lf 1116992772206690358)) (node (node (lf 981886983952621706) (lf 1144027563506171982) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1144019321196232862) (lf 8117396151526836600880) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 8389566517) (lf 102258474123292)) (node (node (lf 123156108132504) (lf 8117261023746805940236) (lf 123156108132504) (lf 123156108132504)) (lf 1071970524325265550) (lf 3162395) (lf 7600896314765679738910))) (node (node (node (lf 1384601) (lf 1144014369366392884) (lf 1384601) (lf 1384601)) (node (lf 105015240155279) (lf 6493974571253223391252) (lf 105015240155279) (lf 105015240155279)) (lf 6510272591) (lf 3391869)) (node (node (lf 47832447049751) (lf 117661569302606) (lf 47832447049751) (lf 47832447049751)) (node (lf 105016045559963) (lf 8117360110635189665818) (lf 105016045559963) (lf 105016045559963)) (lf 1663147) (lf 15033491552)) (node (node (lf 51129505521677) (lf 1144037459110920276) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486430125394151096454) (lf 8117540273311982485564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121032761) (lf 14362001436)) (node (node (lf 88858040197222780681601030) (lf 7010591487311040937996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 48933972254741) (lf 3424565) (lf 918821191039942686)))) (node (node (node (node (lf 1138821) (lf 9371954882630858309662) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 5903633721598635327502) (lf 15637749927) (lf 15637749927)) (lf 123709622509721) (lf 3440973)) (node (node (lf 774698310208405636) (lf 1144037459110920244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702673) (lf 7231970434992514236436) (lf 11879702673) (lf 11879702673)) (lf 794657) (lf 918821194328277022)) (node (node (lf 5973155865) (lf 138552827412566) (lf 5973155865) (lf 5973155865)) (node (lf 12685099180) (lf 8117315077937450762272) (lf 12685099180) (lf 12685099180)) (lf 7449927727) (lf 1026933973664432206)) (node (node (lf 34636696870935) (lf 990893079735795768) (lf 34636696870935) (lf 34636696870935)) (lf 6107553867) (lf 2089087) (lf 119852807913500))) (node (node (node (lf 303109) (lf 136350985551916) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 6936696425724523053070) (lf 11745452195) (lf 11745452195)) (lf 53332555816989) (lf 3318163)) (node (node (lf 2214731791) (lf 9150512902146787754038) (lf 2214731791) (lf 2214731791)) (node (lf 34638307581975) (lf 7010483406417541988374) (lf 34638307581975) (lf 34638307581975)) (lf 129757741613220) (lf 927836090164428844)) (node (node (lf 50031738724379) (lf 139653412798566) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216607263) (lf 8560280130087163756576) (lf 69823216607263) (lf 69823216607263)) (lf 1908913) (lf 1026943869269082208)) (node (node (lf 105014032031895) (lf 7969660049559096819724) (lf 105014032031895) (lf 105014032031895)) (lf 14832738501) (lf 3227913) (lf 783713202218582046))) (node (node (node (lf 1106053) (lf 117659421818926) (lf 1106053) (lf 1106053)) (node (lf 8707655931444491223180) (lf 6936651393026784149524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123709890977997) (lf 3359091)) (node (node (lf 1812111379) (lf 9150503897146556252218) (lf 1812111379) (lf 1812111379)) (node (lf 101717040758936) (lf 8117540252421261557782) (lf 101717040758936) (lf 101717040758936)) (lf 893027) (lf 1116994971229945914)) (node (node (lf 33537319477275) (lf 9371909873022863589454) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624729795) (lf 7231979461982978293816) (lf 13624729795) (lf 13624729795)) (lf 2089209) (lf 12214255644)) (node (node (lf 2617548835) (lf 6936696424625011425292) (lf 2617548835) (lf 2617548835)) (lf 1695889) (lf 3178785) (lf 9371783745845017919518))) (node (node (node (lf 1006739467) (lf 688180) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 7969714097152671875092) (lf 105015105872015) (lf 105015105872015)) (lf 6510207007) (lf 3506557)) (node (node (lf 118208171548823) (lf 126457662455886) (lf 118208171548823) (lf 118208171548823)) (node (lf 104466222637210) (lf 8117396139432208695322) (lf 104466222637210) (lf 104466222637210)) (lf 7315693645) (lf 16644104312)) (node (node (lf 51131384569877) (lf 9371972927815693402198) (lf 51131384569877) (lf 51131384569877)) (lf 1646665) (lf 16712016057) (lf 15435874332)) (node (node (lf 8486285992611741450374) (lf 7231970430594467725324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 102762974726246480931749908) (lf 3359031) (lf 8043708244528061857822)))) (node (node (node (node (lf 1138823) (lf 9372062969021915398174) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 6936651389728249266190) (lf 12416589993) (lf 12416589993)) (lf 1117015867454570648) (lf 3424597)) (node (node (lf 1171471) (lf 9150422830154240180278) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 8117450179329202356244) (lf 3691421747) (lf 3691421747)) (lf 15101272225) (lf 963857190736281630)) (node (node (lf 14563877015) (lf 126458467762266) (lf 14563877015) (lf 14563877015)) (node (lf 138551150198956) (lf 8117360113933724549152) (lf 138551150198956) (lf 138551150198956)) (lf 1958119) (lf 117656670355540)) (node (node (lf 4228112411) (lf 5903597691702104670220) (lf 4228112411) (lf 4228112411)) (lf 14698537163) (lf 8523849849) (lf 1117010363385823260))) (node (node (node (lf 1351813) (lf 11677368366) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 8560009904213916385294) (lf 12550758539) (lf 12550758539)) (lf 68725718605901) (lf 3457381)) (node (node (lf 3288604689) (lf 9372062982216054931510) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 8560009908611962896406) (lf 105015777091751) (lf 105015777091751)) (lf 13208364209366475784230) (lf 11677319173)) (node (node (lf 120407194820755) (lf 9371873843126332932172) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866543) (lf 7010510435711887654948) (lf 140200551866543) (lf 140200551866543)) (lf 811059) (lf 1144052852743716988)) (node (node (lf 855771900802187406) (lf 7010438364923710062604) (lf 855771900802187406) (lf 855771900802187406)) (lf 1695823) (lf 3244303) (lf 1144001175226843166))) (node (node (node (lf 1646727) (lf 136351119769646) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 5903651739295679725588) (lf 34637904994343) (lf 34637904994343)) (lf 123160135155916) (lf 3506547)) (node (node (lf 10403111059) (lf 117661435084876) (lf 10403111059) (lf 10403111059)) (node (lf 136351858360472) (lf 6936696432321592819738) (lf 136351858360472) (lf 136351858360472)) (lf 811051) (lf 13825531982)) (node (node (lf 51129237069845) (lf 9371954909019137376334) (lf 51129237069845) (lf 51129237069845)) (node (lf 125907840311491) (lf 8117540271112959230008) (lf 125907840311491) (lf 125907840311491)) (lf 2089191) (lf 1144014369366392860)) (node (node (lf 93469629776035) (lf 6125057699778824273932) (lf 93469629776035) (lf 93469629776035)) (lf 1008919579920498832) (lf 3440941) (lf 117658348077086))) (node (node (node (lf 10403029131) (lf 15435874356) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 7010501419716539875348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6107619359) (lf 86870344319004)) (node (node (lf 7895918115861830975622) (lf 14362001492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 8117450182627737239578) (lf 1548349) (lf 1548349)) (lf 7315497005) (lf 17046757502)) (node (node (lf 1302559) (lf 9371972930014716657754) (lf 1302559) (lf 1302559)) (lf 13490512069) (lf 1007707) (lf 927853678659469340)) (node (node (lf 2751782949) (lf 7305793435686459179020) (lf 2751782949) (lf 2751782949)) (lf 5973401623) (lf 3178809) (lf 9371873817837565493278)))) (node (node (node (node (lf 1597579) (lf 100067101294636) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 8559964868217642598414) (lf 3154485291) (lf 3154485291)) (lf 121510733373595) (lf 3178841)) (node (node (lf 96217938927759) (lf 12214501430) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538930286613) (lf 6789095455934860443670) (lf 33538930286613) (lf 33538930286613)) (lf 1876069) (lf 1026907585385365534)) (node (node (lf 12416458905) (lf 125359358771296) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148511) (lf 8117396142730743578656) (lf 34638576148511) (lf 34638576148511)) (lf 16040911023) (lf 981902375437156438)) (node (node (lf 4228112399) (lf 5682263784414951669772) (lf 4228112399) (lf 4228112399)) (lf 8043708269824413548682) (lf 3162371) (lf 1144034160575987740))) (node (node (node (lf 319495) (lf 9150404811357684154414) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 7010591488410552565774) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 68725987057749) (lf 3457383)) (node (node (lf 1187983) (lf 117660227125306) (lf 1187983) (lf 1187983)) (node (lf 855785096552431766) (lf 7969822184643240591382) (lf 855785096552431766) (lf 855785096552431766)) (lf 15638257893) (lf 117656670355508)) (node (node (lf 120409073868947) (lf 9298140910026889052236) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551768223) (lf 7231979450987862016036) (lf 140200551768223) (lf 140200551768223)) (lf 8121131093) (lf 94561490010140)) (node (node (lf 10625756950164750401552) (lf 6493947545257412608012) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 13893165199) (lf 3227927) (lf 9150404802561591132190))) (node (node (node (lf 1646725) (lf 9371873826633658515502) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122137102) (lf 7969687075554907602964) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510305367) (lf 3539321)) (node (node (lf 83572884127876) (lf 136353133035596) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 6125057707475405668378) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1941707) (lf 14362402902)) (node (node (lf 18143888187405) (lf 9372081009808703979598) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878649892996) (lf 7969876248729490063420) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1892535) (lf 1144016568389681180)) (node (node (lf 774711505958748292) (lf 8117315066942334484492) (lf 774711505958748292) (lf 774711505958748292)) (lf 5704933395) (lf 3178801) (lf 126454441230366))) (node (node (node (lf 11476787339) (lf 1144026463994478644) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 6936768486617095995412) (lf 1450033) (lf 1450033)) (lf 8523538511) (lf 123154228576284)) (node (node (lf 1253401) (lf 16643981396) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 6125057710773940551712) (lf 33539064438813) (lf 33539064438813)) (lf 1941677) (lf 1008918475643289676)) (node (node (lf 2214846491) (lf 9371981942711529554020) (lf 2214846491) (lf 2214846491)) (lf 1646789) (lf 8389369917) (lf 1135019264605519900)) (node (node (lf 3825541157) (lf 5534689832924518449166) (lf 3825541157) (lf 3825541157)) (lf 118761685827734) (lf 3391803) (lf 1134993975838146590))))) (node (node (node (node (node (lf 548875) (lf 8265123216608507674654) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 7010429358823966933006) (lf 11342766245) (lf 11342766245)) (lf 103972048137830297584074776) (lf 3350935)) (node (node (lf 42333143932939) (lf 1008923970718318644) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524526737) (lf 7969822183543728963604) (lf 97318524526737) (lf 97318524526737)) (lf 794717) (lf 10604290078)) (node (node (lf 2214797333) (lf 125358687682646) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810909) (lf 6494001599448057430048) (lf 68723570810909) (lf 68723570810909)) (lf 16980484269) (lf 963883579015348302)) (node (node (lf 2214846479) (lf 855785090914435128) (lf 2214846479) (lf 2214846479)) (lf 1663051) (lf 16980345020) (lf 1026933971449659420))) (node (node (node (lf 1089541) (lf 119858310889516) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 8117261024846317568014) (lf 11611234467) (lf 11611234467)) (lf 14698496154) (lf 3473755)) (node (node (lf 7600842271574581174406) (lf 136351656640566) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1499191) (lf 6493974572352735019030) (lf 1499191) (lf 1499191)) (lf 129757943210180) (lf 94566925893676)) (node (node (lf 32437673631771) (lf 139653278580836) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307647519) (lf 8117450185926272122912) (lf 34638307647519) (lf 34638307647519)) (lf 1958065) (lf 1008926172224684122)) (node (node (lf 105014166282391) (lf 6936642381429482881036) (lf 105014166282391) (lf 105014166282391)) (lf 12249124504285601103884) (lf 3514795) (lf 6715398556030482104350))) (node (node (node (lf 1630343) (lf 112161863598126) (lf 1630343) (lf 1630343)) (node (lf 130304812916909) (lf 8117450176030667472910) (lf 130304812916909) (lf 130304812916909)) (lf 51132995575837) (lf 3539307)) (node (node (lf 1319057) (lf 136351925076026) (lf 1319057) (lf 1319057)) (node (lf 11511308765289750265880) (lf 8117414151631694954518) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16712016073) (lf 12483338298)) (node (node (lf 981886983751221386) (lf 8043744299713359953998) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1144019320927797406) (lf 8117414165925346115632) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 7852564565) (lf 426012)) (node (node (lf 123156108132496) (lf 6125039685380314759180) (lf 123156108132496) (lf 123156108132496)) (lf 15101190349) (lf 3375389) (lf 7896044219945569435678))) (node (node (node (lf 1646745) (lf 12482723892) (lf 1646745) (lf 1646745)) (node (lf 131404458762415) (lf 6789122476433113088020) (lf 131404458762415) (lf 131404458762415)) (lf 8523620439) (lf 3416479)) (node (node (lf 84022336846697872777953286) (lf 119860592590926) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399583387) (lf 6936804518712649908250) (lf 103916399583387) (lf 103916399583387)) (lf 130857723052202) (lf 15301910628)) (node (node (lf 51131384602653) (lf 1144050653250650196) (lf 51131384602653) (lf 51131384602653)) (node (lf 8486466154191170060422) (lf 8117450202418946539582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8120901689) (lf 14630469660)) (node (node (lf 88859811120685952419553286) (lf 7969822179145682452492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 51132995510293) (lf 3473717) (lf 9150503881753393463326)))) (node (node (node (node (lf 1204357) (lf 9371972897029367824414) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 6124994650483552600078) (lf 11879653541) (lf 11879653541)) (lf 136904298930329) (lf 3457357)) (node (node (lf 918813498284261508) (lf 1144040757645852724) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686313) (lf 7969840197942238478356) (lf 11879686313) (lf 11879686313)) (lf 15101305049) (lf 927828393583034398)) (node (node (lf 10268893333) (lf 139652339056726) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198956) (lf 6789194540624220913696) (lf 138551150198956) (lf 138551150198956)) (lf 8523735119) (lf 1117005966346223694)) (node (node (lf 2080595991) (lf 990893081346408504) (lf 2080595991) (lf 2080595991)) (lf 13893214411) (lf 1040447) (lf 138546787287068))) (node (node (node (lf 565253) (lf 138550008840236) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 7010483402019495477262) (lf 12550791339) (lf 12550791339)) (lf 51133398294605) (lf 3514795)) (node (node (lf 3288473615) (lf 9150548930943806783542) (lf 3288473615) (lf 3288473615)) (node (lf 11437260579666835947558) (lf 7305631311597431685142) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1892455) (lf 963864887183458348)) (node (node (lf 50031738740763) (lf 138555109113976) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309487) (lf 6494001601647080685604) (lf 105015911309487) (lf 105015911309487)) (lf 130857723297968) (lf 1144037459580928096)) (node (node (lf 105014032031887) (lf 8117234002149041668108) (lf 105014032031887) (lf 105014032031887)) (lf 14832738445) (lf 3260681) (lf 9150368773764572102686))) (node (node (node (lf 1187975) (lf 119858445107246) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 7305586274501646270484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 139103322218715) (lf 3391859)) (node (node (lf 1812127763) (lf 9372062984415078187066) (lf 1812127763) (lf 1812127763)) (node (lf 136351858475176) (lf 6125039693076896153626) (lf 136351858475176) (lf 136351858475176)) (lf 893003) (lf 1144016568860000314)) (node (node (lf 51129505521691) (lf 8265123242996786741326) (lf 51129505521691) (lf 51129505521691)) (node (lf 111063963566275) (lf 8117423177522647384120) (lf 111063963566275) (lf 111063963566275)) (lf 2040039) (lf 927841584031383580)) (node (node (lf 11208532131) (lf 7010483400919983849484) (lf 11208532131) (lf 11208532131)) (lf 1843405) (lf 3227943) (lf 112160789856286))) (node (node (node (lf 1812045835) (lf 14362001460) (lf 1812045835) (lf 1812045835)) (node (lf 131404458745999) (lf 8117288049742616723476) (lf 131404458745999) (lf 131404458745999)) (lf 8523620383) (lf 3539325)) (node (node (lf 118208171532435) (lf 136353267253326) (lf 118208171532435) (lf 118208171532435)) (node (lf 855787295844155546) (lf 7010609509406131847194) (lf 855787295844155546) (lf 855787295844155546)) (lf 7315693613) (lf 16912523388)) (node (node (lf 51131384569869) (lf 9150621006130030886998) (lf 51131384569869) (lf 51131384569869)) (lf 5973286983) (lf 136904768684216) (lf 16643981340)) (node (node (lf 8486322021408760414342) (lf 7969840193544191967244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 102762974726248130400518164) (lf 3408183) (lf 8265069173412979130398)))) (node (node (node (node (lf 1204359) (lf 9372080983420424912926) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 7010438366023221690382) (lf 15637815465) (lf 15637815465)) (lf 1117015867454455960) (lf 3473749)) (node (node (lf 43433863667727) (lf 9371783759039157452854) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959857203) (lf 8117459186528457113620) (lf 3959857203) (lf 3959857203)) (lf 123709823844512) (lf 981871589245796382)) (node (node (lf 10805780629) (lf 136354072559706) (lf 10805780629) (lf 10805780629)) (node (lf 16912982188) (lf 6936804522011184791584) (lf 16912982188) (lf 16912982188)) (lf 2089199) (lf 123154228576340)) (node (node (lf 34636696838159) (lf 6493893502061884063756) (lf 34636696838159) (lf 34636696838159)) (lf 13893197963) (lf 8523849825) (lf 1135024762163740700))) (node (node (node (lf 1613957) (lf 1144009971319865390) (lf 1613957) (lf 1613957)) (node (lf 6862972516324592599178) (lf 6789149494732342476814) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 51133398229021) (lf 3506533)) (node (node (lf 9731956877) (lf 112162668904506) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091735) (lf 7305658333195195957270) (lf 105015777091735) (lf 105015777091735)) (lf 128108608413863) (lf 11678031918)) (node (node (lf 102815008776331) (lf 981896874993287244) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866527) (lf 7010591500505180471332) (lf 140200551866527) (lf 140200551866527)) (lf 679987) (lf 10603446300)) (node (node (lf 855771900802154638) (lf 8117243009348296425484) (lf 855771900802154638) (lf 855771900802154638)) (lf 43435743043599) (lf 3260687) (lf 6863008537417445982238))) (node (node (node (lf 1187973) (lf 138550143057966) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 6125012668180596998164) (lf 26941189316623) (lf 26941189316623)) (lf 138553499295962) (lf 3539315)) (node (node (lf 1220629) (lf 119860458373196) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 7010483408616565243930) (lf 1531963) (lf 1531963)) (lf 614443) (lf 1089620)) (node (node (lf 33537051025421) (lf 9371972923417646891086) (lf 33537051025421) (lf 33537051025421)) (node (lf 918844288368394372) (lf 8560280143281303289912) (lf 918844288368394372) (lf 918844288368394372)) (lf 2089175) (lf 12482723868)) (node (node (lf 1351717) (lf 6936714439023520940044) (lf 1351717) (lf 1351717)) (lf 5839167571) (lf 3457325) (lf 119857371365406))) (node (node (node (lf 11476770955) (lf 16643981364) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 8117306064141126238228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 8523571279) (lf 1089564)) (node (node (lf 7896026202252887867526) (lf 14630469716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064504365) (lf 8117459189826991996954) (lf 33539064504365) (lf 33539064504365)) (lf 1941733) (lf 927853682350473292)) (node (node (lf 18144022454295) (lf 9371981937213971415130) (lf 18144022454295) (lf 18144022454295)) (lf 1646791) (lf 1007675) (lf 112155823800348)) (node (node (lf 3288670247) (lf 8117450174931155845132) (lf 3288670247) (lf 3288670247)) (lf 48934106488855) (lf 3227961) (lf 963857187447930910)))) (node (node (node (node (lf 1335443) (lf 9371765739143089799212) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 5903651735997144842254) (lf 3959791659) (lf 3959791659)) (lf 14765744330) (lf 3277145)) (node (node (lf 113811198828687) (lf 117659958689846) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638464533) (lf 6936669408524805292054) (lf 31339638464533) (lf 31339638464533)) (lf 57731139018789) (lf 1116979578067157022)) (node (node (lf 14563942553) (lf 126458870415456) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 7010609512704666730528) (lf 69823216705591) (lf 69823216705591)) (lf 17114718415) (lf 1008923973201428566)) (node (node (lf 88521357615255) (lf 5903624713299868942348) (lf 88521357615255) (lf 88521357615255)) (lf 1679437) (lf 3195139) (lf 1144039658134208540))) (node (node (node (lf 581639) (lf 9371765740242601426990) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 8117396132835138928654) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53332555767837) (lf 3359083)) (node (node (lf 10805715085) (lf 119859250413626) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 8117396137233185439766) (lf 1515577) (lf 1515577)) (lf 16712016103) (lf 123154228576308)) (node (node (lf 837756402512576650) (lf 9371927886321861476428) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 860289795624386718) (lf 7010591501604692099110) (lf 860289795624386718) (lf 860289795624386718)) (lf 8121131061) (lf 837764092583575580)) (node (node (lf 123705863954585) (lf 6789095450437302304780) (lf 123705863954585) (lf 123705863954585)) (lf 16040714383) (lf 3277079) (lf 9297978755151535980574))) (node (node (node (lf 1253521) (lf 9150548926545760272430) (lf 1253521) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 8117261028144852451348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 6510305359) (lf 3187075)) (node (node (lf 10000416900) (lf 138552156323916) (lf 10000416900) (lf 10000416900)) (node (lf 94905178115550791936065562) (lf 8117306067439661121562) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1941675) (lf 14630469637)) (node (node (lf 33537319477269) (lf 1144031961552699476) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687948871) (lf 8117450201319434911804) (lf 56630687948871) (lf 56630687948871)) (lf 1761463) (lf 13690830876)) (node (node (lf 1026915284114751620) (lf 6936768482219049484300) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6107619411) (lf 3244337) (lf 136350046027806))) (node (node (node (lf 13624270987) (lf 963883575726948404) (lf 13624270987) (lf 13624270987)) (node (lf 1369121227842879528) (lf 8117360107336654782484) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 5839118367) (lf 139646903238684)) (node (node (lf 1677910037) (lf 16912449620) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860077) (lf 6493992592248802672672) (lf 68723570860077) (lf 68723570860077)) (lf 16980484325) (lf 1117004866834595916)) (node (node (lf 18144022421519) (lf 972858890016981012) (lf 18144022421519) (lf 18144022421519)) (lf 14564270277) (lf 114852565098911132447113276) (lf 1144026463994478620)) (node (node (lf 7046766629) (lf 5903624714399380570126) (lf 7046766629) (lf 7046766629)) (lf 53332287348821) (lf 3440955) (lf 1144001175227105310))))))
set_option maxRecDepth 524288 in
private def p18461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e5a3c7c047171910560218414896f083425b40db8066036a0f5c04503d507b602281ec83df01140f741f3808a07ca1b3c04706cd0dae023836a86cb011c1b24363808e0d8a1b4c04706d107c602281f08efb11445b8409180620242047c031011d037e01980de814b010405240a9808202a22eac0330ba903d602180f481ef010c07b40fb808603ea07cc04301f1029e02080a68143010405040a38082028a049c0310125037601980dc81e7010c07941dd806a07720efc03503bd0d5e01b835686b700dc1ad4359806e0d621aec03706b9175e02085d68db713dc5f1463d89fa2f9a2cec59d001517ee050807d00ff01fc27345d7817a0eec2eb45f1844a02f406182750bb72e14126434d869a0d922ebc07f0145174e020804504e90b2e165847d0906200a165c7f30902252a164c2cb0591127e593849f160917364f98a9302ba2c922e2c11f03950c3e187877d127210cc49e44b5829205744e242c9859201aa259c9cf14d605ac59244a3802a005c0a0430f861e111c21b8960861f1e3c217879a84bb2a5457a815113ed08f62cb8698837b126c28681e30965013635c804d17ce146c3778571006e2f8c0198031006a151437386a909d60c140ed81bd061e1b1c53989d7052e087c11e86710bf60b7c0a88676847b126431885d3094608f425c827d0a5d06f6567804d17ce1bbc3548305006e2f8c37381db037a0c5c01a858f167506f602683330d0e154424086da8263192c2eb40e38db611cc370404d809a1ae2037c5190a5d0136377803717c6154c2a78acf01c601bc37381bd0d861adc37481e30652013402d801103d604c20dec031006a0bd418286a904520942098c4eb09321ba435b8545006a04c453186a8826314442b8805900ae00c401a8229049a09f40e5867717de15fc335864b0bb618f412e84b507720f2c36940e38b1a016402d82cd009a00440f58033006a0d0435b86c70d861ba419181e301c501be02c805b059a013400881eb006600d437386b70d861ba419481e300de038e59f8a7b053e2cd2037c6c30d6e1ba40f1829509d60b5c2c6804d00b600440f5854500ae00cc0188035068e05d407182930d520c140ed8b2f14e22bf44ea8b330b2e02d4083815d05ca06f456e85cd00de03342e2813081c70ca42888571006200d4114824d04a209f417a82e50cee2fbc2bf866b0cd2192c32d85db0be20974159809501c606c25f7cbef08861b8a5b5c22116d52b3e2a686f294c7076c18b8b32938f2b3c4e3815114c52fce12084e697e314542974bef88960f3c3684bed97d627340a88ad497d705240ae89c097d315dc110831b05b12f9e0188035051208941264be586220942306c60d0a712d0e131826505e52d0602b805b05252cc601a803716622d0c24f8b4097c7131425346358c9618d25f0c32b112516b632c85ad00952f7e3d583230f8518ce319865b0cd12f3e089806a8c3b18742dcc65f0b71199e08e8bce8c9f199c327853897bb2f7441082fb10352f7617f830510cd2f6e06580e897b32494488847312092f5e08a80f28bef17dc2ef4bd587a601aa5e9c65b0be1194632d86510a7116ce32f85b297a32f043004bcf818a01aa5e6c0c700d52f2e30983ea828b2db42f74121824201aa0a1c1450032050a5e4c289178f146c13b46058c0a182431545378aee04b421b8536978b18243024bc38be62f06325863c973f15dc18f8b9e977f15dc14c831d05b12ef65bc86629743126c5d044b186be12c25ddc4f90b092ee622084f50bb12ede04583530749171632f85c48b5f16bc02545f78cb217da2fcc62d0bf12ed619a85928c87190c26c4bb389fa0e541cb4665889e161a2d0c5a10cc92ec611784e6975f08bc19a82ea8c4719c43114bad8a2e164a5d5c5191729105606a80fa88231044033841497530cdc2c94ba78276109a5d2c4fd062d07a60f4827a872f14642734393872e0e4c012463f893612d22d4c5a90c7e1362314c57f09b2198c338863e8b4f169c3144ba3810604f41cc80248c1f00840a045fd8c96183a2ecc38901160e8a2d2c50917290ede2818b9484bf126c2fe86010b4216942ec863b0c86097c25a83b709b10b3e16784d897430d7c25a4b9f85320b625cec22105320b825cdc6230ce2198a5ccc64b0bb52e5e02281eb0a3a2e122d7c6490b5d2e361a4836484630adc166408d8a36024c04684fb00f208c427340e18066038225bc4b706f62e325cac22909cd07ee0fb81fb15f92e360228b8c97270114105806a81b7034c06d4b91844a14245c7c39109cd2e360f7802306cd2e2e08e81c29713011c1bd806a970f00c40464b85840e01140e781ee9707011410481f08a6f0b7c29b841a8b47076c18185a2970313fc2c24b7f870a01aa5bec5430ae60f5c266c4cd0afe198c2d485fb0c9a0b6426a8538899b1334268853905b21836328865b0bfd175606880de8b47111c1a985470116126425286330b461754306823f09ae0e92322c61109b2169c32241398a460f1209ac135027200925bdc2d1084e0e641b24b798ce217ea11fc4f5047d190624c854909de19025bbc499087613b41a983ef053e12925bac1b304ca06c25b9c39108492dc6282858896df0e5420f4b6d8cce17f211fc08b047d2dae14b82d88c83076c25242d1872a109a167c6670c81071e1688065059d07160e2805f038d) (ReplayFast.packedGroup 6 0x32fe10f831f05b132f60ae8a8098130a2460443ad897a0eb42534cbb8c0a0b7a090c215024132e610781dc996f193c2f782ae996b030c04945ad87ee033c0754205840a04342d64cb389c613941e24cb1818e072a650c0c319412dfe24a8b7e86970d2c1ab4b7f818e171210bc21716fd32be041808109cd2f3627d84e6827b04f401242b382222f320a2c2990566051416c426384c602ec2f84bb5888a2ed21d0c389074132b61bb836484f3045c0e1427184f2138c1384cab865a025c503461f81722752212c01d004204fc21240bf817e0ade03a8b8681e7044c15b80f28b5f16bc30f8406993b32740734ca980ca01840e54ca780ca01840e141cd839a0792652c3ab011d328e1bb83bd06c531060618c4099430ebc6234c9f817e023a1a4c34906ea0d5a10cc21900d532762fc85c098ff131463ac4f70a5d303603980b7011d2e2661f833319211a961098b888d471a94351806a926f147c2c9400f801e005c035478d801a00540354779830631fa03bc07700f2139a3bbc20718e910d60d78b2e8787045460643c1816e2e1a1ddc3bb077e139a187c30f07820f0c22484450ef10f0e1e0878d089624da1e0c439086210d43bb426987820f0c273426384c609a42734c9b87ee03a260cc02d020a00ec1b98c18929703544a54c99803a029208dc11b01b9325e00d80a096ff03245bf4c95805e0dc42d746498c9226740a689a684a300d4018825099270054027808e992301cc0524c8f8b7e03a2646c06100be0b52645c111034e070a644c11701c1321e16d860382e217243014c8581a6037a2d9c5b30131320e5bc85e2990300640474c7f820203a2216c42d11ed31f626b841a98f70f243b0466789da0d4c33344c9899201aa63cc461122d046608c80e098ef0a24297435986920d6263ac1cf03b931ce11982ea98e312b410984a698df046c06d4c6d81722cba295c52b0a4e139a635cc6505e131a61c8844d0845319e1798c6589ca109a631c353094112c624d84b098c3044c07c460b8c16198a62fcba7027613941794c5d8722109a62dc13b05a131662b183e898af18842d843a598ae0e92250c4a10742315e308863698ab0a542d54c53843e0b62284c1cf03d5072608f80c703910e3e03980b7170e023c61f80a1071e148c2844c5184660bc2627c5290a4a139a004c0e700120792626c11d0395312e290833d0b2514262848c0487631374272824a87570eac1d884e698932f042d84c4780ea023a622c5950b32248a621c59b126531061d7808e987f01cc05b80a2987b01dc061808e987721e441782f7119130e61a0809f068530de3068642986b0a642664c3387be0f5c4b14967986622442a58966986714f429f888496e315145b84c3185fa1d1a617cc2f05ee0be43a04c2f90420c0c3ab4c2d84ca02ec1494c2b860e1d02614c11b01c1309e11482ee984b0ffc06c83d707d5308e05f80929843044407c4c1f80ea050260ec18b145d306e06c82a2983307fc2d74bff8a862ffa531c3090a86298a60bc4ed18013056197822f05e5304e1c583a4982303641f645c78c46171a607c50706161612606c0d501e92fbe5f78584981713442bf4c09844a093a603c22504ed301611284e6980704bc16f4c0186a612925fdc54509e62fea5b5c54516d52ffe278857e97fb078c0de8bc397860aba5fdc3050afd2fe624d8650977f087c17f8bbe966b135459a4bf785320b6a5fac11501f1082e10581f097df137c1754beb85d2139a5f3c11d05a52f8e09382da97b704440794bd780be105a5e4c52309cd2ed61eb83e8973b0b941a14b9b84520baa5cbc2f1045e0d1a5c6c07d01512dee03b8b868c530e443144b778c6a12825b8c0d9060e0fb42bf86190cd9275e22989d696d70c1c2bf4b3f89fe160a59ac5a70c8d2cce27f84a6965f01ec05045e187121782593c22905e12bf6267857e95eb08bc1754add80f602a2539c4bb0caf13b432b4a71973615fa531c4f30afd27de075859f8b72167a4ebc5050b05275603d80a292c3035409f46718a42164a333c4a10cc30fa430c86368cbf141432dc4510b05196605e80a68c53113420f45e18ae208841808628850b0354079404b80961784142465786a6128232ac4eb0afd194e05d80a6859f0b3c31d464d8b3a167a12fc51304bd13362b884cc8bf715245bb45f1808217ea143c2870be114de1c58536811b00c4046464b808e2dea25ac161096919260af8bea8c8715dc5b5463980762f6a118c2150ccd08b6089823083d308b40f4462f86362e72316c21105990b762bb82dc8943126425040eb807603aa074c03b01d1039e01d80e6813300e404c409b8072026a0f2c03d03c9079e01e81e686c300fc1b045ab8ce216aa305c6710c7117b633885ec8ba319242e845b78c9216da304c6490c15173e32c85ce8b7b19642de45eb8c1217aa2e5c6090b95186631786188c2318bc30845c98c5e1722310c64b0c85179632d85e48c2b196c30a46078c0e18822f0c62d0bc1002e330800a8b3b197c2ce45398cae14e2323c6550a7116c632985388b57193429c44d98c8e1362025c5b10095167e2d5804a8017167c00542d98aee0b62170c57705c10b6e2bb82da85bf15dc16f457f8ae215fa20dc5750835129624c84a48b4713d42d1434d808e0d324a5c04317ad24f61128bc8927314845da479b840e)) (q (ReplayFast.packedGroup 6 0x130416881250c422fda260c61719560bdc48888c1175a24941f588a30ed2253c14c853d098218862ff85e5193d176e2bb821f0c41130632f84f90ed2253c4518b9f1856176c11088290a2a214449e8289013a14bc26083d48c430e2431045db89f21da44a788a3063e0a6416d8b9f1856049410d82211052109c428865f127a0a242708c0d0bb609ca660ccb7129e0fac45182990aee14f424d85ab0bc6327a17bcbad124a11cc482847711d2230465583d907d6228c29e82f7196f156c48f42f7863e21cc2bb829917f217fc24d82c105ee32dc41481e103c621441128cc0995723041f588a3175a249418f82990c2e1f6423d89110902120c48288e916de11442ad88d90ed2247c56e86010bfe18d42f28a73123a2e0417a83eb114614f464fc8730582306a539c53d14e52b766188872929f0be4439461b841a07c230bc923175a1654492460d863a0a640978cce87d70fac2af89050ab211cc49245a791b211dc2d345cb8866134a2d3c3c911d1108e03a8c9e87d70fac2d389110b9618344608423180a2eac19888e909061f62211c60d09f21da4414887301b2168c46c894f072211443ec8617079223a42118c8505ca2ec44288add1955185e2288588874f022c1a984ef074d172e2b984990c1a1da443980d9052e197c46c84471a850e9e2fe83a687d734fc17a860d0a7a1da4488891d09f23504460830b0abe20a4439890501b20f5c200865f167e2364214808b09ea0fac30b861b0bfa04c42e58173024a3054428821d047f08fc0eb84ad06a20e9a6a0c7690aee3504214887301b20a5c2ae891f0936350e5e5855f1209350659f860c995f32bc09f4d3f9a7e24725e5c53d07ae10042d58bca98b30d4c62c86569a7f2e043064a4189f21622306c60d124516a60c38a40897b12f429745138a260e242d4460d8b2a169e2ac892489a70f6429e8297025a0be42d3841b09ae134c30682de9a7b13f41264d3b831205c2699c4fd049d341624d8d048c8f088416f45a7852e14f426ac62b0b4e2f1416f84d50c8d34961c8841e98072de460141cf8512073a663c13b0841300627c858293df022c69289ee92ff043c66343a589da0d4c27c851b0512191411283870762093c0eb8085074a30024b9c22509fa0a246654955827614da4a7c39102761144211480d990a25fa403c57716da34ca3f7c7ef100e120c23d894e900f25cc23c89548fdf203440384770fdd2ec628d8bb09937146c64d4d398f3606c2149c2090525262e4c58c549907320c6184d219a420bca69bc33718bd34d617384e69a67346c3274d31948a2b240bf8b2486bb0df41ae4d2f82d226e22e2c5c5023e018c20b4c0586162e6a322c50718090e8632283a09a5b13fc2564d2b806e00d42564cdf87ae337a694c44508921dfa693c51b068d349603b80909a330a642a18d188b5f0dcc2d74d23827631a2690c229062d347e2a185711a3b0f5c5fc4d1b89aa14d416c4d1987ae133268bc31705dd33362188ccc9a2b05444e94d1386a60e82688c0d90d812e6609d8b989a1f08bc19982ee8bc313c428985e09a1b04b455a41e583ca17462e885be956b0f6455a4c8180be3202685c395084534265e084b087d30fa4683c6190c8d0b7630282dc9a0b142c2d4435580460d546384611874218442f44d038a460e542734d0180ea051a67fc12d16a133f60d181c28b8f2d442e38172997732ec5a84aed82922bb267dc5ff04e3106c269865084972bb46428a88839f08941388ccb039e092a66fc40107d5333e2bb86250c5619445e284d505c12d462178cde950b2d445428cce956b0e3420d4a35946a066455a4cf9803a008409f4b8f89f62e3a67bc187163133d6032805f052533ce54889f102ba2c82310c4f50c4133c610a829299df2ac40cc8a3099db28b40cc8aaa81e703540794ceb82d205ac5904b51999e0f8c1f38b5099d328cc0cc8ab29553060c0c38a14950f33a45544a85950a0f845434aa9955206645154ce98306061c5094ce795a6063c5544ce5949206644ff4ce3932a06644d84a11830e284253fca7f15ca05444f04ce18936078c65b4cdf87b2336a66ecaed163a052c4f44cdb8716106a66cc077011d335e0af816313493356314814099a70cbc57a438198e20e041ab460f803a183a5cbcb9705d917360318067038512ce2e684b302c205944d44cd195122bb40a889e8856f030c15b498f818a070a4c6c98f131a16aa667cb5515120f945a94271849e30341384ccd87b2106a665c24f181a301a1c0cc7100d20e040ee84a898e312b463881dc97330cc41794537845e0ccc17944d9871613643108bc50c4e14da2f9c0750121096e0f182af04b62e642f94cc9827631aa663c0d101e933161c884fb17d5330e1cc841e997f0f3c1e98c4698a332446284bc383c62f0c25d81bc9937089427e84e6975713f41ca8baa9923006c00f814098a712542b74bd587a22f52618c29705f22f8a17bc29705ee314a1d6c501075908161b98204976b150c5da4c2b853232fa2d6c1050b590ace02182b29713041464d442587321092531c2f7186118e61828c2a816f02dc5c444b18a1612c2317c44914c516ce07f86388a1315dc31743c1815e0a0c2d985dc80e701cc1e04375840e142206dc11701b50d661ba83588f3702dc64841cf839e1e6a3c7c3750f1d3306291809f04f5) (ReplayFast.packedGroup 6 0x9fc46cc31917591e5e2ab87970c5224623cbc53d07b21e5c21982e10fc11e5e39c84750f2d1dee2cd8779879e04c212fc1e304bd1b7e2798bbe8cb710ac21f876683e72464219877083a7074c0f945ed8bda1124222875e8c2710fc21d875e8bdb237c223877089ff13fc69545d380c62f5a2ddc5f301220e6c21345b1813e04e21d0c3890741167664184bc8a130a6418e8be289830b0441a42e1863a0b821d8c29917d10bde27e8c9b044a18f414485d30a5e0bdc1d843a591ce118447442fd89fa146c63b42b189e213ac3bd427f825a0bf2005c2b10b2a002c48c831f05321dc413f88ff05fb15dc29e83d90981002e2ca82b10b32248c0058493063e165415887710b3a16ec0928420839f11f4486400b8b2a0ac42cc89230b1a0b5c15383a506861f841e782b10b2a1dc4093800b054e0bf427e81cf10ae167428443a5863e002c2ca82b10ee2166449183cf05fa23fc2ce85bb024a13f42b082a70b622e7c10d822110f2071c42b83a5051217541278c0d036116c62d887708bbb0d040da45bb97ee16c617c88788b3b165415888ff0bfe17942ce42fd8b2a0ac43b8882f11fe0bf42ff85e50b2a0ac42cec4bd10f1162602180ed17a914e61128cca8563002c5dd427f923204b43b842738a3609d2005c2730016165447f4273801616646008273089e23e2139c8f9001623dc23b83cb11c509c6096843719b5002e00582d70621088e2768389094107862d8856316ed04ae09682708017162417a86130796194411c8561054e071c29e831f053215dc32d82c10c220fc446c84bd0bc617ac2f68b7905620abc5fb8b9f1a36190c618803b019e0784096812b0436088c29c87d70dbe213c1ed859d0a360a2413a800b0bba09cc0d485bb04fe1de4587427f83ee09fa46cc767105311dc3b046118c221df6473847311c9196e438847710d5194627c844f0b05184e16b830c8c2311dc2d3c47d120516262cc80e489a710cc68644bd8a7a0a646a043eb844a09d21f4c4dd09c214ba1d6cc0d04e90bde1098bd4837b126c62481bc85472f040de423f89320d4c1f4410f821e03da098c3eb1146039617b83190a7a04c4072833510a208fc17a876910e60b0414a80d90546179c2f18bc10bda2ba41d6423f85ee04c407283370fb208fc26943ad8aaa247a072c3eb0a7a15844928573097a24441ec8873038e0b0414a80e505ea1da421980d90546178c62a898d0932126c22a891d075a247a072c0e5124a13e443984bd12220f642b9853d1702162448e842909323154318861318b2169a25ec9250ae604c417b83eb0a7a15843b48873038e0b0414a80d9047e0bd415185e70bc62f042f684bd082224141eb84011312315225ec2e506320b4447484830fb20ccc4288ae9196d08fe072813110e61da45c0891d0efa303c11f88d881cb04c417b8c45124a0cdc3ec84d3188a249409882f7066e1f6407282e505a2155c474847f1209039609882f7188a249419b87d909a631144928923097a236422282f702620cdc3ec83eb0ac2155c208890508020394308841508b62b32308cc6b026112f609882f7188a249419b87d9097a134e488855708ea241225ec51702620bdc6628c6a847f168c41441318ed204c4460857705ee0c6425e833d10a2155448f849b05b208fa25ec13111820bdc18c87d90aae049c25e85ff15b912f63ec82990aee0fac29e8561082224141eb840101ca19444c0841513050e9616080d905f22a0211fc557120904c646082f707d624941a08ccf074a0bd43b4813112220f642398cc1120904c61f584d3123a13fc59f865f0852236428d8131105208941448d03097a2fbc297413185fa087c04584f50c0217f4098823e89a70a6429e84f90cb623642768353088e134c414822510e6340c16080d911d2184415144d3888e0bf41d38600874b333c2bb853d0ed213e41d285890cb610a448884d310e50e963b488d9088e2e0448e835306ba0e944a78829196a022c4f64ccf988a2492260c433199e33ec2604c7d8a7a31f26a1c2211a7d191629186449a830b0464fc0d905f20a8a16cc221053214f41eb86510bfe142416c815b02a62f2a62cc53d18b1183600b8c9e85c30a642ba812f0c1a33ec1704d3f977a0b625dfc2ff177e2ef65de857e99bf022c4d34cab8a7a337a64fc05101b931f61608295060e306a615c31d18610bf617e8c2a97a7078c2ff8bd3055d302e00f813e97df0a1c30b4987884e261c2104b6d981a0932574c1e3037a1594157498b96da168460582d8930f0e4422d462188920c0468c44bd89ee12f230bc38507a9130609682e198fa0b8217bc3eb11460bdc26086210c2e249419583290fb2255442846178ac2185c17b876910e603641f588a3052a0b040e3853d17de15542ab82f5123e104448282a309360f5c200898b0bc518862b0861705ee1da443980d907d6228c16081c70c422a0c1858c89190a037c0708b1915d2006402f814b170e2792310c56105ee1da41f588a310e6071c16080d91506321417644c1898224942c789110ed20f642ba83eb114614f42b08873038e0b0414a80d9130e2a0c2d58c89190a178c58c8ae9029a0a8a260c91107b215d417b861707d6228c29e8bef0aaa0bd448f876910e6126c160829501b231542f182a285ef0bdc48888c107d6228c5d68925063e0a6429e8769129e))) (q (q (ReplayFast.packedGroup 6 0x5744f54287850e0f52298c5330a6214d4266499184660bca4c6c9e51506057458c49898a162e82152c54b01b20a924c2c44b09e22daa4c1c2d10a3e0b942c94981849622aa3e3c7c301ca1ee23ddc7c701ca1eea4bac8a501ca23124a7ca8f07ce2d72493c5550fb90e8624c83a090eb22f4072889e90d3232407288a890870ba4632483d89fa302241ac12705bd187e0d0861e900f11b44a9480386460ca4449477b8b2a1f823bcc40502610e9e222862f074e19aa3a5c83d063e210a39cc0c1188d10ee180876e87430d4c276843b07410b66180831f05b1178622585e08dbf11140f086330afd197619588948caf23fc3b1843911ed07ce0f9844908621d9a2f4c07b12c10de61bc83668bcf01ec09f4219870a08622d8c3950b6100262de85cf0011178e12187768b57272c0b58a668ad30d4c4ba424b8ad224cc1258bba8a7b036443d424b920214f43b982f50ef221ec14a80d91836178c2f486190496246c2ba843307b216ac655849b121e156c496424b85ea240425e88cb0ad224cc43d853d0ee61de414a8c1b0bd217242f385fd01b20c2c418824b11c2111c0458173024a0b444798bb9124a113c210424b8ad224cc2288b730ad224cc228890110f61dcc3bc80d9054e15840e38125049610fc31489248bd7017c06e45698ad21dca2cec22f179115ee03381ca8ad315ec2b48449120115a643d8307052a1de429d83cf11c213c42b4857e8af7166c49245698cd2179460d8900897b03940058900885710dc60943ad8a360894144842a849f146c1128289075a093a215cb6d04e90d560ae8cea854714041aa427f8a8e305a0f0c5470cad03962b0853d08560784072859b026209fc25e856908920c042bd855505320a8c278857f0cd2198c5bc83b1109a347c42942a38ac214f421581e101ca166c098827f097a15a422483010af6155442388db06360a8a2bdc555054e148462585930632346436f828919360e644a7456984fe03945d68319097a15e421585ed0eca346417d8746897b155c13f42d9977a2fda13fc0e50e960c04005842b1a5214f447084f10afe19a42f284bd10f506f62768d1281cb10ac2b082990aee09fc2bd80e5080a184c0de845b0ee2155c208890d132215a20dec0e50ac2155c20885eb037a0b641eb81e10a7a0a642bb8555175a0c6423487dd08ca2fe43e885ff05a2049416d42d985b21f542ce886e85b31d942348736837b17ac2ab842b0c260a642bb8c4b0aaa2eb418c81bd05b2126c151884d1796036441a42d9863207842aa8c4b080a15dc484885305b21234232898511da068c16841bd8a7a0a642bb876d0eca1d0c17083d70aca06f22f5c4f905ea1612151c3b105c218042b282a28af709fc0f0842b053215dc2aa86510aae1dc42f6892b121a126c2b4cbcb01b221e2170c29917a60ec213fc42b0a7a002c3a5827f01ca101421f893311c21de443d80d9097a17a42f586190cba0fbc2b4835106a612e4599892684ff002c3a581e108560b844998447089e2cfc661835b04fe0d4c493442f85f221ea170c42b0016238213fc561054e1de40e38b5283c309fc0f0842b0af20c3c29e800b053215dc48d876711ae0c042ab84f10afe240c33483d710d109fe29e81e10e7210ac14c827f0e6e0b843e7427f8532002c29e842b085e0f642bb855518962eb418c898304fe15ec3af876d0e860e2c401442f8ee62384170c301131107860f089810aae0b841eb890285c31dec40381e105c210bc4c0853d053215dc43a480783c21f5a3bdc9810aaa312c14c81e10ef60b84217853d100e17bc31d884f15d2245243ac5090bfe21a65fc8555122910be17c887085c31d9c0f0c299085e09fc18d853d07b210cc17081e11312260421587cf1896211a217c98d03c2260429e83d9085e0b8429e82990aee1cdc2aa8c4b0e860ec42ff8bf90ed9078617a83d9130214f414c857710d210bc0f08add0b9633fc312855517f221d256ec76b17021dc2434c577131a172c2158868931b10ac3af498987b215dc0968cff166a32ea4c0c00b1236260443d49838a7a0f642188c348f630c743d846df91aa1f5441284450dbd253e27284dd0a5e0f442eb835704ea2e1410684ad0995247618d87aa9007126c286822118ad1e5e270841e8ef70c6c4274779858221ea0f0c53d093208fc1a984ed03c110ae4a7877b0856166c48e81308e730f6421882e0885710ac3cb87390b3a1dc239cc797129e1dec215873901b212f42ab85e910061864655843f0ef11e5e21589830b3a1e5c32f876693071e5c3bd865f0fad1e5e2bb842b0b961dec4a7873708c61e5c098477b8ef6253c21582c10ac20a642bb82a7038e260c1e780e5080a155c2088989131a312c32f8bad10ae1dc4486831905b126363b3890301b210fc5e549838856253c2bb85cb079e03942ab845d0ec9253e3bd894e8b3b0c742ce494f929e002c499800b0cbe246a4c0c5770b961dca4a7c5770856172c3a5c00b0ee510ae3bd8981129e10ac07287b30aae11a4437442b885618a4438442b930214f41ec874b01ca10ac17087b28e9726043a5879793ae1e5a3a5c00b05321d2c3da831d04fd26064c088710cbe21e24c0c299129e1d1c13f831b189620d24a7c00b10f5247648e853d0aae18a43b389030fae112418083d7063a30d248ec53d07b210c417082990e6e) (ReplayFast.packedGroup 6 0x112c69f404d87de1ae401b86db0af2013437384fb09fa1b443548353088a02221d3c5470a861b9c27f86ee8027004c31e86a88027004c1d383dd8da200c44eb86e10dc60f2422f86d28767190435c43a78272004c27f86e70d72168c33b40138272004c01b86ef0c7a1b6c02686a90dce13ec36883a70ced0b4e18f82ff16d502265fd86330c8100ce27a8bb6802702241f78012804f13dc25540138dd602243778033002615cc02c805700b6017416986d70da21aa401880270dc219dc2e586c685a718f435340338dde004c36880310dc20f7437586b903b6022402c8057006600d402d805d0dae19dc06c843305a629da018c505006200dc1d943dd89fe1b9a1d9c39108a20eca169c45307b9004e37784ff0dce1bac31e86a90272004c1a9805b00b20b4c35c8035006e076c59c82c10d85004e02d805900ae017400943b7807627da1b3ca6d13a2054456c435f831e283218acb0105422c5a128cad7183a2ab2044cacf011108f65378d1515b5086e24f8b2c8113022437940e3934e29a40a58a5a81130224071813980b2015c02d805d0dad038e37586c70ab20394361408992721bca013c30b04a1004e2ac813900d6022438d813900d6009c10d855f01c6004c2d8855d06cd086e2af821b011204e4035870308fa1c5210dc089027201ac2ac871a82e305c4393846b0e1105ce2a386668113157c044417188c211dc3854089827201ac2ac808902e205cc1e4821b0e2611941e7872e84370f24233847d079e1c2a0b9c70108ce11f437e83cb0ded05c62ac86fb0e4a0f24382846b079e1c7a044c13900d6022427b8d2a8113009c09c806b0ab21574044817302e2086c233847307961c9a10dc71d08c20f2c38f417182e6156409c806b004e157404481710e3a11dc38241738ab204e403580270aba02242b9801306ce16c40b887050e421c8c1c4835309da18f435781731a0a18c432086bc82e7086c10f8b990d9505c62ac813900d6009c2ae8089067211f438683530c7a1ab401a80370d76076c2c78b3c8113004c1b38031006e1c94399873106a6022439585b10e260d7c4fa89ed011619fa044c47108ba1c4c1e5872e804f04e403585590f1a003c34381710d4602243498695072a148c339802705a22dbc0928429062a1a8411e83c70d1a19d409f84f119a60bd42bf866d0b921a0c06c808702e61a7404583b70d010c565b7839508a213fc322868d0d3a1a0433a85a30d050226347869308d61a6418a86a1089e108409f846b0d32113c34186290d1a00cc19780890ce90c5634a846b0d3218a4346844509e20c5460a8cd3024a0bd433a857f0cda1724341844501b205cc045863d0d010c562358699027e1a142bc86290d1a00cc0188035084e1374272867506021a0c5f280d90d020c5466f41718d0e04e403585590f1a003c36b867d0d36028c31481710dee120c38041718d62120c33d86b30e2205c43648325024e0b6c35d41718d62120c359871109e2150c33d84470066305466982f50afe19b42e4817101b21aea359c6b1090619f433d8447006e113c27f84210e1a04fc1a9832f148e06745b342db852e152c22284f105b51ac633e8033006e156433f86d9088e1ac439a844f09fe2a541a987308d63156433f80330d821b644c283070cc619b45bc85c902e2305436781271a7630c20b8c125027e05c419781870312281a34dc13900d61a1c36b83cb0cfb156434d86b308de2dbc35f867d0daa0f2437e42db85f62ef416d467d872a114427f86450dfa19f439685a30d611ace2ac869b072a148c1688b6f0dba114427f86450e0219fc36087310b461aca36ec429024a156439787350daa1c045c886b30cfe18bc18481bb0cda172436c81708dab0e7c22d469b8d36120c237870a8d371c4c236872e84a3089428382508d2b152c3414687827201ac2ac86e10d0e11ec37941398ab204e437a427b808a010427284e104f504e609c855f0daa11f436e46918d2e1a5423e86908d2f120424187068273011c02280410a4604e41ca8cb304f60ce4394869708c20f2c34d472988f611bc1e58728826704cc29b4bef817a0ddc1de8c9906c92fa642c8be3864a21025ebc4ed18c50916122831697a707940734435817610d21e0c06d07812f261da846b0fdd2efe06381c287db0f5c1f64bb984b20f025d0c11719612e7e1d78cb4970f031c4b2443584ca10d25bbc11d19f92d0e5a1831296e702e413c4b6d85ca0c425b5c299043e34fa034c06700d20b4a5afc98112611b7e2a386de96bb0f2405b4b5391960c6c4554b358f1a2e1a599c1bb0fc51b7e27586de93db18f435949658222070a4b1c95f0e2f25142388962826304c449046d99a2219fa098c13112c91a962cc86568cb7196c66789208cb7196c49785971261196e6228c428caf04c447c464d818a33c2264c131124107ce0f98656885b13243b1842d11f1132632d876908662442176cd2105d90fbe2ca86ea87bb1664098871687b7131c2644135998604d421041ff806a1a920ecc35313d9022606c84470db1021e06c89850cda17240b98087011205c433486150cd618d42a184f106a61b7c13f8b7107de07fc1b981d907b60f74085864c8db3163c54946d78dae1b640354b19811e024c27e80768b17141c2c54b0f96b227cc0b48a9295d32d7c54883e516c92b7618f8d18951f)) (q (ReplayFast.packedGroup 6 0x15640f74011903220bc410801110350b3603082cc8d2b05b4349815515a912d625a823d029e05944ce463d816a18f2329c16b02da27020a9c15102aa054c4f8426584ca194a339c6750ce62c822e5c09301c508f62e5823c8d2705840b3814f14b519ee55981971465058e349867b1346058c53e4693962227240b48a648d1f219c436886301ca21da346c18703062872001c103000519ee0ae815f13bd19d633a867b13e2052c578468782b605bc4dc4675829a059c33a464f8c9e2822342c183153d1a0e43488fe8bf7054c56d410f92ea23ea068c0d1021d000e155800286ff0dfc1a54247848e2fca2e5c4b514be052c4d740e38bf6038c2e58d2f14a91a064df815d14b119fe3e183010fc119f63e181bb118119ee0b2814f138119de3b7874705821d3233ac163138919ce4e9815715b519b64db815d14a5199e5598b25031a2b6a330c2f9060e23221aac6670cc20d544cf816f14dd199e333816302be059c4d7466799e605840b289a686ab05b41aa89d28cc327341aa8a688cab0cdc0db464f82ba05844cd45c9864a2f821dcc52104e90a7614e8a6114ce0a6c534402f805600bc01489aa84a317241284315831a2b52104c03b04110a7e0c38a0a807b00ec01e425184a20ee450f8197153500fe0be8a9c807b00fc01e8ab6841300f401c8a0e808b0114104806a853b0c5414e829f160517261dc85c9030a060450545238a4620fa320c641145202ac4e44649945206645534641816202b44cb410b820e042a31fc0ff157918f605780b3132918e606580ea8217042407f8ab0820304040858a5084ab095412c8a008c6709b419f4631835a1052281c00910b1129e28184a68c13118c403460388be11ac48d4601961a07e458e42a1853a0a8459b45fb81c6058c324418b945a2b540c58aaa8b97054c0ab899e81c72fb407145c995422b5c0bf8a2487730ee40c8817b031a28321dcc25102f205dc50b400384ae000a1afc17d00af015c0c9835e80af015c50f400786de0ee400345c781ca1e022dbc54b182116c624b8219823a031c10c45a589ca107a1fbc10507ee101a003c0ab000d0906120824704d108de00f8019046d05ce22381728b3f12e4684420d808a083403545898376049c30188348b070f5c68383ec828f12140a3450188e611dc3c144ff89fe273c58f816914d513fe280815f09fd15261948742809b0fd4026452f8a26225c19687b6865721143d4832b1071148e18f87b08a270c8c18d83210f8107ae64b81ea893f12342448b22828f127c230846f0fd9003e3c6800f028d144613585d709cd141e1ef864e8a0b2cec5a4829f151514065478a8a89ff29ac0b189a889f705a44e5427f86a6198413f44f5860603640458498899301dc65241f7807616b41b7859e809b0414203861d00990026401883b063e2102002c43f0991000e0fb80090b6a0264001800517a50b761e4845485470b7455a42358a02139c2d2823505460092275c2330a960f5c683407580ea04fa016c4eb005a12a2279c337175910ae27a842a89df06fc0e0806a894b0a545fe405980be01621edc51f175100b6319802d005e1504252400d801a0f6a09ac00d026913b6006858889b300345ea42b3801a0aca090c00d0241085e0068216859300341644231801a08c21c9c00d0725132e0068ba2898700345c94025801a0092035c00d00d512b602881c28957145c693439d8e960ca419188948107020c1ce44a98a821952105c1f1041608342b743a78206039a1bac3a706e90b4e27982d280230a5c00843ad89fa0eb2127c4fd049d08ce21f8232827b020409e44a1865a2f8a24fc58d17910b8618d82e083db02f40f641cd83ea073224ec1a118d908fe2a3823e893310dc2e343f98aea172a1f7c44916e1001e0cc80ff01960fec0038c8e87bb0f743f1846d11e50f76237846b0fa1026e04d8309060e206a119c54b184904f6006823302790ece1448072874f2e1425f82fd0eed0e862618bf086c3175c05380a307aa01f428d8bcc85ab0ed45e487ef08be202a10cc00d0431026e31c8746800f16dc304809b000e0d8213cc0cb171107b61de80a282e3031c13c40f387f218fa02ec01d0042051a02dc1ad01e5016603a8cd5188d013608280e8806f13dc26284a8806b00340218bce804f150c2188a71199900462a282fb1a85003635c800d00221bca009c3df0835004602d8059009a0b5401a803700221b9c27b84ac80231bac008805b00ba12742aa84ca8023009c37380130d6e004402d85550ab207b437486c3058205c2013c035006e009a0b8c1e3166104e62c18507061901362a6804c80af066454d404d801a1bca018c1e31311003602686ef07ba016402b805b00ba1b5c27c81390dc6160c2148bbb09fe1b9c01886a909de004c35b821d168214442b9800d00220e9c1a983a10da6146429784b909420e1c1c584e70dc208dc17382d0827313fc37380310d5213bc00986b7043a12642b9805900ae016c02e83cb0dae1b4c1a985130c620eca018c1390dc613fc37380310da213b424c84f900261adc28885731776303c2c182f50d8e113c33b822109b21b8209cc4ff0dce00c436886b90a92004c35b805900ae016c02e8bbb181e0bd4363867706460a5c32186010bfe18d430a85e50dae327c24485fa806300c41e483cf02e1013602681388113) (q (ReplayFast.packedGroup 6 0x22e213dc595118d002e13d831b121e0f3c169800b079e0b4c180833911aa13c422588f50a8615fc335863511ea146c472890b0a1e1574484849b14e6176c483882509ee14e2169c3010aa6235422588f50a86146c44f82d3104a0a2417e8c7f09721b7c483400b913e002c485431b84f60f3c18d8531060224042a1844911c213c42bf86690c2a14f229cc289062214e229ec9310a7a32aa298c3010ae2154c47084f1089624042a183d70afe19ac33488f30a9e14c414c8bf9125914c65e088b30936142c25885db09720bf440f431b863611f432344c78b2a237218dc3cf063611f422584f10602238c2a1857f0cd2153c4768d1f052e21aa18dc30111a6112456e8553113109ee13d884d079e09ec48788e506460c0446a844b0a620c6a13dc27b098e2162373c35307dd131e13d847d109109ee26386e108fa0f3c18088e109e2112c1c489310a7624042f0857f0a6a19ac334827b0cc51b8647986478b2a23ba1cdc297073509ee2fe861516f232ac13d86468d0714ec32144c78a9e131c1e7847d11c224042a185e1093624b2263c8f306020c8c47184c710d5190e180844b0df5188e341892e863723d446a884d0a86178212fc8ef10aa24a4110831b04be0ec222acb6107ea2b0a111c35304450e8e45c8471117d022627880888257198c31186690ae20f7c21c812a873703645e5428787ea0fcc565409d813a153416a409d8ed20274492427b82a20e8a099c455180102765ec809d18b61b9c4824025827604cc1998c9b13220e6c1cc827b004902764608925120a02742398910813b2494374865f120a1ba404e830d17750276374864319360e5416a851b09f2153c04e828705f9190e37086a512422eec2a782f510e6214438085ff0c851c062bb88f910e6247c1eb82970a962fe230bcbd11311027619c8289127a027404f861705f91bf614b853f09ab15dc26a46ef87be09c22c3c1390b0d1ba649188c10dde333c4908553124a23e448286e91145131e14b84c68dd3112456e44c788922df2143c4c7050d1a0634086e88df714c42f046f78a361e6a379cc2906220532377c92306022302375c3e9084d1ba653389cb02a22b4a373c47d11d11b8e1e48c0c8dc32304492832310a113765778a8b02a227aa1c8c4dd09c20e4466c46dd95aa063c55546d587ea0fcc55745238a462b5c0cd8a9a8d9f28b40c98ad4832304040858a6c82271b3c3d7410d8086044c16480f880e301c40c88bb882130414084810d149514be193852e84c309841a2467b83da00746514523831e0654556417982f205dc50a43e38daa243c23288f2874f0aa41d343e18f661f8417d87c2815b02b4574417f82fe19ec6984217939a056456a40ad929e0f841f18a8c800702b45898a3116362ac40018b0a816b085c2b740af8186311a056c0af016a02b451c40af962602bc518432b8a460caa2a0c7f70f762002182c5430a82151444142ff85fe0c143a246cb8d96204a36bc82b06a6208a202c6d711ea101448546d9985e298c40d423b84762c0a36bc40307fe23f2243c4870dad026e04d8771105e0c0c43c46d78912123459546d588d6119c4724227844e0092369c0d3195d1b4640a87cd0f8203943ff439789fa0e5a361c6c30f451b3e3d687a701ca1ea2365c7cb00161efa336c66d1565193e3278a328d932d7c45f88a10016245a363ca9315e605444f9425584aa29ec12b8a068d871e443ae80e50ea90d8605e83608d7f1afc3f046678d86199a0bfc6c7030205fc52246c79592061450d46c38d8606040bb8af28d872a940bd8ac88d8314641e240b181622c5405989d2816302d405889e08d7f166c3ef46bd91360b0443542a385820b82146c28f062d0a2e09682a284a30944345406b85160a34035428f851e0a4403546b188c21ac235dc0bd13a91ae62cb87e08d6f0d4436d46b388f61f4a358c47b0fb11abe1e488e0878306dc17281b0813b146c04e8c0684b309641e0462f889218bc254882a84cf006c605426184c2099c27346578d5e33a2281c193145d0d7e21382d10736029214fc00916a6140a02bc35f00ae060c14f407980f2109a31cc0d5183d0b5632b8920828f0b543f781470fe900ce223803287ef2aa4676435f824a0d7a108c31d123907761b783f6820f03fc31c4101820e0402043c21103b900b6016808685ef146c17b432d865a0c9419546af8306061c50d460982fa061c51344a18fde051c304432197d2128419088ca8ba7174c62646ad924a23a423b89108d37084c0ea4695952e2bdc0a889f88c8b1914186413192421a940984693936205ac5244603932a05ac4ff43a58c060e92309c7730ec211ac3b443a5874a23ca2fdc7690c261d8a280c69b0fd2111c3fe439d873a1404467831b116914061ce8860896b12d4280878508fa1e4a25ac7990f3a11c43c4415b8ece11cc3b2414d896a17ec0ad8a6f029a297a0adc69302b629522fdc4b50d2a057c2fd44b5896a29a43498a90896b1a54590814915e108f611e84b50d5a26e40b58a548d5b05640aa899e8d5328244cd8151144d194e0aa86528d4f1a9c0be818315491a9e56d818f15651a8e05e8b2e8d432f7461d40d18ab2034234ecc4b1a711a363468a348c9314442f8413982720c42320c69d0c9118f631e86408d3b060c508469b889611243f246818d02052c0a489a48d33) (ReplayFast.packedGroup 6 0xcdc2ac85390aaa1534625831901e6051409585590a7215542a68c4b126e0c6419b80f309f2161417a8003113e242442682a31179000e09585590a7215542a68c4b126e0c6419b80f309f2161417a853f0806000c1198295058206bc0e9845d109d074e24d81e305c20abc45f85ef0aea141a0d7c45d1229000e49b833709f2161418685590a9a071c62585550a72121428f8175072a0b445d98411048e06bc0d181ad03a612340014145843e242a079c0f310f2166c43b40f38cc20c0c497890b114e215449488c70a8a0a5428681e304420514221898b099a18ec07943038b3622a4495885705462322119c45d1141087e29c8559114e0a541cd882d06060f6c463821f04660b7c092812d05a2245a1cdc559114e0b9c46382f904660ec46258854846717fc30a823311f90b9e19b8c0482570b9c095839b121e1664485439b8256119c09582e71262100c2d3887b073620c4181812b05ce121432d84f90a320e5432f84e70b562384208830d13dd110661786d910cd0cc61988c5e87370b9c09584850cb60e6c2cc846712150e6e357887b05ce2d7c23988cb05f2243c498812b08820e6c29d891a87370b9c5af8473119615dc487812b1262100c43d848508222404168839b01b22032239c33118090b9e1e4812b05ce176c242813302560b9c2ed84728bc31984433830110f111ce095859708e5027e04f893c8bb714641ca84670bc213e45dd8c0110de139c17a84290bb623d406c839518b6326c45e884d05a20a5c19181250c2f123464345e188ce165c48645db861a16ae09d8c6485cf0b9c2d5812a89d70fcc1fd8ac485cf0e54275812b121e176c27c85191776139c18682e718c9176e418887b1266110c5fd85e10cd113ae09585db119621ec4878577052e153c496849b09d62402308c041008e1b022f0c61504662402219c4331265176e0958bab0b57243c2d3c45d12350ce619c88d687bf0f7c1ec88f48a1f04ac0de83f9013a14f4308850e8b4321b447e82c111390ce64138871067223da0a7c5a10b4e05940a789bc8b4f2b940a589e08b432b4458a81591391160e66e858302ca053c4df45838b062b4a2cfc59f0b4205840a78a588b432bb4544459f95a62c740aa8a668b0f161c5448b1d02ba27a22c3c5ab02c205944d2458382b2272a2b4c9e3197a2c5a2aec23d05ca12ca29ec44f198d14e61ed83f88a6b0f2465a4533861220b226ac58f09fd134e43888a10582245a0dec12b03790fbe1eb83ee88670c1c43d424b89e60fe20dec3f909e606f429985350379073e183886e837b073c1fc809d037a246c6918c5f06660cc4219890f11e6135441b887d110a219422584f10496150c269857e89ab15142b888e1120222ac5af898507ae0a543348bf90a9e24b2269c66b11222f042a78031111d06f61fc809d086606f42d388e6837b16546918c5f0662134c23e886f11aa23d444f890b0896261414a866b0cd217f42f282a503ae00dc0de890689a7191c43588e511c623441eb84f107de0d441a986db11d510ce17a8307199221c220dc8f510ea242a1c6c8a1071a23da1fcc12b00150ce62d18912863725e407288b08017002c04e831b0672194445f4339917211c445e431b8016027418d86511896156419c841b07f204b41ec84d30c562f1427c8bad0632161421782f505162fdc110883287f319442a683f8883723dc23888f486731564471854d06710fe6450838d81ca245a19cc89b01ca23ba18dc00b013a0ce4328841b06360e344af897112d60fe4444431b8672194420d831b0aba23d4481812d07b2134c437842f85f20a5c2a584d48637194418d441b93ae161c214841b085e25344af896b08662222217c41b085e2214440888b1776153c269830d111e189c2cf82fc885f106c619842f0aee0a5c4b185a101b2152c2ed893f0a362eec2a7830d12ee0a2424d8c7f0ad2160a20dc539083621bc472890308670be41ec85da883711f43be438d92ce1c5c29e887b0aee0be448d812d071a10cc20d839b1261176e2a58297025a135426945a192a6220449a812d052e152c26a86ee8abb250c43f894907f2251a29dc12d07be1bf437743398ca20ce442c884f08ee212219cc6510a76275c19c453d8a7a254a19cc901044210bc470891b025a0ce465d453d92b60fe4440428b88660a2a29dc6510c2114e6471847d11e90e8e43a88f484bf234c07288988017002c095c3cb01390226224844b11a5004e14b853b025a10e418083df0dfa04ac57e801280170274005854d0ab2188c5d683190aaa1564625854d011222f41e7830111ca213412f868311a902265d683190aaa1564625854d0a7214f41d18471079e022229ec8bf0602239c42788a10bb6245229cc5550ab2312c3148539117223144208893116e078c4c4863b0b42261443345398c522eb418c85550ab2312c2a685390602097c29d853d0936157444c88470bb7078c30b83b08abb178441d8621109514f6429864311b5097e2b888a711ba13c412f45398c5202261808849113623bc4688221053214ec044447392662464239890c8a6b11cc23b88e48a6714e4487441b8a6614d426a841a8a7311c447945318b2a245a005c00b0139143e48788f308e2246a19cc29710f50c6e23e847311cd002e00581cf9266073c47842d38aee0a5c2a58c368017002c45e88cb08fa))))) (q (q (q (ReplayFast.packedGroup 6 0x177c2a885570926331c2bb81a30322084c31d8b4e814b00bc5bf80a500e2002401785df037e000c2a883fd008e0f441e7828f18460d2404d80ad0bde157c2d040a5849e00ba03cc567080d01c6644802f8bbe00240178071026e01e418b83c105120a441e580a480f300bc038813b0006157c2ef800909ba15442ab815f005e1774038c0030abe002426e85510aae06c45ba816501760d7c11e868108b20f240c8402f800600242ef84dd062201c418180090bbe01c4188800309ba01e43148739091e155c09183fd0abe0f44023806b005d01e633985de80e30c4400184dd04f606da017c341053e13fa004c0030aa201e4001800906220c5c2ab855f04520bdc6638109005e010c07785d5033e069c2ba899103220e4c1cb402f82120024188800305ee331c18b82290abe155c2ef807909fa0f3c1268c89061e2dfc27e83cb079e07040df848507e20ff41e88047069207fc277802f0b4e0bf41d082070b422fbc10489e915122d145aa8b57016601c42b184fa8213042403c819f00120c440dcc1a705d9042600185df00f2002418b824916fe0f2c0e083fd07a20f3c02384ef011e0e842bd4071821218fa004c5df00f207040018175037203c42ea819f034a069c2ab85cf05ee01c42ed84d505de002226aca8b15de05545ac42ef85de08a45bd42f780f2093e24985de83e724bc43c82c1115106e60dc85eb0bbe01e400181f301b6124c2f78495079e0ff42af83490bfd07ce0dc85eb00f2177c6448493084207cc12541b98bbe01e412781b9079e30f417841b98006177c0dc8078849f0f3c21141b9837e0704127864b0aae06e42af8340849f0f3c611824f05fa0f4410640798006154400185df05ee01e45b6831109aa157c2ab8cbf0c460bdc18880790bbb17742ef46238966084e2c78b5e80f3000c2a886230006177c17b8311062e1354114855f0aae13f41e5853f00f21a041268191174e0fa410984ec8a7f108429f46238006177c17b831109aa0f040d983330006157c2ab864307961a040c8853787a60d7a26acc85091b14dc24642f7800615440da415f83e6057a0dac4d5036a0bdc09d80030abe155c2ef81f30c46057e1e5815e8c47177c0da82f70bbb04ec33944d5990a0bde00181b50bba343c246827a836b000c2a881b484f701e407141b78de6125a0dac5df036e17540da8303036e06d40d680030aae03c45af85d503f7328426a41b58006155c0db80f10baa03b42ef814d01c6192c0da8341079e116417b81fa836f000c2ab85df04f606cc0db8c850c9613fc2c785078abe2d7a13dc5df0a0e321413d8303879e02bc1aa427b8006177c2838125190a0c642ab8ca108ba19cc314855f16be1684311868f04f60b6c1814673879e1162283c0030aae06c4325850701c5192e1e78c0c8a0f30a42ad855f07fa2d7c61c83d10c96141c23b86c88bbf000c2a885de88c30f8c5af846108d6134c16882cc8cc330341e486f70755190e5ae8c0c8bbf000c2ab865a8b9f1784613809a85170be4110828a8a77163c4c644dd990a17545ba848d8baa16ac614848d07f90d9e29d8366875f173c2ef4079875e310403c8458891b156c5f7436580ba0d920a4ca4f02922a8a1d9c48d09120d9a123c14b13f505960d886e302c900260048b5e82cb0ecc3cd40718aea13740b28071048d18ee541816b13c918d60e385bb0ae917fe05685a08bdf2a044f1816b169505960b28b0e8bd7178404d8259845234ca0afc1c703222a2458e815f169505965a58b47148627c4100825882c305940b089928993030c26445dd842e05342ea81b1164e01ca038c20100e2194c52d45db927a2dec5e3407182b201c44cc45bb89a62d7c23083e392420f8c4394569838e064422ec56919ae11722d7c3fd0ab6192a1bdc5d5185206c40d983fd06f60d362ad834d06ca139c00e802104d617ac052445d88ba2c5a12ac1910d01012e025802b04aa1ad21c8c391084d07ee62e85ba82bb276c53c815d1611042e1fe855b06c90406080810a83eb07ec58381f515fd16ae2ea8c850361143e28789c6849727c41258af08b4f071c0c88a848af700741b244c19076130442a4577832215d6668857502b205544d24575937e05ac52c453f8b3e06460c884d2842f19cc33a8687042d0646166847716bd042e0858191020a292229dc53b135a052c52e453b82ba05244e1450f8a1e26840a58a568a1f05740a489ba85430a845554507917223bc25e889a89f7080c2d743a5874a1ab2239cb1f15de0524545445f8f36177222ec4fb14cd0a86526815d136508ee4e6823b16210a6e1508a7505362a0a1f1c2c111450e8e5a58b1702c22a021cdc8c70582224a181c8dd05822262166c6bd11dd0abe5738a8102922c5a151ca050292288a031c0630af5092e0a88a90848f29f44ef815115c5087e626811d0599074e28d8972804b04ec01241af82a22a620a2c037048631fa001c003028a002c27981ae828b05140e9821f0a9a242a10fc003028a23940e9821f1a6e117c481421f828a074c2ac83a2828b0514232821e846721ec2cc8876843f0514001821f000608cc0d78d37117223bc47180e50ab2226a119c54d035d087e22e88e683a7000c1f141af80060f8c0a2c24b0a1d04ae2a6887681e7166c4854025845e0ccc0128d16800704ac2ac89370a9a0cdc347812b126e) (ReplayFast.packedGroup 6 0x8c6338c6b068e0bf418b4023804615bc08c8125005a02ec24081ce804715bc08c81010db600dc27b834906960d5c1ba8427004600f465086bb19f2021c5d8823904520d1c295863d00961f4423e87d480e300342b78119021a10cc038812301760c441a1831d07ed02ee09e819701c6015c63380bb032319641378510827b0404650841d0d760fdc5b68317017634d411c82fd0a2a149c10583690c7a00f4025412386660bda038c56f0232040436d803709ee0d441a4834b06ae0dd421382f7004600f465086bb19f2021c1fb8bb10472090c5b6863d0095003621484b90a4a131400684bf16320da40c8856d0a4a1314294835d0a5a12e42148123070e139420e85d704921784188807102790926633824f049a0d1a0c8c3050866064412484f104aa15fc3358bc104d109361f5837504990b8e66482f505c61e043ba86df0f0d088e3c887890f3e1dfc2a18222830b1e643c4847f0e7504f63e987cf0fb6150c5eb41318c5e0612091c427189e0d3c20a813d0262048a199c80f0fd60d4c3ff432d884e175c02b4329921e11fc479406780ce13fa191c47b063f11dc3f9431d93aa017a18accad07f90c1e2a4874c86070b042524195863a1882061c3130b95017e0cb8195018603ec07c801900be028a17fc08b08550bde3f58817100a1ffc3da84f107dd080e13f8b5e81c30e64213404b8426190434683730406012a033c19b0541008606f80e10042019a177c2e507ed019e0338356812317cc04842ed8ec20b8e23e876485bb0bec36f42cd8eae12f43a642c38ee20abe0b2877285470bfc39f82fb0e7903d6254857f0a8a1d22049c48311e1024660680910126015c00c805f01e90a46299892e851b100465580d706cd07060e087d285171e9418487e085071f8c13fc77b0fbd09ee1b385670d0101c61a185c900e109a6134890080e301c42ea847284d31b7c4b684b112f909562788945129a255c44083d70dcd093e18b8b96849324d423f893a848f12140de42458baa038406f8c8500be006416880a300ad084e677818703062862108c0e50e99082618986a107ed081e47e80d910ed06d62c6832c805b06d43e787b30d121f4c01687da83ff1b740be86848187148c0c18189018505660ac8a2c83ef1f2418f87bc8393120c4a44195839206540c4819d143d07260e4850315ad07260be81871449065e606819700ad07063ef84010fa906e624184810f0506de1378344836b0c1c3d941af8bc211ca0c8c7eb03221ffa0cbc0f9190203ea0c8c80f0dbe205a0c2c7f909521ff20c0c1750a5d05ee24a81c8805b112c0164105820a07da090c54704fd03260648383024105de0d281c282cb16543b741618aa2104a0afc003038501d606a807482b327fc0b48994826f1a943ef413189c6137c369411382962772084c201050617dc16140f193f606bc57c40ef8f7208443e1400980122baa076c7b30fbe0b043dc40c3955a26d40a58aa0818316643f140bb8b022e9205bc077096606140cb869302fd01de32781610c0501c60388077062a2aaa05ac6bf0fb1029627e851701863362041c2a3145901de0c0817b153d01c658f8ac102ee2bba031c2471655017632989a702b2296a004cb1b0296279a002c1130da20ca419187b680070014001855f0aa2071a002c0030abe00241e5800480130024002805d0a7a1994227813880bb0014004805d0926300202ec0030aae0014001805d00c632142a88cbf091e06442c3405d8006001424b8063190a1544650856900ba0b945af81910a75017600283d1092e00240018063190a1544650856908a6017418680b501060ff464d81ad16be1b2414f80a50a75018e00180050aa2018c614848f0a7d018e0028009092e114c001855107a6018c2ea825500ee024a031c00507a6002427c849708a6000c2a881b3036230342c28063091a0952031c3fd06820c3413682fd00e20eb409181fe800b000c2af80030aa2000c2ab8063024a02dc0988b5f0d4a23f400280bb027631e205dc87701b2229c14a80030aae2d7c17a88c7063e185a05ac55b06c9018e0048003016a018c2ab82d10aa213e405d8ba10c6a0b4416e4063800615440018557016a171405a806319520acc00180b500c616bc1d240b58012000c05a855705a2154427c80bb018203b42dd868081db175461481b303620ff461c82e304d103062c28008817714641e683c919b102de5dd8008816b02d42ea80090006155c2a880bb0a7e2e7c03bc4f9181e117c28d8077188102d60018009016a155c2ad80bb185202dc1fe40bb8aa2155c2308680816f13e42c281b1036602dc186833317dd02de27c81b10366303c1a0826f06f60bf205ac1b1036602dc34e845f00e6089433040a58d1e0b342d084c105160e6a038c5d5185203842d583fd00ce09bc1a6402f90ee0be4463400980060024017804301da177c0528071005e02d40cf81b8816b000c2ef802f01da010c00481b507a20a32038c0030aa2000c0178071034e155c0cf85e10622177c2ea80f10926084c26a40718bbe000c01780ed0086002403880a5881602d2038c0030aae000c004802f01de17542ef831101e201c40d680a5042613fa052c0c11a0218a462340718006002401785d50bbe0c442f080f1055e038c060839107960642017c5df0796002405280030622157c017824500e2)) (q (ReplayFast.packedGroup 6 0xb843b640258ede0b043a34021879224dc0b383db0d420cf41ed854d0ab200942a6818500420f2c16a418582ce000c3b8402187b615340b28559030a0ec45e2866f0042166c07a88fc830b0f6c2a6816e8303155c485416f8b36231a0b3c51f1776164c19b830c82cb312c2ac854d0aae05945dd851f0b260c6419b82f50aaa224c012889f114a227424d83d705a6218a0b2c1650ab222a20b2c54d0ab205942cd88a682cb15642ab85390e990586437889f0582242a0a4c54b1a3904f62f0813d0ee1051e28b8b8e827b178409e82fb0ead04f62f08746826306d4049412d8ed204a63b985990edd048e03d83f6821f03545ed410d82c2105a080c385041903ee250814681f3000c3a340f5888a2ffa077c347095609d2070c0570d1502a6004849680ff2e3403f80a881bf040c64e82c481a305bc0b38ce2804b009442540c38456089a052c78f078e0d22046c59511f90196032808d1235024e195851303021f32038c48f0011019623d8475121d008e0118328806b043c494402f89fa2e52016c1f7064a19743e44005836a0012013cc9b0bae24f2012c8411076039442a400d825e150c14b82fb0afe009c33184d718050026004800d089e00943b340098012009401785590aae15345d683cb066e00b43b78471006900ce3b180330ead00c6166876e805f00943b98025079620a2012c0030011008601788b6801300840068025001215342278559071900260068009089e22fc010c025004200c439b4021801a0094004802108a622dc2a6855908a600be12f88dc8043003422980250012017c2ab844f028610a401e802119fe189430a802f0faa0a342a687de805f00942ac800d004a002401e802119fe189430a845300be155c22781430852153420d802f051a229a02fc0a5196900be67f862b178a0394017850880431f4c2ac855707be09c43158bc5004100f63e1855708ea22f2019c2110edd0086436889d185622ea004c00d08a6113c00487670fae303c27c8cb510e2209c19c88f711ae036404580208013002439b8025001200c62ab84750ec900260068025089e114c6078cb50aae1564214803109f21f4c3e7803d0a9a01c40e380088063155c0948c0f00be00c4019847511a900ce094838b01162d4431385fd05fe00cc0498475120d017e23a88f480630f64607881b10462d4431386250bfa18542f2805f00620d445c08d2d05ea15640eb881d052a0a92012c00d089e00940328767001a0094032873708f61dca032c0650186113c3eb40c380ca113c48d848301a10236240890280cb114c03287d30f861f3c67f812d07b210bc3d9406588f6114c470890107b204a45a8887b085e232a012c00d089e0194012876708f61cda012c00d00ca113c229808d0186235c22787d7089e21c42278453181e209c04580d909f2009419c40d18796239a061c00d00ca11ec23b80bb87961f42049c4f9170201c417a8cb513860f9424c408d801a113c35988f680cb113c22980650ee501c63078c910701019660787e31202246c470887b106204a427a402588a6113c01280218042007c64880df00c9008663883810042183c032c99f02fa267202fc3d905fe16dc40d403d8fb61e942d187b28063206c36b85b6804b303c65a400d890a00342aa802518961564279855707960f3c1fc87430ee215c43a687610eae1db43af87650936142c11084f107120b3c01840358e9e171c3ac4025804a00342ab83cb0e6e1d8423f8764805b1e543a8878b01ca1d6a012c00d0aaa10a41e58673089a00d42ab80e106d600941e9854d175a156419f842709ca175c016832d0cfe1504188804a805b175407c80fb0186019400f82890d320ee2012c0e10aaa155c49c855918d60bd41e985170a9a2c6401e87d500be00941b5802d0232002607681c1001100b6016836680bf1ebc40887f10ff61f9c40987bd17fe182c018403d8aae155419685d501f2009403281f10a1e00f423f88af12de078c42f403d915a25640f1885a806b19cc22683cb001a1554214841d0d7600d401e8cad0aae15345d685590c620cfc64d83130d4208242a0804b89d6115201ac6bb0ab215342ab8517175a2fac17284fd09ee14a401a87e10516012c0984035882a00d2025c66b0bfa012a01ac21307ee1a342b18290805b0fd41f981490da900960688c6104f50036006877100060094016827f001a00941e58092805b1544006802507960b2a012c933001b003401287730aa20592012c003004a00d41e5802c80971f443e787a509e2176201eccf901c100d60068507004b1544006c485001a00940de82ae804b0034141800d006a16541e58024806b0f2c194402d84fe165424188ee804b12040e4400d8aa600b40068673079e0f2c1e883d30852012c01e802506221dcc038805f036600d410a86ea80bf0d0402f82fd011901c63af81250b1e1d1c3b182db0ead017e18c8341107a0a8c3a687630eca34643ab4025804a04ec664874301c20bd418b8357094e153c15880f50cd62f0417687990eaa1e2401887a0807b10a425c84c50079012e1e783cb0ade12e4262822305c61d7c3a387630ed60b743ab403d85da088a016c00d07960bb40c2400d8aa60032011c48109062392006c485037a19cc1e783cb07a20f4c006856f021a0464038802306220d0c0fd80c300be06bc0e980ee8047) (q (ReplayFast.packedGroup 6 0x47c07881c5090a2e2c2ba80fd003601b401c80cf00560a9c0c783f501d2170c303807906de0dc434a825d0cf60d24052855113ae1554101403994a605444db402b803608f405c802b0d8e06a464581c31716071408f8575090a03c42b3803b02a226dc01c89f90b5a18740ee4039847a02e401586c71916006c01d8151136e054c0d48b8b0aea070c08f80f10ace03f4653803914fe080416385f50b720fd4083403b847a02e401586c70352070c07e8c8b0036294c067803b031e039a01dc01b135e055c125823d017200ac3638c8b14a606a45c585750386047c0788567038a121407e8ca70b82170c2fc860703ba1a5401c8a7f04020b1a01ccc2d04820992015c01b047a02e4015815f047a044408e811f14a615d4078818d0ace000c3dc85530fbd00ae00d823d019a05440158111023a047c4db857501e206342b380df01b2000c3e9402b847a02e40af401b847a02e40af823d003600a600181c4803703f411e8111154a297c4e2802b019600ec07585c30c0e047c078811d0aea05a412580290072006a01dc23d023e03c408883f5154900e610081fd15ca00e456f4029890a012403c401b81fa08f40888aa514be271401580cb01d616fc0df803b023e03c40b4824b00520edc64a836f04ba1a542eb83bd03da1e3c1ac83490272196400d80190a3a014201cc24319ea30045a1402b81ae021411e8151054e075c01580b900c21b1c01c80f1011e2a9406582a9055a15d4570811d189a130c242836d00d21584026408f81ae0214015823d00db02e40d28964807308f405c811f007205dc552403980c21b1c01c82a90ae9018611e81a903d500e611e80b900062e2a015c0d7010a08f40158b7f01e100ae0a880d7010a08f401581fb00722a941fa815101ae021411e802b03f600e4552811d054e18b456f86a90156075c2d985bf1832023c57d4039834e0182015c00302a2021406b8575047a07ec1048c8b154a0aac57086a900da02ac0eb82a7194e070c08f80f1005616d404c825303e215541a3402b82a20aac57080ab0072075c153808501ae00ac2de82050b6609e40e94209810a035c10441d383a62bea0fdc1fb010a035c11e811d02be0214104c0c7047907ee04280d70d8e08f406380d7010a08f40a8857505522a94088815e83af075c0ba80d7010a05440f5c23d01720a9c65381c3171604442ba8aa505560aa457086c704da07aa0ebc0d7010a0544354817503ae07de0cc8aa483af035c0428b870479074e34a83f1096d018611680611715073e1be8356821f067c08741cb8d721f8a0dac905090224920d7c199147905ce241847f0f310026249800882df0a241128d3c801b10c4006416799ea263a02fc0030ec500f62a680219896008446488c702de0e7c02f803d0f860fc42ac85210ce207140648167082a0b5420884030425059e0e2816700ad032627c80c882cf07141f8897f17ea318413d8756807b0614463816f167e1d5c46187c3073e22ec1eb840108ea111c0b988bf024212e4328842503ae071433e835b04350086010803d02ce22e45b78185892601c201ec16f189611fc3e14021917e05bc0108c4b08e211d43e24021917e008401e416f8aae22f20b3c16f118104d62ae8077833a01da092c16d07ed038611082f9052e162206ec32117be1f8a064c0bd0c9102a627184df017a17c2005c00b0151030e00580c28013002c0044071801601c205bc00b0191023e005821880d7002c035405580160a3a029c00b0b6101460058234809f002c09a404780161362021c00b059101060058230802f002c2654015880a084a007c23d06aa0b9405b400b809e002c33c8051001e121406e857902ce15440de81c2801f014402781cb001703742bc800b035e013c0288053030a19e402a8047001e005400b814101ba15e40208043079e0f04047845901c1011e06e8679008e04942218449089623e41e786f8808f011c02081978a320e541e24125832e121400580dd0af219e409281bd0d2104960cb81cf0016061409280dd0cf21544314855f036a1bfc34f87190d8a13c409d854305b21b320cbc1cf001603742ca81971242154404e41cf8016061406e80410086195c20e861109061a5c2a885950e1d06d606e85950017002c37a41b3830628ba0cbc59701b906160208043036206ca0b3c00b032e0372070c60d06a9002e28b80dd0cf201040218185090a155c1e58bad0016059c07081b3036a0b9434583f7061215f432b86ab083a00ba070c1670cf20614242855700820f2c5d6800b002e0054021813f01c1059e33c8185090a155c1e58bad02ce002e19b800a836b01440278017002a0104021805300aa050432a800e813b02743ec41858a9a061406ec6f1002e037400a81cf027e06d20e7c0030cf1072628b84e681bb19e40018051009e014c02a81cf094603746498b3508a20c2c2c540dd8cf2073c25181c900a2005c06e804f0386010402180550d1602dc20e844f08a218441ea41cf8392014402781c30082010c12841c989f206d41728584836b013c02881c30367010402180e0835f1bc42cb86e4832f1bd42ca86ec830b1bb42cd86e4800b00140494167809e12b20b2c4c711c102360468900813f120c23c897a807f339c0c1803e8043008419e809e804b0594010854d17760b9c2aa8c4b05ea000c3a180250eae) (ReplayFast.packedGroup 6 0x2362a983470b3a0d0a035c047001200dc11982d480ab00dc07c4009806e03e402381c50aae153420882d50a3e2eb406482d10ab218c40044037804a011c02a8037124224c4035876e80db118c237891a80d7000c2378062806f00dc001806300aa01aa02fc05f00c501ae023805f8aa206d4234846f121d00de02380550c26011c02f865f0bf61d8c3af80550ee615cc3b483950aa21d941eb83ff09f22eec28c84e7006e1dac11f8121052e076c3ab8c0f0e8100de01b8c7f028a074465c405f808e04cc63d876700aa11dc3b94055804a011c02a854d0ede231c0018063024e24840dd82f9052e23f4103843f01c2321c42a83190ce101562a68055008e018c02f802512421dbc02381c50aae2eec5d6865f0822091418582e501220eca02fc04700aa018c012854d122e118c4904055804a000c2a6876e804b015403585570006009402f8764804b00943b0405f80aa01ac02f80030eae34dc238876680bf0154035805f000603942ac874c80d701540018561008e04b202ac561008e0b5402a806300d6155c234876480d7018c02381c50ac201540dd846900da12242ac806b0aae104458d406d8ab2071a035c55702c1015602a80c1008e16640358b33038a15844c0891b120209143bc80d914da157c20840558b32106402a406b8ac204a202ac06d008f06146004045811a23fa01ec03d013e2544191895c807b202418f8816803308443b14017807a2332002c005030a107c270804f198e155c21086290aa2005c0cf802b035a13b400581e906fe31bc14f8003038e04143b18a83169a0f9c5a7401787a20f4c20f8113081a01140234005830a18a42108557020e02bc2a8811302f631bc002831906862e7401c8665058500162108107022631bc0bd840d0812154420f8629015e175c2ab83d3008e011400b80050a5a02dc02a806b197211041868a410031001627084e504ee00142598030808b139402283e902021a6a022c045041e0752089ccc316de156c18a4107821e252c0054105800619da081c18715a503f60c9817d145503c60c78193143501662ea80d5050a016401c40eb875602ba05ec05703621cda05dc2b50c6501266448244802b175c05e8bb10091002600a800881170c1c3b9406d92362494231806380c615340368009039501b6004808b050601b43ed808b0fbe02ec25d8926817700243f0806d0fb61f4c07887cf01160d4c0f082830c6e155c30c87d503822ed2045c7d9017615443ea854d08fa1f8a036c0630e6e1ecc3e980090fc2150c078806d0f9e261406c86690c2a15443ea86b707d9018e03187b300121f8407887cf0fa603ac04585590a9a19a43dc87df0bca31f439b40eb8f56145c3e985570b261f542ac831907ae1ecc3dc82950fa600243f085430ae215542a687dd01da3382045c0f507c203d417a8bae80c70a0c004c08b0fb23004004808b0fb2018c600408b81e2121409980fd0faa022c2a68102811703ac3ef808b0181040e23387e281fb155c3f184850aa204da078c0f10cbe03f43f183cf0d721f6207ec54d01fa0f3c05a40fd8cbe03c61e780f10aae1f5c35887e281e303c41e487d081e31f5423887d681d71f4407587e31802113c23587d881d719442ab87d908ca1f52045c7df01162eec2ac87d313061f1a045c7df05a2145c2c987d3072a145c0758cc5005e2fac17287370f9e1e9429a828b09ee022c3ed835d03b103ae3e180e50ab21ee2074c0410add039e24981c481bf025c42a40d781ae025c42c859510ad035e479859511e10346479864711e100ee01d891a819f06740cd8a1a819b07dc51340cb80062efa058c199148902ae502899902d6290a053c14316de187a052c2b905d501c61658071011206e2051cab9033228ea04ecc6f0015026632b80d107ed024e6728187030627f2047c237195d02160b288de80d306bc55d40418796002c24983d3001604740e1854d180215441238041083e12d2029c429180201a402988fe80f30f44296806b081e15ba029c069079e02243b1404187a2125c029804107d101c6280873680db1f8422287ce80d30f3c2148c010bd9018e248807080c311342d2405d8b2e1da2028c559067d012605385190be100ee2988918807315741aa400180021aa2015c1ab0bd1006600c801d16922d6c2b28876803b0a6c282401b80ba092a00cc39d012604c42ca86ca80030004001838e8003000c00d8b73003600042ea8c290d4e2b6c57c848b092e1f62000c01b0232012400c800100361754353801d0baa0ff41bb83bd00060d8200ec48701390066614801a800301242c18003079601240158265029e0804058801b0baa00ec08180cf017a1964051825304da007401c82ab0032018c00080510cf632b41f884af01d617440f34001820a16b400081e48033006c05e80a30032046a028cb29029627e2026c3bf0a2202a41dd40498056006c05c81170352070a015c01b005627cc0a58b250172045c0af403982262c32015c02b003600e408c8582807300ac00d85d50076033c01c8217057e0aa408183a70b8217e4024804d058e07e4100814f0bc6044c300404d8056013400d40498056006c2ea803b019e00e41d385c10bf2040c154804903fa0b1c026c5671852018a024cb050296276201dc9b702962aca01cc5d50ccd00ae0018b730037000c11e80b90386)))) (q (q (ReplayFast.packedGroup 6 0xb406f8063011a179c015838f01a6019a008c061002e006c016806301be004403a838f07ed00460618061005a005c00d805501be099c031805b05420fdc0c180810022137c271826b011d020621a80df162227340598087017608ec581815d03ea02042a68c8d038e0cec5974081868a0d0c12982a705020ebc0e64011803600b406f8061002e050c02a806300b60fdc21a82a103062c444e680b314d203fc0618355083a10a4133845d00220d141a181b704a60a9c27384f703be0a740844011863207242a684e909ee00340ef833b0476004202dc01b002e00b403080550056258402d808108ba039c076854d05760032076c34506860ae413940e7805a018400d8081002e050c1aa841d0a55030e00d8017028600b4030805506aa107467c80e701aa030c07684fd03920982076c017003633e406180611a65039e00b802d00c2037c03180e707ed015601680df00c2005c00d80630baa034c02a40eb837611bc236815904ae2172073c4fd0099038e349866c80ef01dc25940b181d632843cb4049807606240ce8a0c8037038c00d804900c202dc05840e380c20614058c01b01f200b400b8063042e05342ea838f0161035e0c98199153d031e08880ca81070f2c011401b802e039c00b81c50106031c1e38c0d01f200b400b801a818f005c07c802d187e006e03081710035020e00b81c5002e031c2108082818f018c5c3809681070f3c06b404b823e032a024c02d002e018c024806101be038c1c78083030e00b400b806303fe1b3c2ea838f01c500c64748483124900b601980e10aa2014200bc0030eae014400b80198aa2038200bc0030a9a1dbc2ac80188027000c028400d81e200f406380f1020a03b42d080f505ae1a3c14b800d09a6155c0b08013005a0f8c5d6804b0632005c01840f196be009408280ed08f6134c002848102c1031e1cd868e809700140b0810501da012c2408b5e816b0f2c012409192162d7c2ca8090814f0684053403b833600ea025c03d00950036097800d05f60a5c26884cf05be1814666404982ea0122046c08d163e0674516408d831216a200ec01d0e8d017e2a6805e811310d412c4071811201c404684470169010e24a80c70706174c021821e819b1fdc4af8483128502f605680368163062c0bc8684813302c4564405180a21d9204bc0f1019901fe3048adb032628ca028c0330ee6030402e80330ee60f2c23e8760806715642a68032809701445d640478ab2038201ecbad066e15642ab8047007a002c5fa83350a9a0f2c32c804b038e03d4543806280972eb42c88047079e0f4c58c8337066a0f2c32c8559007a002c247855717ea012c031805780ae0b9404c404b8e6e02f432b857d05dd00f60258bad066e15642ab8c21008e00f42aa85cd092a0f3c1e5849306d2108404b404b975a0cdc023803d0ab215542ab82e50796173424a8c2106d2012c031807f0afa124c04fc10107a20da204bc0d7020101fe23f809e808f153416a854d007a2eb419b8469008d00f62ab80f3120a00f42ab807f066a312c013882480ff00f42ac85550a9a155c5d68591066e209427e802f079601fc08c884d113e242403188e503c6025c0e38161146d046630d8b8307d100f62ab854d1272145c2ac8555113e2424426821d09e6018c193890b113e05844378295060600f45e184b904fa31d448340f38a9a155c07985570121041e28d84fd044a13240b7410182020a1c5664101850e0fec5b4403b833206ca004c03b02ea002423c86e0807b143412d4009801200f2068c00901a10216004808480e3002403840f9801204f207ac00903e50396004824681c30024161409b8012026a06fc0090bc10046004801081bb00245b640d98012261a06bc009061d032600488de818300243b840b78012115a05ac00912d1027e00488f081230024486408d80122502037c009123101b6004831680d7002422d406180120c4202ac123027d00d60dc81730f1100861e5861e802f008402a80351272005a010c2a7030200840308475071901866258062804324e401083cf119900d62ab890b175a0c64310876e805b00b421e803108763462018c061006a00c2030c3010ea500d621e805305a900c62a183d7099a0a5c43b402d91b2002432d8009005a0fc424281bd058500b60128035005a0a6423e83cb115900b6009854307ae00d401680310ea60c0422484cc806300d40168621006100d645a8815032a1b0a009c68f0b2a00d4030831b00261b0a030c03505f60f5c2a1838d0862145c26683190b2500d617d859b05aa15c40308555006a01540a4825f0cd203d2030c59516bd01560308146808f002405a40458012035c06f403b801200ea01bc0090089009632d8009806e01ac00480030aae0094437806f08ea018a01bc0550012011c352400980d6000c0318009006e04ac02a400980121634036808c80df002401b8870809b01340c8400980d6000c037800907ba0236023803710e501be2a6804705aa018c01b800908da21aa035c0370e8d015601b887a80130e546008bbb0b020b4400485191a6900261ca800900aa2eec035808d0c8a0372035c05505a2300467c806b177616041ca85510a9e15ac1bc8519032e098c037408d872a3004004805517761604035808d008e071401b849f0aa2011c3ec809109022232048c047110d) (ReplayFast.packedGroup 5 0x322c5bb84350146002c008800d19a6059a005c1a3038a03145bb800b00f2059a005c1a3006a0a242a98346800b06140028027084100166618035000a0f2c0318001194e173430f80db092a0f3c05782b3039e044c005805301d2153c04f802b0a5a107c27280dd1a66026c05680cc801700d400380110015004e01580e1010a111c01b400b80da026c05e40058016157c002400b8016004c072802700a2255429b401380160f2c35d80008017002c00980628017002c01381b08027002c0c280530cad002e0058185009e125c00f811501ee0cc4009400b80020f0c00540278276001a00dc4fd044a041c1448027009a09cc1a183750021002621c844b11ad000600d8001005e018c004818f032600ec5df8111022e025c4fe815500660382000c063000215442a680828013002401ac03d000d00260008063001215440414009806a0004031803f012200141e58008806b00bc2e68ca7056600d201fc06308fe0f2c0684033807a00ca01ac00100c6001c2ac803f008e00440248c690aa20614685809700e200d2024c00700c600fc02380110ab21544032404780da026c06b8a22807f001c60a802f0172028403e82f100da154c008402f80c6006c000803b00a601fa00dc0070bae006c179804d09b60bc4017806c80770614000c03b0baa00fc04a80d9085a0e3c05b80010ed20714243803b022a0e0c086403f81b202dc06c81c500c610b403f403b81b2018c0e280b7085a1a9a00dc22f0151005e024803b142e061c556401180aa08a400b800d038e006c0088063007e011c0258cf71479012e0ce81891455011e08782f2807f01a40ce819b1425006e00b81c7001a012c2ea805500c6011c5b9801b007d011e02a80630096175400b81c7001a2a1c08b80cb008d015600180548097012c023405589e60382025c017038e0034114800300c6012c0e2805501ba006c22e8a87016218e202ac0630d020e3c07e81031441012e0c2800300c60c6400b81c7001a015c02a81990096031c02c859e80af000c00b81c7001a0e3c00d857480ab28fc501815502da288406e8a3a80972afc525815502da2a7406e8ab8808f00f40704015802a0342022c3190072175402b402d824a195a011c5590049006e172838f0111005e2ac801700c6006c2af80228037156405a40178006011a00ac3b50089004627e8014800f005c00881c5003600440c280a7005a012c06d801719f2050c03080df0b9a032c08880070c52108a003c063000e2dbc02a4007800e016c0cc8a4d02d626ca02dca0502d62662003cb6513e22d8c5488a43000e2b1a02ac10b06c500ae06780988023004403080170036)) (q (ReplayFast.packedGroup 4 0x43c0148185079e0f2c002861f0006018c004802a8023010c00081c5194e01045f3400f801e017c012400f830a009c04e80270002001c0088003079e014c2a88063082a004c007817f0be6005600d83468027009c00180010aa21054031838f0025004600380110002071c006806d01360e8a004c00900de10dc0644013803a00e2000c027003e004c00b800719a600bc04d800300020714031854d002a01ac15b86a307920ea404683f701f6210c052852b02ba058c0758030802b004c00f8007004e00bc0018001038a00541aa8d250be5007e017806c802f00040114013990a009a000c5530006004c00040158006018c00a801f0c72005c04982e50059007e09a8354802b00bc001806300f601cc0a0803901aa0072009c185003e004c197802f0006018c00a82b70d46011200ac01f00260cbc24e802f017e0b942ac800300c605c41e580150065004e001855900c6061401b80c707960f3c30f8012806f000c017806307960adc35d80770baa005a019c09b015500be2a98011000d009e0018000803f000c00f8000803b06240cd80e28033030400e805d000a00640ad801c803300742c68018803b00d43b9400b8016001c63980db018a2bd45cd82930c9a059c65c80350006067c00e82bd0115007e00281428017001c0d18063018a) (q (ReplayFast.packedGroup 2 0xd40074001800a009c00481a3000200d400a4005813600140098006800b009c00481a3000a0712003c0270012068c0038063038a00d400582e9000203bc0088ca705ca043c62881ef0146003425f8c528027009c00481a300420712005c007004e00240d18001006a0d1c172800b0512026a004c001004e) (ReplayFast.packedGroup 0 0xc80010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18461 : (runProg 6 (evenMask 217) (s18461,get4 s18461 0) p18461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h90 h96 h104 h106 h111 h120 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18461 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5026,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z987 4),Z6888,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2245,Z3594⟩,⟨⟨(R u65 Z218 65),(R Z5372 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1205 u56 56),Z7118,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u47 Z2420 47),Z4050⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1510,Z7400,Z1510,Z1510⟩,(R u117 Z2785 117),Z4510⟩,⟨⟨Z711,Z6213,Z711,Z711⟩,(R u68 Z1860 68),Z3204,(R (R Z4849 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5102 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),Z6921,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R (R Z2344 u105 105) u111 111) u125 125),Z3732⟩,⟨⟨Z328,(R (R Z5435 u32 32) u96 96),Z328,Z328⟩,⟨Z1305,Z7179,Z1305,Z1305⟩,Z2581,Z4114⟩,⟨⟨(R u68 Z592 68),(R (R Z5635 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1567,Z7449,Z1567,Z1567⟩,(R u117 Z2847 117),Z4598⟩,⟨⟨Z733,Z6735,Z733,Z733⟩,(R Z1945 u40 40),Z3331,(R Z4897 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5222 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1104,Z6992,Z1104,Z1104⟩,Z2363,Z3803⟩,⟨⟨(R u68 Z372 68),(R (R Z5514 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1398,Z7248,Z1398,Z1398⟩,(R u120 Z2698 120),(R Z4310 u90 90)⟩,⟨⟨(R Z647 u78 78),Z5707,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1601 u96 96),Z7580,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u57 Z2951 57),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨Z793,Z6769,Z793,Z793⟩,Z2016,Z3428,Z4965⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5311,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1157,Z7068,Z1157,Z1157⟩,(R u47 Z2404 47),Z3868⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z5597 u32 32) u96 96),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1473,Z7328,Z1473,Z1473⟩,(R u117 Z2744 117),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z665,(R Z5766 u106 106),Z665,Z665⟩,⟨Z1787,Z7749,Z1787,Z1787⟩,Z3052,(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨Z917,Z6825,Z917,Z917⟩,Z2147,Z3550,(R (R Z4989 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5034,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z6897,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2273,Z3620⟩,⟨⟨Z243,(R Z5389 u90 90),Z243,Z243⟩,⟨(R u120 Z1212 120),Z7124,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u64 (R u47 Z2460 47) 64),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u4 Z561 4),(R (R Z5620 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1520,Z7413,Z1520,Z1520⟩,(R u117 Z2789 117),Z4522⟩,⟨⟨(R u47 Z715 47),Z6513,(R u47 Z715 47),(R u47 Z715 47)⟩,(R u53 Z1874 53),(R (R Z3208 u125 125) u128 128),(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5120 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),Z6934,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2348,Z3739⟩,⟨⟨Z333,(R (R Z5441 u32 32) u96 96),Z333,Z333⟩,⟨Z1347,Z7191,Z1347,Z1347⟩,(R (R Z2608 u113 113) u122 122),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z603,(R (R Z5644 u32 32) u96 96),Z603,Z603⟩,⟨Z1571,Z7470,Z1571,Z1571⟩,(R u120 (R u104 Z2897 104) 120),Z4624⟩,⟨⟨Z739,Z6739,Z739,Z739⟩,(R u104 Z1952 104),Z3341,Z4923⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5236 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1122,Z7038,Z1122,Z1122⟩,Z2367,Z3823⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z5519 u32 32) u96 96),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1429,Z7261,Z1429,Z1429⟩,(R u120 Z2710 120),Z4378⟩,⟨⟨Z653,Z5722,Z653,Z653⟩,⟨(R u65 Z1689 65),Z7688,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2955 57),(R (R Z4793 u78 78) u90 90)⟩,⟨⟨(R Z809 u96 96),Z6781,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u120 (R u104 Z2059 104) 120),Z3456,Z4976⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,Z7072,Z1165,Z1165⟩,(R u47 Z2408 47),Z3876⟩,⟨⟨Z515,(R (R Z5601 u32 32) u96 96),Z515,Z515⟩,⟨Z1487,Z7344,Z1487,Z1487⟩,Z2753,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z669,(R Z5788 u106 106),Z669,Z669⟩,⟨Z1816,Z7823,Z1816,Z1816⟩,(R Z3076 u59 59),(R (R (R Z4831 u32 32) u78 78) u96 96)⟩,⟨⟨Z944,Z6835,Z944,Z944⟩,Z2157,Z3569,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5048,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z6905,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2289 u106 106),Z3677⟩,⟨⟨(R Z279 u78 78),(R Z5416 u90 90),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u120 Z1224 120),Z7133,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2493,Z4080⟩,⟨⟨(R u68 Z577 68),(R (R Z5625 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z7424,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,(R u53 Z2821 53),Z4546⟩,⟨⟨Z719,Z6673,Z719,Z719⟩,(R u117 Z1905 117),(R u123 Z3255 123),(R (R Z4867 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5126 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),Z6941,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2354,Z3775⟩,⟨⟨(R u4 Z345 4),Z5487,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1364 u59 59),Z7197,(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R Z2634 u59 59),Z4162⟩,⟨⟨Z620,(R (R Z5651 u32 32) u96 96),Z620,Z620⟩,⟨Z1591,Z7490,Z1591,Z1591⟩,(R u57 Z2916 57),Z4690⟩,⟨⟨(R Z753 u111 111),Z6749,(R Z753 u111 111),(R Z753 u111 111)⟩,(R u104 Z1966 104),Z3357,Z4936⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5240 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,Z7048,Z1127,Z1127⟩,Z2382,Z3837⟩,⟨⟨(R u65 Z415 65),(R (R Z5587 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u90 90) u96 96),Z7295,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,(R u53 Z2725 53),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z657,Z5730,Z657,Z657⟩,⟨Z1712,Z7707,Z1712,Z1712⟩,(R u123 (R u121 Z3028 121) 123),(R Z4804 u78 78)⟩,⟨⟨(R u65 Z843 65),Z6788,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u120 (R u104 Z2073 104) 120),Z3503,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1176,Z7082,Z1176,Z1176⟩,(R u47 Z2412 47),Z3881⟩,⟨⟨Z538,(R (R Z5606 u32 32) u96 96),Z538,Z538⟩,⟨(R (R Z1498 u89 89) u125 125),Z7358,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u53 Z2761 53),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z675,Z5815,Z675,Z675⟩,(R u4 Z1833 4),(R u57 (R u53 Z3110 53) 57),(R (R (R Z4836 u32 32) u78 78) u96 96)⟩,⟨⟨Z968,Z6844,Z968,Z968⟩,Z2189,Z3575,Z5009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5060 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z6912,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2295,Z3713⟩,⟨⟨Z302,(R (R Z5431 u32 32) u96 96),Z302,Z302⟩,⟨(R u57 Z1248 57),Z7163,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 (R u53 Z2512 53) 57),Z4094⟩,⟨⟨(R u68 Z586 68),(R (R Z5630 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,Z7435,Z1553,Z1553⟩,(R u120 (R u117 Z2835 117) 120),(R Z4580 u106 106)⟩,⟨⟨(R u47 Z723 47),Z6721,(R u47 Z723 47),(R u47 Z723 47)⟩,(R u117 Z1914 117),(R u64 Z3270 64),(R Z4875 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5208,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z6977,Z1076,Z1076⟩,Z2358,Z3784⟩,⟨⟨(R u68 Z365 68),(R (R Z5510 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1384,Z7238,Z1384,Z1384⟩,Z2666,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨Z640,(R Z5670 u106 106),Z640,Z640⟩,⟨Z1596,Z7514,Z1596,Z1596⟩,(R (R u57 Z2929 57) u59 59),(R Z4749 u78 78)⟩,⟨⟨(R Z757 u111 111),Z6764,(R Z757 u111 111),(R Z757 u111 111)⟩,(R u47 Z1995 47),Z3422,(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5246 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,Z7057,Z1137,Z1137⟩,(R (R Z2399 u78 78) u106 106),Z3854⟩,⟨⟨Z459,(R (R Z5591 u32 32) u96 96),Z459,Z459⟩,⟨Z1469,Z7302,Z1469,Z1469⟩,(R u53 Z2736 53),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨Z661,Z5744,Z661,Z661⟩,⟨(R Z1762 u106 106),Z7737,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u123 (R u121 Z3038 121) 123),(R Z4815 u78 78)⟩,⟨⟨Z873,Z6802,Z873,Z873⟩,(R u57 Z2089 57),Z3538,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,Z7097,Z1180,Z1180⟩,(R u47 Z2416 47),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨Z544,(R (R (R Z5610 u32 32) u96 96) u106 106),Z544,Z544⟩,⟨Z1506,Z7388,Z1506,Z1506⟩,(R u120 (R u117 Z2781 117) 120),(R Z4476 u106 106)⟩,⟨⟨Z707,Z5836,Z707,Z707⟩,(R u68 Z1853 68),Z3158,(R Z4841 u78 78)⟩,⟨⟨(R u4 Z978 4),Z6865,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2204,Z3586,(R Z5015 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5027,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z6890,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2248,Z3595⟩,⟨⟨(R u65 Z219 65),(R (R Z5376 u90 90) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z7119,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R u47 Z2421 47),(R Z4058 u90 90)⟩,⟨⟨(R u4 Z554 4),(R (R Z5617 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1517,Z7401,Z1517,Z1517⟩,(R u117 Z2786 117),(R Z4514 u106 106)⟩,⟨⟨(R u47 Z712 47),Z6273,(R u47 Z712 47),(R u47 Z712 47)⟩,(R u104 (R u68 Z1862 68) 104),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5115 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),Z6922,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R (R Z2345 u111 111) u125 125),Z3733⟩,⟨⟨Z329,(R (R Z5436 u32 32) u96 96),Z329,Z329⟩,⟨Z1311,Z7181,Z1311,Z1311⟩,Z2582,Z4118⟩,⟨⟨Z595,(R (R Z5636 u32 32) u96 96),Z595,Z595⟩,⟨Z1568,Z7456,Z1568,Z1568⟩,(R u117 Z2848 117),Z4602⟩,⟨⟨Z734,Z6736,Z734,Z734⟩,(R Z1948 u40 40),Z3333,(R Z4902 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5232,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,Z6997,Z1113,Z1113⟩,Z2364,Z3806⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z5515 u32 32) u96 96),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R Z1415 u32 32),Z7250,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u120 Z2699 120),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R Z648 u78 78),(R Z5708 u106 106),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1602 u96 96),Z7586,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u57 Z2952 57),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z6774,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z2022,Z3430,(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,Z7069,Z1158,Z1158⟩,(R u47 Z2405 47),Z3873⟩,⟨⟨Z493,(R (R (R Z5598 u32 32) u96 96) u106 106),Z493,Z493⟩,⟨Z1475,Z7333,Z1475,Z1475⟩,(R u117 Z2745 117),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z666,(R Z5767 u106 106),Z666,Z666⟩,⟨Z1813,Z7750,Z1813,Z1813⟩,(R u64 Z3069 64),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106)⟩,⟨⟨Z935,Z6829,Z935,Z935⟩,Z2149,Z3563,(R (R Z4990 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5035,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z6901,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2274,Z3647⟩,⟨⟨Z248,(R Z5396 u90 90),Z248,Z248⟩,⟨(R u120 Z1215 120),Z7128,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u47 Z2461 47),(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R u4 Z564 4),(R (R Z5622 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1535,Z7418,Z1535,Z1535⟩,(R u53 Z2818 53),Z4526⟩,⟨⟨Z716,Z6515,Z716,Z716⟩,(R u53 Z1879 53),(R (R Z3209 u122 122) u125 125),(R (R Z4859 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5121 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),Z6935,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2349,Z3741⟩,⟨⟨(R u4 Z335 4),(R (R Z5442 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1349,Z7192,Z1349,Z1349⟩,(R Z2609 u113 113),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z607,(R (R Z5645 u32 32) u96 96),Z607,Z607⟩,⟨Z1572,Z7479,Z1572,Z1572⟩,(R u120 (R u104 Z2901 104) 120),Z4646⟩,⟨⟨Z742,Z6740,Z742,Z742⟩,(R u104 Z1954 104),Z3351,(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1124,Z7042,Z1124,Z1124⟩,Z2368,Z3830⟩,⟨⟨(R u1 Z389 1),(R (R Z5520 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1430,Z7274,Z1430,Z1430⟩,Z2716,Z4386⟩,⟨⟨Z654,Z5723,Z654,Z654⟩,⟨(R u65 Z1692 65),Z7693,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2956 57),(R (R Z4798 u78 78) u90 90)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z6782,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u120 (R u104 Z2064 104) 120),Z3458,Z4977⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,Z7073,Z1169,Z1169⟩,(R u47 Z2409 47),Z3877⟩,⟨⟨Z517,(R (R Z5602 u32 32) u96 96),Z517,Z517⟩,⟨(R (R Z1495 u89 89) u125 125),Z7348,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u53 Z2758 53),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨Z670,Z5795,Z670,Z670⟩,Z1817,(R u123 Z3086 123),(R (R (R Z4832 u32 32) u78 78) u96 96)⟩,⟨⟨Z964,Z6839,Z964,Z964⟩,Z2159,Z3570,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5054,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z6906,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2290 u106 106),Z3707⟩,⟨⟨(R Z280 u78 78),(R (R Z5418 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1229 u96 96),Z7141,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u104 Z2495 104),(R Z4082 u106 106)⟩,⟨⟨(R u68 Z580 68),(R (R Z5626 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z7429,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2822 53),Z4550⟩,⟨⟨(R u47 Z720 47),Z6713,(R u47 Z720 47),(R u47 Z720 47)⟩,(R u117 Z1909 117),(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z4868 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5193 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z6942,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2355,Z3778⟩,⟨⟨(R u4 Z346 4),Z5502,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1367 u59 59),Z7198,(R Z1367 u59 59),(R Z1367 u59 59)⟩,(R Z2635 u59 59),Z4186⟩,⟨⟨Z637,(R (R Z5652 u32 32) u96 96),Z637,Z637⟩,⟨Z1593,Z7491,Z1593,Z1593⟩,(R u57 Z2926 57),Z4706⟩,⟨⟨(R Z754 u111 111),Z6754,(R Z754 u111 111),(R Z754 u111 111)⟩,Z1975,Z3382,(R (R (R Z4939 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5242 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,Z7049,Z1129,Z1129⟩,Z2388,Z3839⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1445 u96 96),Z7296,(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R u53 Z2731 53),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z658,Z5731,Z658,Z658⟩,⟨Z1729,Z7708,Z1729,Z1729⟩,(R u123 (R u121 Z3029 121) 123),(R Z4810 u78 78)⟩,⟨⟨(R u65 Z849 65),Z6789,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u120 (R u104 Z2076 104) 120),Z3527,(R (R (R Z4981 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,Z7085,Z1177,Z1177⟩,(R u47 Z2413 47),Z3899⟩,⟨⟨Z540,(R (R Z5607 u32 32) u96 96),Z540,Z540⟩,⟨(R (R Z1499 u89 89) u125 125),Z7366,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u53 Z2762 53),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z677,Z5822,Z677,Z677⟩,(R u4 Z1838 4),(R u57 (R u53 Z3116 53) 57),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨Z969,Z6852,Z969,Z969⟩,(R u47 Z2194 47),Z3577,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z6913,Z1023,Z1023⟩,Z2320,Z3715⟩,⟨⟨Z303,(R (R Z5432 u32 32) u96 96),Z303,Z303⟩,⟨Z1299,Z7173,Z1299,Z1299⟩,(R u57 (R u53 Z2518 53) 57),Z4096⟩,⟨⟨(R u68 Z587 68),(R (R Z5631 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1564,Z7439,Z1564,Z1564⟩,(R u120 (R u117 Z2836 117) 120),(R Z4586 u106 106)⟩,⟨⟨(R u47 Z724 47),Z6727,(R u47 Z724 47),(R u47 Z724 47)⟩,(R u117 Z1917 117),(R u64 Z3276 64),(R Z4881 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5209 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z6982,Z1088,Z1088⟩,Z2359,Z3786⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u123 Z1386 123),Z7239,(R u123 Z1386 123),(R u123 Z1386 123)⟩,Z2668,(R Z4270 u90 90)⟩,⟨⟨Z641,Z5679,Z641,Z641⟩,⟨Z1597,Z7522,Z1597,Z1597⟩,(R u57 Z2947 57),(R Z4750 u78 78)⟩,⟨⟨Z762,Z6766,Z762,Z762⟩,(R u104 Z2007 104),Z3424,Z4957⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5265,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,Z7058,Z1151,Z1151⟩,(R (R Z2400 u78 78) u106 106),Z3861⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5593 u32 32) u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1470,Z7303,Z1470,Z1470⟩,(R u117 Z2737 117),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z662,Z5751,Z662,Z662⟩,⟨(R Z1763 u106 106),Z7739,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u123 (R u121 Z3039 121) 123),(R Z4817 u78 78)⟩,⟨⟨Z882,Z6808,Z882,Z882⟩,(R u57 Z2091 57),Z3540,(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,Z7098,Z1181,Z1181⟩,(R u47 Z2417 47),(R Z4006 u78 78)⟩,⟨⟨Z545,(R (R (R Z5612 u32 32) u96 96) u106 106),Z545,Z545⟩,⟨Z1507,Z7393,Z1507,Z1507⟩,(R u120 (R u117 Z2782 117) 120),Z4478⟩,⟨⟨Z708,Z5837,Z708,Z708⟩,(R u68 Z1854 68),(R u64 Z3173 64),(R Z4843 u78 78)⟩,⟨⟨(R u4 Z982 4),Z6874,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u47 Z2207 47),Z3589,(R Z5018 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5028,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z6891,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2254,Z3596⟩,⟨⟨Z228,(R (R Z5381 u90 90) u106 106),Z228,Z228⟩,⟨(R (R Z1208 u32 32) u56 56),Z7120,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2454,Z4066⟩,⟨⟨(R u4 Z555 4),(R (R Z5618 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1518,Z7407,Z1518,Z1518⟩,(R u117 Z2787 117),Z4518⟩,⟨⟨Z713,Z6329,Z713,Z713⟩,(R u104 (R u68 Z1863 68) 104),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4851 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5118 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),Z6923,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2346 u105 105) u125 125),Z3737⟩,⟨⟨Z330,(R (R Z5438 u32 32) u96 96),Z330,Z330⟩,⟨Z1313,Z7184,Z1313,Z1313⟩,Z2585,Z4120⟩,⟨⟨Z599,(R (R Z5637 u32 32) u96 96),Z599,Z599⟩,⟨Z1569,Z7457,Z1569,Z1569⟩,(R u120 (R u104 Z2891 104) 120),Z4618⟩,⟨⟨Z736,Z6737,Z736,Z736⟩,Z1949,Z3335,(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5234,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,Z7005,Z1116,Z1116⟩,Z2365,Z3808⟩,⟨⟨(R u68 Z377 68),(R (R Z5516 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1417 u32 32),Z7252,(R Z1417 u32 32),(R Z1417 u32 32)⟩,(R u120 Z2703 120),Z4360⟩,⟨⟨(R Z649 u78 78),(R Z5716 u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1603 u96 96),Z7639,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u57 Z2953 57),(R (R Z4785 u78 78) u90 90)⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z6775,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,(R Z2029 u111 111),Z3441,Z4968⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5326 u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1163,Z7070,Z1163,Z1163⟩,(R u47 Z2406 47),Z3874⟩,⟨⟨Z512,(R (R Z5599 u32 32) u96 96),Z512,Z512⟩,⟨Z1476,Z7339,Z1476,Z1476⟩,(R u117 Z2751 117),(R (R Z4444 u32 32) u96 96)⟩,⟨⟨Z667,(R Z5773 u106 106),Z667,Z667⟩,⟨Z1814,Z7759,Z1814,Z1814⟩,(R u64 Z3070 64),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨Z938,Z6830,Z938,Z938⟩,Z2151,Z3566,(R Z4992 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5041,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z6902,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2275,Z3674⟩,⟨⟨(R Z275 u78 78),(R Z5402 u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u120 Z1218 120),Z7129,(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u64 (R u47 Z2464 47) 64),Z4074⟩,⟨⟨(R u4 Z566 4),(R (R Z5623 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z7419,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R u53 Z2819 53),Z4530⟩,⟨⟨Z717,Z6517,Z717,Z717⟩,(R u53 Z1885 53),Z3211,(R (R Z4860 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5124 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),Z6936,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2352,Z3756⟩,⟨⟨(R u4 Z339 4),Z5461,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1358,Z7193,Z1358,Z1358⟩,(R (R Z2611 u113 113) u122 122),Z4146⟩,⟨⟨Z609,(R (R Z5646 u32 32) u96 96),Z609,Z609⟩,⟨Z1573,Z7484,Z1573,Z1573⟩,(R u120 (R u104 Z2904 104) 120),Z4650⟩,⟨⟨Z743,Z6743,Z743,Z743⟩,(R u104 Z1961 104),Z3353,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5238 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1125,Z7043,Z1125,Z1125⟩,Z2376,Z3833⟩,⟨⟨(R u1 Z392 1),Z5529,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1441 u90 90) u96 96),Z7283,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,(R u53 Z2722 53),Z4412⟩,⟨⟨Z655,Z5724,Z655,Z655⟩,⟨(R u65 Z1698 65),Z7697,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u123 (R u121 Z3026 121) 123),(R (R (R Z4800 u32 32) u78 78) u96 96)⟩,⟨⟨(R u1 Z814 1),Z6783,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u120 (R u104 Z2066 104) 120),Z3469,Z4978⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1172,Z7077,Z1172,Z1172⟩,(R u47 Z2410 47),Z3878⟩,⟨⟨Z526,(R (R Z5603 u32 32) u96 96),Z526,Z526⟩,⟨(R (R Z1496 u89 89) u125 125),Z7349,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u53 Z2759 53),(R (R Z4460 u32 32) u96 96)⟩,⟨⟨Z671,Z5806,Z671,Z671⟩,Z1818,(R u123 Z3087 123),(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨Z966,Z6840,Z966,Z966⟩,Z2161,Z3572,Z5004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5055,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z6907,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2291 u106 106),Z3710⟩,⟨⟨Z281,Z5428,Z281,Z281⟩,⟨(R u57 Z1239 57),Z7148,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u104 Z2498 104),Z4088⟩,⟨⟨(R u68 Z581 68),(R (R Z5627 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1551 u78 78) u90 90),Z7430,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,(R u120 (R u117 Z2833 117) 120),(R Z4554 u106 106)⟩,⟨⟨(R u47 Z721 47),Z6716,(R u47 Z721 47),(R u47 Z721 47)⟩,(R u117 Z1911 117),(R u64 Z3265 64),(R Z4873 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z6944,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2356,Z3780⟩,⟨⟨(R u4 Z351 4),Z5507,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1372,Z7200,Z1372,Z1372⟩,(R Z2639 u59 59),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨Z638,Z5662,Z638,Z638⟩,⟨Z1594,Z7492,Z1594,Z1594⟩,(R u57 Z2927 57),Z4730⟩,⟨⟨(R Z755 u111 111),Z6755,(R Z755 u111 111),(R Z755 u111 111)⟩,Z1977,Z3385,(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5244 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,Z7053,Z1134,Z1134⟩,(R (R Z2396 u78 78) u106 106),Z3840⟩,⟨⟨(R u65 Z424 65),(R (R Z5589 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1446 u90 90) u96 96),Z7297,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,(R u53 Z2732 53),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z659,Z5737,Z659,Z659⟩,⟨Z1744,Z7723,Z1744,Z1744⟩,(R u123 (R u121 Z3036 121) 123),(R Z4812 u78 78)⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z6793,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u104 Z2078 104),Z3530,(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,Z7086,Z1178,Z1178⟩,(R u47 Z2414 47),(R Z3974 u78 78)⟩,⟨⟨Z541,(R (R (R Z5608 u32 32) u96 96) u106 106),Z541,Z541⟩,⟨Z1500,Z7373,Z1500,Z1500⟩,(R u53 Z2763 53),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨Z705,Z5827,Z705,Z705⟩,(R u68 Z1848 68),(R u57 (R u53 Z3122 53) 57),(R Z4838 u78 78)⟩,⟨⟨(R u4 Z973 4),Z6856,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u47 Z2196 47),Z3581,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5089 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z6915,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2330,Z3725⟩,⟨⟨Z315,(R (R (R Z5433 u32 32) u96 96) u106 106),Z315,Z315⟩,⟨Z1300,Z7177,Z1300,Z1300⟩,Z2560,Z4098⟩,⟨⟨(R u68 Z589 68),(R (R Z5632 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1565,Z7440,Z1565,Z1565⟩,(R u117 Z2845 117),Z4590⟩,⟨⟨(R u47 Z725 47),Z6732,(R u47 Z725 47),(R u47 Z725 47)⟩,Z1919,Z3317,(R Z4882 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5219,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z6983,Z1098,Z1098⟩,Z2360,Z3789⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z5512 u32 32) u96 96),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R Z1388 u89 89),Z7243,(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u120 Z2693 120),(R Z4278 u90 90)⟩,⟨⟨Z644,Z5685,Z644,Z644⟩,⟨Z1599,Z7531,Z1599,Z1599⟩,(R u57 Z2949 57),(R (R Z4752 u78 78) u90 90)⟩,⟨⟨(R Z784 u32 32),Z6767,(R Z784 u32 32),(R Z784 u32 32)⟩,(R u104 Z2010 104),Z3425,Z4963⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5267,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1154,Z7063,Z1154,Z1154⟩,(R u47 Z2402 47),Z3864⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5595 u32 32) u96 96),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1471,Z7307,Z1471,Z1471⟩,(R u117 Z2740 117),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨Z663,Z5752,Z663,Z663⟩,⟨(R Z1764 u106 106),Z7743,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u123 (R u121 Z3040 121) 123),(R Z4825 u78 78)⟩,⟨⟨(R Z911 u90 90),Z6814,(R Z911 u90 90),(R Z911 u90 90)⟩,(R u57 Z2093 57),Z3545,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5362 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z7108,Z1182,Z1182⟩,(R u47 Z2418 47),(R Z4022 u78 78)⟩,⟨⟨Z546,(R (R (R Z5614 u32 32) u96 96) u106 106),Z546,Z546⟩,⟨Z1508,Z7398,Z1508,Z1508⟩,(R u120 (R u117 Z2783 117) 120),Z4486⟩,⟨⟨(R u47 Z709 47),Z5856,(R u47 Z709 47),(R u47 Z709 47)⟩,(R u104 (R u68 Z1857 68) 104),(R u64 Z3174 64),(R Z4847 u78 78)⟩,⟨⟨(R u4 Z984 4),Z6884,(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R Z2237 u105 105) u111 111),Z3591,(R Z5019 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5029,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z6892,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2267,Z3613⟩,⟨⟨Z237,(R Z5383 u90 90),Z237,Z237⟩,⟨Z1211,Z7123,Z1211,Z1211⟩,(R u64 (R u47 Z2457 47) 64),(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u4 Z557 4),(R (R Z5619 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1519,Z7411,Z1519,Z1519⟩,(R u117 Z2788 117),Z4520⟩,⟨⟨(R u47 Z714 47),Z6497,(R u47 Z714 47),(R u47 Z714 47)⟩,Z1871,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4853 u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z5119 u32 32) u96 96),Z35,Z35⟩,⟨(R u117 Z1056 117),Z6928,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3738⟩,⟨⟨Z332,(R (R Z5440 u32 32) u96 96),Z332,Z332⟩,⟨Z1341,Z7190,Z1341,Z1341⟩,(R (R Z2607 u113 113) u122 122),(R Z4126 u90 90)⟩,⟨⟨Z602,(R (R Z5642 u32 32) u96 96),Z602,Z602⟩,⟨Z1570,Z7464,Z1570,Z1570⟩,(R u120 (R u104 Z2895 104) 120),Z4622⟩,⟨⟨Z737,Z6738,Z737,Z737⟩,(R Z1950 u40 40),Z3337,Z4922⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5235 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1117,Z7012,Z1117,Z1117⟩,Z2366,Z3809⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z5518 u32 32) u96 96),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R Z1419 u32 32),Z7253,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u120 Z2709 120),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R Z650 u78 78),Z5717,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1604 u96 96),Z7648,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u57 Z2954 57),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96)⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z6780,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R u104 Z2058 104),Z3451,Z4970⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1164,Z7071,Z1164,Z1164⟩,(R u47 Z2407 47),Z3875⟩,⟨⟨Z514,(R (R Z5600 u32 32) u96 96),Z514,Z514⟩,⟨Z1481,Z7343,Z1481,Z1481⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨Z668,(R Z5787 u106 106),Z668,Z668⟩,⟨Z1815,Z7772,Z1815,Z1815⟩,(R u64 Z3071 64),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨Z942,Z6834,Z942,Z942⟩,Z2154,Z3568,Z4999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),Z6904,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2287,Z3675⟩,⟨⟨(R Z276 u78 78),(R Z5411 u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u120 Z1221 120),Z7132,(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R u104 Z2491 104),Z4078⟩,⟨⟨(R u68 Z574 68),(R (R Z5624 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1548 u90 90) u96 96),Z7423,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u53 Z2820 53),Z4544⟩,⟨⟨(R u47 Z718 47),Z6519,(R u47 Z718 47),(R u47 Z718 47)⟩,(R u117 Z1900 117),(R u64 (R u47 Z3221 47) 64),(R (R Z4866 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5125 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),Z6937,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2353,Z3763⟩,⟨⟨(R u4 Z340 4),Z5478,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1363 u59 59),Z7195,(R Z1363 u59 59),(R Z1363 u59 59)⟩,Z2613,Z4154⟩,⟨⟨Z615,(R (R Z5650 u32 32) u96 96),Z615,Z615⟩,⟨Z1590,Z7489,Z1590,Z1590⟩,(R (R u120 Z2907 120) u128 128),Z4670⟩,⟨⟨Z745,Z6744,Z745,Z745⟩,(R u104 Z1965 104),Z3355,Z4934⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5239 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,Z7046,Z1126,Z1126⟩,Z2377,Z3835⟩,⟨⟨(R u1 Z398 1),Z5585,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u90 90) u96 96),Z7294,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u53 Z2724 53),Z4418⟩,⟨⟨Z656,Z5725,Z656,Z656⟩,⟨(R (R Z1706 u105 105) u113 113),Z7701,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u123 (R u121 Z3027 121) 123),(R Z4802 u78 78)⟩,⟨⟨(R u65 Z840 65),Z6784,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u120 (R u104 Z2070 104) 120),Z3501,(R (R Z4979 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1175,Z7078,Z1175,Z1175⟩,(R u47 Z2411 47),Z3879⟩,⟨⟨Z532,(R (R Z5605 u32 32) u96 96),Z532,Z532⟩,⟨(R Z1497 u125 125),Z7353,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u53 Z2760 53),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z672,Z5808,Z672,Z672⟩,(R u4 Z1827 4),(R (R Z3104 u122 122) u128 128),(R (R (R Z4835 u32 32) u78 78) u96 96)⟩,⟨⟨Z967,Z6843,Z967,Z967⟩,Z2162,Z3574,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z6908,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2294 u106 106),Z3712⟩,⟨⟨Z301,Z5430,Z301,Z301⟩,⟨(R u57 Z1242 57),Z7154,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2503 u111 111) u128 128),Z4092⟩,⟨⟨(R u68 Z583 68),(R (R Z5629 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z7434,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,(R u120 (R u117 Z2834 117) 120),(R Z4562 u106 106)⟩,⟨⟨Z722,Z6719,Z722,Z722⟩,(R u117 Z1913 117),(R u64 Z3267 64),(R Z4874 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5207 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,Z6960,Z1070,Z1070⟩,Z2357,Z3782⟩,⟨⟨(R u68 Z361 68),(R (R Z5509 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1373,Z7220,Z1373,Z1373⟩,Z2649,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z639,(R Z5664 u106 106),Z639,Z639⟩,⟨Z1595,Z7513,Z1595,Z1595⟩,(R u57 Z2928 57),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z756 u111 111),Z6760,(R Z756 u111 111),(R Z756 u111 111)⟩,Z1990,Z3386,Z4952⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5245 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,Z7055,Z1135,Z1135⟩,(R (R Z2397 u78 78) u106 106),Z3841⟩,⟨⟨Z440,(R (R Z5590 u32 32) u96 96),Z440,Z440⟩,⟨Z1447,Z7298,Z1447,Z1447⟩,(R u53 Z2735 53),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨Z660,Z5742,Z660,Z660⟩,⟨(R Z1760 u106 106),Z7728,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u123 (R u121 Z3037 121) 123),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨Z864,Z6796,Z864,Z864⟩,(R u57 Z2086 57),Z3531,(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,Z7091,Z1179,Z1179⟩,(R u47 Z2415 47),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨Z543,(R (R (R Z5609 u32 32) u96 96) u106 106),Z543,Z543⟩,⟨Z1505,Z7379,Z1505,Z1505⟩,(R u120 (R u117 Z2780 117) 120),Z4470⟩,⟨⟨Z706,Z5831,Z706,Z706⟩,(R u104 (R u68 Z1851 68) 104),(R u57 (R u53 Z3123 53) 57),(R (R Z4839 u78 78) u106 106)⟩,⟨⟨(R u4 Z976 4),Z6859,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2198,Z3583,(R Z5012 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5101,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z6917,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R (R Z2342 u105 105) u111 111) u125 125),Z3729⟩,⟨⟨Z327,(R (R Z5434 u32 32) u96 96),Z327,Z327⟩,⟨Z1302,Z7178,Z1302,Z1302⟩,Z2576,Z4112⟩,⟨⟨(R u68 Z590 68),(R (R Z5633 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,Z7444,Z1566,Z1566⟩,(R u117 Z2846 117),Z4594⟩,⟨⟨Z732,Z6733,Z732,Z732⟩,Z1924,Z3319,(R Z4893 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5221,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,Z6988,Z1101,Z1101⟩,Z2361,Z3801⟩,⟨⟨(R u68 Z371 68),(R (R Z5513 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,Z7244,Z1394,Z1394⟩,(R u120 Z2697 120),(R Z4286 u90 90)⟩,⟨⟨(R Z646 u78 78),Z5686,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1600 u96 96),Z7579,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u57 Z2950 57),(R Z4754 u78 78)⟩,⟨⟨Z791,Z6768,Z791,Z791⟩,(R u104 Z2013 104),Z3427,Z4964⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5282,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1155,Z7064,Z1155,Z1155⟩,(R u47 Z2403 47),Z3866⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5596 u32 32) u96 96),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1472,Z7316,Z1472,Z1472⟩,(R u117 Z2741 117),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨Z664,(R Z5760 u106 106),Z664,Z664⟩,⟨Z1782,Z7744,Z1782,Z1782⟩,(R u123 (R u121 Z3041 121) 123),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z915 u90 90),Z6819,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u57 Z2095 57),Z3547,(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5364 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1204 u32 32) u56 56),Z7114,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,(R u47 Z2419 47),(R Z4046 u78 78)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1509,Z7399,Z1509,Z1509⟩,(R u117 Z2784 117),Z4504⟩,⟨⟨Z710,Z6149,Z710,Z710⟩,(R u68 Z1859 68),Z3183,(R Z4848 u78 78)⟩,⟨⟨(R u4 Z986 4),Z6886,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2243,Z3593,(R Z5020 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18461 ok18461)
