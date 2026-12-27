import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s32075 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244301) (lf 8560081973902582349860) (lf 90117)) (node (lf 125906229436579) (lf 136348502523988) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 126459138850916) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 6124994649384040972300) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 16912449566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 1144039658134208596) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 7305604285601620901902) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 837768490630168628) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855446076609906933904) (lf 1022405086275698708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958515) (lf 7969822183543728963604) (lf 958515) (lf 958515))) (node (node (lf 2214813717) (lf 927843783054671877) (lf 2214813717) (lf 2214813717)) (node (lf 1116994424494424216) (lf 12482936890) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1126020317460381850) (lf 1022413883576811558) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16712130793) (lf 8560009910810986151962) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1597579) (lf 3490079) (lf 7969840207837843128358) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1135030260460388448) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026932878448541828) (lf 9298086866831360507980) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 6936696424625011425292) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774698310208405636) (lf 3342681) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 1035953265466703902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 9298239996915272777818) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980517101) (lf 7010555459613533536270) (lf 16980517101) (lf 16980517101))) (node (node (lf 1237015) (lf 11543830572) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 139650057355316) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973385237) (lf 1022408384944848918) (lf 5973385237) (lf 5973385237)) (node (lf 2056403) (lf 6936669408524805292054) (lf 2056403) (lf 2056403))) (node (node (lf 4093812749) (lf 1106004) (lf 4093812749) (lf 4093812749)) (node (lf 105015911276715) (lf 9298140900131284402234) (lf 105015911276715) (lf 105015911276715)) (node (lf 1024097) (lf 1044959919931719728) (lf 1024097) (lf 1024097)) (node (lf 1007675) (lf 7674584212968361459744) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3522861) (lf 7674692312553558081592) (lf 188423)) (node (lf 3825606697) (lf 1144040758250029158) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 9371954907919625748556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205353373736) (lf 7010609501709550452748) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 783705509597364358) (lf 3391851) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524510351) (lf 123156845821996) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 1022399588180606988) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 5903633724897170210836) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797333) (lf 98964972666932) (lf 2214797333) (lf 2214797333)) (node (lf 134702591025317) (lf 9150620987438333214772) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134423) (lf 1022418280818081818) (lf 14430134423) (lf 14430134423)) (node (lf 7852433461) (lf 8560009908611962896406) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551816850933027127310) (lf 16643981317) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 68723570810925) (lf 131955220676686) (lf 68723570810925) (lf 68723570810925)) (node (lf 123159933796558) (lf 1022424880303865918) (lf 123159933796558) (lf 123159933796558)) (node (lf 2089207) (lf 6936804522011184791584) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1253511) (lf 3359035) (lf 8560262135479863541828) (lf 1253511)) (node (lf 3959808043) (lf 139646432886814) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 9298167932724164952142) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 6493929531958414721038) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3408249) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 8855274920576303972398) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1022401787338113038) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 6789122476433113088020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7969822190145161576596) (lf 113258623778870) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104730989123407855638) (lf 1008918473160097846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930391) (lf 1130507970812559392) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798679) (lf 7674701301061115166742) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013838499) (lf 1035940073541779532) (lf 12013838499) (lf 12013838499)) (node (lf 34638576082975) (lf 136353804124246) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843361) (lf 5903597691702104670220) (lf 1843361) (lf 1843361)) (node (lf 139654890193120) (lf 7305793446681575456800) (lf 139654890193120) (lf 139654890193120))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 8560118002699601379364) (lf 286739)) (node (lf 6641602578041397330052) (lf 139647037456468) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 139653278580836) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 5903651734897633214476) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403045515) (lf 3178833) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 1135019264605519902) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1117024657037197396) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056363) (lf 6789122473134578204686) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 95666571690014) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1022418280415428628) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 7674692292762348781588) (lf 811059) (lf 811059))) (node (node (lf 1812111373) (lf 963872583764852794) (lf 1812111373) (lf 1812111373)) (node (lf 34638710399003) (lf 125356808634426) (lf 34638710399003) (lf 34638710399003)) (node (lf 794715) (lf 936839988602601510) (lf 794715) (lf 794715)) (node (lf 16712114409) (lf 6936768489915630878746) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7010591507102250238000) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1080989263955099748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 1026932871938080844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 7674566187574735667212) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 918828891648401540) (lf 3318163) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709974640019669132) (lf 1135033558256893982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 9298185957018279116896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 7010591488410552565774) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 837765197128482862) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 8265069185507607035956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1022421579084578838) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 7674539171474529533974) (lf 1728691) (lf 1728691))) (node (node (lf 10478020867438598586380) (lf 15033171973) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 9224227824150620029098) (lf 119860458373196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1024077) (lf 1022424879901212728) (lf 1024077) (lf 1024077)) (node (lf 2056379) (lf 6789149504627947126816) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1237127) (lf 3244337) (lf 7674737348549831868472) (lf 1237127)) (node (lf 11879653543) (lf 1144052852877934716) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 8855473095452583051340) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 7969930265536739541004) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837190347636870) (lf 3408241) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458762415) (lf 138550008840236) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893197967) (lf 1022408384273760268) (lf 13893197967) (lf 13893197967)) (node (lf 17114734831) (lf 7674521155976508391444) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972959257) (lf 1026919680013271092) (lf 5972959257) (lf 5972959257)) (node (lf 6936804533563976614036) (lf 1008908577555300406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 1130507970409906202) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 7010555464011580047382) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830175) (lf 16912523388) (lf 6509830175) (lf 6509830175)) (node (lf 139100906021045) (lf 14630469716) (lf 139100906021045) (lf 139100906021045)) (node (lf 139652608213198) (lf 1044959920871243838) (lf 139652608213198) (lf 139652608213198)) (node (lf 2089151) (lf 7969822190140798730272) (lf 2089151) (lf 2089151)))) (node (node (node (lf 1253509) (lf 3522875) (lf 1253509) (lf 1253509)) (node (lf 11611234443) (lf 1135009369000722462) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 1080981565829988436) (lf 15638077641) (lf 15638077641)) (node (lf 811083) (lf 7231799294908138962958) (lf 811083) (lf 811083))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 117659421818926) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858316945) (lf 1022413881966198798) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194289) (lf 7674566191972782178324) (lf 16175194289) (lf 16175194289))) (node (node (lf 3959644179) (lf 119855693643830) (lf 3959644179) (lf 3959644179)) (node (lf 31339772813337) (lf 123151745450038) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117015867454570696) (lf 1022435873407041568) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130791) (lf 7674737329858134196246) (lf 16712130791) (lf 16712130791))) (node (node (lf 8338730055520019054755) (lf 1144026464598868044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216672815) (lf 125358956118106) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859683) (lf 7674485122781442850828) (lf 1859683) (lf 1859683)) (node (lf 3195139) (lf 7969885240535582031904) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 7674728330355460833316) (lf 1204357)) (node (lf 8412526040113757855876) (lf 1008926172358901850) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926090784102505085681668) (lf 136355548954736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 7010456379322219577356) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624369291) (lf 3424597) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577765) (lf 136347495596062) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315497029) (lf 9298140915524447191126) (lf 7315497029) (lf 7315497029)) (node (lf 7584194661) (lf 7305631307199385174030) (lf 7584194661) (lf 7584194661))) (node (node (lf 5704687637) (lf 1089566) (lf 5704687637) (lf 5704687637)) (node (lf 12550840499) (lf 117659824472116) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 1022424877485293588) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 8560172037099036901396) (lf 2056437) (lf 2056437))) (node (node (lf 221197) (lf 1135009369605242938) (lf 221197) (lf 221197)) (node (lf 94905178115550791936065562) (lf 138550948364346) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389353549) (lf 1022418282294476848) (lf 8389353549) (lf 8389353549)) (node (lf 16712016089) (lf 7674692296060883664922) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 303109) (lf 3309861) (lf 7231970450385677025328) (lf 303109)) (node (lf 1384489) (lf 1135032459483644004) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 8486466156383682871372) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 7231862344203410636812) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 43433863553039) (lf 3391845) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189349391) (lf 11543167020) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 9150621013826612281444) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 7969840194643703595022) (lf 15906480301) (lf 15906480301))) (node (node (lf 963853893275631750) (lf 11678048302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740197) (lf 1116991671688134708) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419557713788950) (lf 1022431474689376278) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131109) (lf 6493974572352735019030) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022421519) (lf 15301910628) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227823600260169882) (lf 131955086458956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101255887) (lf 972878682836893752) (lf 15101255887) (lf 15101255887)) (node (lf 16980484285) (lf 7969741125347505913888) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 204817) (lf 3522869) (lf 7969849227131725791292) (lf 204817)) (node (lf 12416524453) (lf 1080959575597105182) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 8412679181188222074958) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 6493920524759159963662) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473615) (lf 3359091) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 9298122878036193493036) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 1022420478901846028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911055) (lf 6789095454835348815892) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393367) (lf 1135006071204577332) (lf 12416393367) (lf 12416393367)) (node (lf 9002857884217955877012) (lf 14362001462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 1044959918455324698) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 7674674279463350894614) (lf 2023543) (lf 2023543))) (node (node (lf 15033704600) (lf 17046741118) (lf 15033704600) (lf 15033704600)) (node (lf 138551150198964) (lf 16107044948) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510223393) (lf 1044959921273897028) (lf 6510223393) (lf 6510223393)) (node (lf 17114800369) (lf 7674692299359418548256) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1384593) (lf 3195205) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 688158) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 1026940568519524436) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 8559964868217642598414) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 139649654702126) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 1022424877082640398) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177905) (lf 7231862348601457147924) (lf 16175177905) (lf 16175177905))) (node (node (lf 120409073868947) (lf 131950455947318) (lf 120409073868947) (lf 120409073868947)) (node (lf 94300641405253634983526424) (lf 1117010363385823286) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9150593986187843141784) (lf 1022418281489170468) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16577781975) (lf 6493974574551758274586) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528894308389) (lf 117656804573268) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819316910) (lf 138553095848026) (lf 12819316910) (lf 12819316910)) (node (lf 1892579) (lf 6789068428839538032652) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 8560262115688654241824) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3293463) (lf 7010591501604692099110) (lf 1335431)) (node (lf 56628540203047) (lf 1035951068523839584) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 139654620758136) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 6051252709085342334988) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5167751181) (lf 3211609) (lf 5167751181) (lf 5167751181)) (node (lf 103915460010125) (lf 1008926169741606942) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 9298194958719975735382) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 6936723447322287325198) (lf 8389501029) (lf 8389501029))) (node (node (lf 83572884127876) (lf 9060384798) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550824083) (lf 126455917625396) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 1044959918052671508) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 6051225692985136201750) (lf 2023651) (lf 2023651))) (node (node (lf 270357) (lf 13825531982) (lf 270357) (lf 270357)) (node (lf 105016045559963) (lf 1008908577555513402) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389402709) (lf 1022424879364341808) (lf 8389402709) (lf 8389402709)) (node (lf 9187586568371679461560) (lf 6493992592248802672672) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1351813) (lf 3260711) (lf 8560136023695180660784) (lf 1351813)) (node (lf 7046766631) (lf 1080990363466727526) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 9298140910026889052236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 7010555458514021908492) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81605370723237347941498886) (lf 3211625) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 113261241024556) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758551566) (lf 9298276032309361573990) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211023) (lf 7674728318260832927758) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 12080685108) (lf 1677910037) (lf 1677910037)) (node (lf 99517816152213) (lf 8855464075059188760628) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384919) (lf 1130491477735243802) (lf 14564384919) (lf 14564384919)) (node (lf 8389566549) (lf 7231844335302459260950) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870935) (lf 15436144742) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094124077) (lf 13825114190) (lf 4094124077) (lf 4094124077)) (node (lf 17114554583) (lf 1022425979681292348) (lf 17114554583) (lf 17114554583)) (node (lf 14093884496544902529086) (lf 7305703374689027883040) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598041) (lf 3178809) (lf 7969930291925018607676) (lf 598041)) (node (lf 15637881001) (lf 5637586974) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 8412697195586731589710) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 5682272792713718054926) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435957261) (lf 3506547) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 918829986595913774) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192783) (lf 1022431474018287628) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 7674539170375017906196) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877013) (lf 442373) (lf 14563877013) (lf 14563877013)) (node (lf 34638441930775) (lf 16107044918) (lf 34638441930775) (lf 34638441930775)) (node (lf 103971162662587912732344344) (lf 1022418281220735008) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147447) (lf 7674692293861860409366) (lf 8121147447) (lf 8121147447))) (node (node (lf 2617548835) (lf 112159246417996) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 1843417) (lf 1022435876628267088) (lf 1843417) (lf 1843417)) (node (lf 16980582625) (lf 7305766425083811184672) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 1646761) (lf 3211591) (lf 1646761) (lf 1646761)) (node (lf 26941055131685) (lf 15301640222) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 1035953265466703956) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 6789095451536813932558) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 1008901980485746734) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966728) (lf 1022435872199081998) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16174948529) (lf 6936804515414115024916) (lf 16174948529) (lf 16174948529))) (node (node (lf 119859250946194) (lf 139647037456438) (lf 119859250946194) (lf 119859250946194)) (node (lf 136901614280857) (lf 1035953265466703926) (lf 136901614280857) (lf 136901614280857)) (node (lf 12765696388194831515674) (lf 1022425978070679588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 13872496543863466164312) (lf 7231844337501482516506) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274414891845003001860) (lf 125353251864660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17047216302) (lf 131956428636256) (lf 17047216302) (lf 17047216302)) (node (lf 57731139018789) (lf 7305577262904345001996) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 6789194542823244169252) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 6936804524210208047140) (lf 548869)) (node (lf 99517413531813) (lf 138547391594580) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 131956697071716) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644037) (lf 6936651388628737638412) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403029131) (lf 3408207) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511147) (lf 17046683678) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 1080990361923141716) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 7674539167076483022862) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026295952) (lf 12080037940) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609772716176) (lf 1022407285298987028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 8560117993903508357140) (lf 974947) (lf 974947))) (node (node (lf 2214813709) (lf 927843786745823290) (lf 2214813709) (lf 2214813709)) (node (lf 136351858360472) (lf 117660227125306) (lf 136351858360472) (lf 136351858360472)) (node (lf 6510305365) (lf 1022420480646676518) (lf 6510305365) (lf 6510305365)) (node (lf 16712130777) (lf 6789140494130157486106) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1335443) (lf 3178785) (lf 7969849215037097885734) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1144037459715145824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878649892996) (lf 963882476215369804) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805189808295) (lf 7010483400919983849484) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918813498284261508) (lf 3391835) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 1117018059967332382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 9372063002007264231514) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 7674638246268285353998) (lf 16175177933) (lf 16175177933))) (node (node (lf 47832447049751) (lf 1026915281966759980) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286613) (lf 7600977391653600460852) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972254741) (lf 1022413882503069718) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 7010456384819777716246) (lf 2056371) (lf 2056371))) (node (node (lf 172045) (lf 14362386518) (lf 172045) (lf 172045)) (node (lf 105015911276699) (lf 9372062984415078187066) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389304397) (lf 1022420481854636088) (lf 8389304397) (lf 8389304397)) (node (lf 2072827) (lf 7969732118148251156512) (lf 2072827) (lf 2072827)))) (node (node (node (lf 319495) (lf 3457327) (lf 7969840217733447778360) (lf 319495)) (node (lf 7046832169) (lf 1135039056419192944) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 8486529206778466173004) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 7231970430594467725324) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 927820697673220230) (lf 3457387) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015240155303) (lf 125355869110316) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730831) (lf 1022401787203895308) (lf 16040730831) (lf 16040730831)) (node (lf 8523735087) (lf 6789077440436839301140) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410069) (lf 98965106884660) (lf 3825410069) (lf 3825410069)) (node (lf 134702591025301) (lf 9371981916323250487348) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577650887) (lf 1022420479841370138) (lf 16577650887) (lf 16577650887)) (node (lf 16980582645) (lf 7305658333195195957270) (lf 16980582645) (lf 16980582645))) (node (node (lf 1318945) (lf 16644087928) (lf 1318945) (lf 1318945)) (node (lf 8389107765) (lf 136353267253326) (lf 8389107765) (lf 8389107765)) (node (lf 139653010899158) (lf 936853182742134846) (lf 139653010899158) (lf 139653010899158)) (node (lf 17114783935) (lf 7010591498306157215776) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1384583) (lf 3391803) (lf 8560226107782356140102) (lf 1384583)) (node (lf 11745468587) (lf 12482723870) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 1008923970718318676) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 6789077437138304417806) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3424633) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688749) (lf 112161863598126) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461164236816) (lf 1022405085873045518) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 6936696429023057936404) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 113258757996598) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 1026932871938015286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509721) (lf 1022424878290599968) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798647) (lf 7969849206241004863510) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476983971) (lf 1117004866834595916) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 138552827412566) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101272273) (lf 6493893502061884063756) (lf 15101272273) (lf 15101272273)) (node (lf 139654890127584) (lf 7674728328156437577760) (lf 139654890127584) (lf 139654890127584))))) (node (node (node (node (lf 548899) (lf 3227925) (lf 7010609514903689986084) (lf 548899)) (node (lf 8412490009117514285188) (lf 1026938371845161046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 131956831289446) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 6493947545257412608012) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476787339) (lf 3211601) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 117653516222494) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448837) (lf 1135043453861691476) (lf 5436448837) (lf 5436448837)) (node (lf 1663147) (lf 6936696425724523053070) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 98965106622494) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 112162266251316) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 828743703551475732) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 7969840197942238478356) (lf 679987) (lf 679987))) (node (node (lf 4093861909) (lf 981886982274367546) (lf 4093861909) (lf 4093861909)) (node (lf 94905178124558541550665770) (lf 126456320278586) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107603021) (lf 1022431475763118118) (lf 6107603021) (lf 6107603021)) (node (lf 16712114393) (lf 7010555466210603302938) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1089541) (lf 3195173) (lf 7231952435987167510576) (lf 1089541)) (node (lf 1035920284480454790) (lf 1117018060839911524) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 1035940071327039564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 7969714092754625363980) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 1135039055815114782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 8855473106447699329120) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676909) (lf 7674674275065304383502) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546408279848181766) (lf 11677319173) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337364) (lf 963869282075836468) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587159) (lf 1130507970141470742) (lf 48934106587159) (lf 48934106587159)) (node (lf 9224480056518695862450) (lf 7969687076654419230742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022454295) (lf 15033475168) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227824150620029082) (lf 123158993305676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101288663) (lf 1022431476971077688) (lf 15101288663) (lf 15101288663)) (node (lf 2072701) (lf 6936723457217891975200) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368199) (lf 3309873) (lf 7231979464182001549372) (lf 1368199)) (node (lf 12416524455) (lf 11543085086) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 9150621000632472748108) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 5534689832924518449166) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 139649520484396) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 1022413881831981068) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 7969669061156398088212) (lf 16175194319) (lf 16175194319))) (node (node (lf 5973155865) (lf 1035926879268028468) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759972) (lf 1135009369000722486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1022424877887946778) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 8560081966206000955414) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756950164884619280) (lf 16912449543) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021037) (lf 15033172052) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 1022425980218163268) (lf 1843297) (lf 1843297)) (node (lf 17114833145) (lf 8560118000500578123808) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1384581) (lf 3350935) (lf 1384581) (lf 1384581)) (node (lf 11745452195) (lf 1144016568389681182) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 1117010363385823316) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 7305586271203111387150) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 119858445107246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595529) (lf 1022418280012775438) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 7969714097152671875092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959644171) (lf 125353251864630) (lf 3959644171) (lf 3959644171)) (node (lf 66524279136309) (lf 125351037141046) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008925627905540248) (lf 1044959918857977888) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712130775) (lf 7969885235038023893014) (lf 16712130775) (lf 16712130775))) (node (node (lf 1351717) (lf 113258758045774) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 126458467762266) (lf 69823216672799) (lf 69823216672799)) (node (lf 827491) (lf 5682263784414951669772) (lf 827491) (lf 827491)) (node (lf 3326211) (lf 8560181050895361425440) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 6789194543922755797030) (lf 1335429)) (node (lf 1368103) (lf 1135026961925505114) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 138554572243056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 7674539165976971395084) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 138546787287070) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167947789) (lf 8486529212276024311894) (lf 5167947789) (lf 5167947789)) (node (lf 8389533805) (lf 7674566188674247294990) (lf 8389533805) (lf 8389533805))) (node (node (lf 83418980840614172431630340) (lf 1105950) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170915) (lf 119858847760436) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1022425976996937748) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 7969930269934786052116) (lf 2007267) (lf 2007267))) (node (node (lf 499739) (lf 13691297868) (lf 499739) (lf 499739)) (node (lf 94905178124557991190806554) (lf 139650460008506) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 745549) (lf 1022420481317765168) (lf 745549) (lf 745549)) (node (lf 16712016057) (lf 7969840201240773361690) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 565253) (lf 3162407) (lf 7305757426680649449520) (lf 565253)) (node (lf 2751782949) (lf 1144039658604183652) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 9150548943038434689100) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 7674584201973245181964) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 43433863667727) (lf 3424613) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994343) (lf 1135001672419295276) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 9298194966416557129828) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007367613317292) (lf 7674701296663068655630) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117657945956486) (lf 95666437783598) (lf 117657945956486) (lf 117657945956486)) (node (lf 101716973740181) (lf 1135006070466052148) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384979) (lf 1022435872735952918) (lf 14564384979) (lf 14564384979)) (node (lf 8121131093) (lf 6789122477532624715798) (lf 8121131093) (lf 8121131093))) (node (node (lf 34636831121431) (lf 15301927012) (lf 34636831121431) (lf 34636831121431)) (node (lf 1548349) (lf 136353133035596) (lf 1548349) (lf 1548349)) (node (lf 17114603735) (lf 1044959920468590648) (lf 17114603735) (lf 17114603735)) (node (lf 1139548161054703804) (lf 6789194540624220913696) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 335889) (lf 3359031) (lf 8560145037491505184828) (lf 335889)) (node (lf 15637749925) (lf 12080021534) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 8486466157483194499150) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063176) (lf 6789068429939049660430) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5435957263) (lf 3391859) (lf 5435957263) (lf 5435957263)) (node (lf 131404458746023) (lf 9298140892434703007788) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 1022421578413490188) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 6936669407425293664276) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877015) (lf 1144013269854748677) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424645268) (lf 14630469686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769429) (lf 1022407286104293408) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817079) (lf 7969822184643240591382) (lf 8523817079) (lf 8523817079))) (node (node (lf 15033704592) (lf 17046757502) (lf 15033704592) (lf 15033704592)) (node (lf 138551150198956) (lf 16643981396) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332287299617) (lf 1022431477910601798) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114800353) (lf 7969840204539308245024) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 1646737) (lf 3260741) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 14362001438) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 1135026961187029076) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 5903651735997144842254) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849705) (lf 8265060175009817395246) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353741) (lf 1022425976594284558) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 7674584206371291693076) (lf 16175145169) (lf 16175145169))) (node (node (lf 120409073868939) (lf 136348368306230) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511308765289750265880) (lf 1135024762163740726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1117015867454455960) (lf 1022420480512458788) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1144050661371723990) (lf 6789122479731647971354) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 55528894341157) (lf 119855827861588) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650796044462) (lf 139652607492186) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 6936642381429482881036) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 6789149506826970382372) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3326231) (lf 7231952430489609371686) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1035951068658057312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 918844288368394372) (lf 139654889193596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288199) (lf 6125039685380314759180) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017446539126980612) (lf 3227993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 1135026961187029022) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 9298239994716249522262) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 7305658328797149446158) (lf 7315693613) (lf 7315693613))) (node (node (lf 810731505810817156) (lf 136348502523934) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 837768498751226002) (lf 131953475846196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48933972369429) (lf 1022401787874983958) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 6125012669280108625942) (lf 2023635) (lf 2023635))) (node (node (lf 4093911053) (lf 688133) (lf 4093911053) (lf 4093911053)) (node (lf 103916399648939) (lf 1135009369000935482) (lf 103916399648939) (lf 103916399648939)) (node (lf 794709) (lf 1022425978875985968) (lf 794709) (lf 794709)) (node (lf 1024123) (lf 6789140497428692369440) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3309863) (lf 7969849220534656024624) (lf 1613957)) (node (lf 3288670245) (lf 1117019160485757030) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 8412724216084984234060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 7674638245168773726220) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590043142) (lf 3309929) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169894) (lf 11543412780) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448523) (lf 124805576613924) (lf 14027448523) (lf 14027448523)) (node (lf 7584210991) (lf 7674737325460087685134) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 12080701492) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447589) (lf 9150611980239078457396) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 1022407285701640218) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 7305631311597431685142) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696870927) (lf 16107217008) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860077) (lf 117661569302606) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114554575) (lf 1022431477239513148) (lf 17114554575) (lf 17114554575)) (node (lf 1720444884832141374) (lf 7674638256163890004000) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 598057) (lf 3227961) (lf 7969930293024530235454) (lf 598057)) (node (lf 1400875) (lf 123151745204254) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 8486484171881704013902) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579047833768) (lf 5903633721598635327502) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288604689) (lf 3539315) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 1008901980485500974) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434513) (lf 1022435872064864268) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 8559982885914686996500) (lf 1974385) (lf 1974385))) (node (node (lf 12416458905) (lf 1089590) (lf 12416458905) (lf 12416458905)) (node (lf 31339772698647) (lf 16643981366) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048106303450790821912) (lf 1022420480244023328) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800679) (lf 7969840199041750106134) (lf 8523800679) (lf 8523800679))) (node (node (lf 2886000675) (lf 963882479503720524) (lf 2886000675) (lf 2886000675)) (node (lf 34638576148527) (lf 125358687682646) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272225) (lf 1044959922079203408) (lf 15101272225) (lf 15101272225)) (node (lf 16980517089) (lf 7674701306558673305632) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 7379454317793767374980) (lf 3260743) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 15435874334) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 1080989262411497556) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 6936669404126758780942) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 797232803100295312) (lf 9298167915131978907694) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8265082710607389065360) (lf 1044959917650018318) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8892402629997261095088) (lf 7010591491709087449108) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 119859250946186) (lf 12483338298) (lf 119859250946186) (lf 119859250946186)) (node (lf 101716906541208) (lf 1117019159478976566) (lf 101716906541208) (lf 101716906541208)) (node (lf 14698569931) (lf 1022431475628900388) (lf 14698569931) (lf 14698569931)) (node (lf 13872496543863466164280) (lf 7305631313796454940698) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95119098552483) (lf 125353386082388) (lf 95119098552483) (lf 95119098552483)) (node (lf 139650796044462) (lf 136354475212896) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280644) (lf 7674512144379207122956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 6936768495413189017636) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155659) (lf 3244303) (lf 7231952429390097743908) (lf 155659)) (node (lf 125905692598437) (lf 138547525812308) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644005) (lf 7010438364923710062604) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 112155823800350) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 1117019159478976596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859755) (lf 6125039686479826386958) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 1080961228892078224) (lf 98961684086836) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728595) (lf 1022413882368851988) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7010609506107596963860) (lf 974931) (lf 974931))) (node (node (lf 4093911067) (lf 102263507550266) (lf 4093911067) (lf 4093911067)) (node (lf 1116994424494424216) (lf 119859250413626) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510305357) (lf 1022421580158320678) (lf 6510305357) (lf 6510305357)) (node (lf 16712130745) (lf 7010501423015074758682) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1597587) (lf 3211553) (lf 7969930279830390702118) (lf 1597587)) (node (lf 127005338427555) (lf 1035953267547095140) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 981896874993287244) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 7231844329804901122060) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 1135032458745249822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697860) (lf 8486529217773582450784) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177901) (lf 8560081961807954444302) (lf 16175177901) (lf 16175177901))) (node (node (lf 84022336846697872777953286) (lf 1080958477495304236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 8265060178308352278580) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704818709) (lf 1022418280549646358) (lf 5704818709) (lf 5704818709)) (node (lf 1859795) (lf 7231817313704694988822) (lf 1859795) (lf 1859795))) (node (node (lf 499733) (lf 14362402902) (lf 499733) (lf 499733)) (node (lf 105015911211163) (lf 113263388508236) (lf 105015911211163) (lf 105015911211163)) (node (lf 696397) (lf 1022421581366280248) (lf 696397) (lf 696397)) (node (lf 2089211) (lf 8560027928508030550048) (lf 2089211) (lf 2089211)))) (node (node (node (lf 581639) (lf 3178801) (lf 8560136028093227171896) (lf 581639)) (node (lf 7046897705) (lf 1144046255808168048) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 8855464088253328293964) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 7674692288364302270476) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 131952938975276) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448463) (lf 1022405085738827788) (lf 14027448463) (lf 14027448463)) (node (lf 7449731119) (lf 6936651393026784149524) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893717) (lf 963869285229969460) (lf 5972893717) (lf 5972893717)) (node (lf 103915996881045) (lf 9150666023434607001652) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 1130506870898262042) (lf 14430036119) (lf 14430036119)) (node (lf 16712114405) (lf 6789194535126662774806) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214846489) (lf 16643981319) (lf 2214846489) (lf 2214846489)) (node (lf 8389107757) (lf 138552290541646) (lf 8389107757) (lf 8389107757)) (node (lf 139653010899150) (lf 1022431477373730878) (lf 139653010899150) (lf 139653010899150)) (node (lf 2089199) (lf 7305739403486046912544) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1646727) (lf 3440955) (lf 8560262136579375169606) (lf 1646727)) (node (lf 11611234467) (lf 1008908577555300382) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 1026938369496236116) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 6936651389728249266190) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3449251) (lf 11879456911) (lf 11879456911)) (node (lf 62125695672361) (lf 113261375242286) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573325) (lf 1022407284896333838) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194345) (lf 7010483405318030360596) (lf 16175194345) (lf 16175194345))) (node (node (lf 3959676955) (lf 8926167094) (lf 3959676955) (lf 3959676955)) (node (lf 1515577) (lf 1135019264605519926) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 1022425977802244128) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986667575) (lf 8560145016600784257046) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013854883) (lf 1135019265209892940) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705567) (lf 139652339056726) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272225) (lf 6936615359831718608908) (lf 15101272225) (lf 15101272225)) (node (lf 139654621692128) (lf 8560172043696106668064) (lf 139654621692128) (lf 139654621692128))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 7674692301558441803812) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1080981567373705302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 6789095450437302304780) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624270987) (lf 3244369) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 123151745450014) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 1144050653250650196) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 7010483402019495477262) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 9060139038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 113261777895476) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 1022420479438716948) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 8560136008302017871892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 221205) (lf 1026922978548154426) (lf 221205) (lf 221205)) (node (lf 94905178124558541550665754) (lf 131953878499386) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389353557) (lf 1022435873809694758) (lf 8389353557) (lf 8389353557)) (node (lf 16712114361) (lf 7010591495007622332442) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 106501) (lf 3227941) (lf 8560118009296671146032) (lf 106501)) (node (lf 1035923583082487942) (lf 1117018060974129252) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 1117004865827668044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 8560009903114404757516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 25840603766799) (lf 3514795) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 1144050653250650142) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 9298194964217533874272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484301) (lf 7010609502809062080526) (lf 16980484301) (lf 16980484301))) (node (node (lf 83573018345606) (lf 11678031918) (lf 83573018345606) (lf 83573018345606)) (node (lf 93091568025196665124454420) (lf 981883680853753908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1022424877619511318) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 6051252714582900473878) (lf 2007157) (lf 2007157))) (node (node (lf 18144022454287) (lf 15033171975) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150619963546) (lf 125358016593996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101288655) (lf 972878681226281016) (lf 15101288655) (lf 15101288655)) (node (lf 14020088513050675347516) (lf 7010510433512864399392) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1630343) (lf 3375413) (lf 7305766440476973973564) (lf 1630343)) (node (lf 15637749927) (lf 1135001672419213342) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 9150666036628746534988) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803301) (lf 5682263785514463297550) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140973581) (lf 3457393) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 8265060173910305767468) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 828739303894351884) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 5903651739295679725588) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268893333) (lf 1080962875541815348) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759956) (lf 13825065014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 1022431474957811738) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 6936804516513626652694) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805772432) (lf 16912539772) (lf 10805772432) (lf 10805772432)) (node (lf 139100905971885) (lf 15301640276) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510288977) (lf 1022431477776384068) (lf 6510288977) (lf 6510288977)) (node (lf 17114833137) (lf 7010609512704666730528) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1646725) (lf 3547567) (lf 1646725) (lf 1646725)) (node (lf 12550791339) (lf 13690830878) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1135024762163740756) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 7674521152677973508110) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 123156980039726) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353743) (lf 1022420479036063758) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177961) (lf 8560009907512451268628) (lf 16175177961) (lf 16175177961))) (node (node (lf 6107389979) (lf 126452763508790) (lf 6107389979) (lf 6107389979)) (node (lf 66524279119913) (lf 126450682986550) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454570648) (lf 1022408385884373028) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114783975) (lf 7969930271034297679894) (lf 17114783975) (lf 17114783975))) (node (node (lf 29140078338083) (lf 963883579015348302) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216607263) (lf 131956025983066) (lf 69823216607263) (lf 69823216607263)) (node (lf 843875) (lf 5903624713299868942348) (lf 843875) (lf 843875)) (node (lf 3416479) (lf 7969930276531855818784) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3227927) (lf 6936768496512700645414) (lf 1138823)) (node (lf 30239724216359) (lf 1026943869269082208) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 139654083887216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 7969687071156861091852) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 139646433132574) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827885064449117683724) (lf 9150611998930776129622) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194637) (lf 7969714093854136991758) (lf 7584194637) (lf 7584194637))) (node (node (lf 99516071190675) (lf 112159246352414) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (node (lf 981902380672499858) (lf 1022431474555158548) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 8560262109091584475156) (lf 2007251) (lf 2007251))) (node (node (lf 2214764557) (lf 13691314252) (lf 2214764557) (lf 2214764557)) (node (lf 105016045559987) (lf 8265060181606887161914) (lf 105016045559987) (lf 105016045559987)) (node (lf 1024091) (lf 1130506872374657072) (lf 1024091) (lf 1024091)) (node (lf 16711884985) (lf 7674701303260138422298) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1155205) (lf 3211559) (lf 7674692308155511570480) (lf 1155205)) (node (lf 3288670247) (lf 1144039658738401380) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 9298122895628379537484) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498697) (lf 7010510422517748121612) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81604190059559036492267526) (lf 3457381) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 102266124582956) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 9298276031209849946212) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584211047) (lf 7969849201842958352398) (lf 7584211047) (lf 7584211047))) (node (node (lf 117657878806662) (lf 1144009971924451374) (lf 117657878806662) (lf 117657878806662)) (node (lf 103915996995749) (lf 9150548929844295155764) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384967) (lf 1044959918186889238) (lf 14564384967) (lf 14564384967)) (node (lf 8121131061) (lf 6936696430122569564182) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121423) (lf 15435874309) (lf 34636831121423) (lf 34636831121423)) (node (lf 4094124085) (lf 138552156323916) (lf 4094124085) (lf 4094124085)) (node (lf 17114603727) (lf 1022421581634715708) (lf 17114603727) (lf 17114603727)) (node (lf 2089087) (lf 6936768493214165762080) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598033) (lf 3424567) (lf 7674728343549600366652) (lf 598033)) (node (lf 12416589993) (lf 1080962874132037662) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 9150548944137946316878) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063144) (lf 7010429358823966933006) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 98967723868206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412365) (lf 1022424876948422668) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 7010456383720266088468) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780629) (lf 102263507337270) (lf 10805780629) (lf 10805780629)) (node (lf 34638441930803) (lf 15033172022) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526426865737) (lf 1022408385615937568) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147495) (lf 8560117995003019984918) (lf 8121147495) (lf 8121147495))) (node (node (lf 123156108083344) (lf 927853682484691020) (lf 123156108083344) (lf 123156108083344)) (node (lf 1135011022429913260) (lf 16912449620) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1585320401054597152) (lf 1022435875957178438) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17114734817) (lf 8560136014899087638560) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1384601) (lf 3342661) (lf 1384601) (lf 1384601)) (node (lf 6862972516324592599178) (lf 14630469662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 1135030259721961556) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 6125012664882062114830) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 132503030849681) (lf 8486430111093989425198) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353737) (lf 936826794463068174) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145137) (lf 6789149498030877360148) (lf 16175145137) (lf 16175145137))) (node (node (lf 102264984453258) (lf 138547391594550) (lf 102264984453258) (lf 102264984453258)) (node (lf 11511308765289616048152) (lf 1135026961187029046) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1794139) (lf 1022421580024102948) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 6936696432321592819738) (lf 2039929) (lf 2039929))) (node (node (lf 88253503491431971867082756) (lf 123154228576340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17047216314) (lf 125359358771296) (lf 17047216314) (lf 17047216314)) (node (lf 1859747) (lf 7010429357724455305228) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 7969741127546529169444) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 8560118003799113007142) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1080987064797626464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 8043708269816829296716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 6493974566855176880140) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552835723) (lf 3277145) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 1135030259721961502) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 9298167939321234718810) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 7674593210272011567118) (lf 8389500973) (lf 8389500973))) (node (node (lf 98966046916740) (lf 138547525812254) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1022405086409916438) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 6493947550754970746902) (lf 2023603) (lf 2023603))) (node (node (lf 270349) (lf 1089620) (lf 270349) (lf 270349)) (node (lf 103916399648923) (lf 9298122885732774887482) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402701) (lf 1022431476434206768) (lf 8389402701) (lf 8389402701)) (node (lf 1040507) (lf 6936714450018637217824) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3326247) (lf 7969930285327948841008) (lf 1105927)) (node (lf 3825541157) (lf 1135033558861054054) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 8486511192379956658252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 7010591487311040937996) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113811198713999) (lf 3342697) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510375) (lf 117659287601196) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300559) (lf 1022395190134030348) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735143) (lf 7969930266636251168782) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 927840488210939956) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447573) (lf 9371972909123995729972) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1022408385213284378) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 7674566193072293806102) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696838159) (lf 16107044871) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107771) (lf 123159127523406) (lf 8389107771) (lf 8389107771)) (node (lf 17114521807) (lf 1022435875286089788) (lf 17114521807) (lf 17114521807)) (node (lf 1720444884832075838) (lf 7969786161343779700768) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 79791760605869320014184452) (lf 3277113) (lf 7969930296323065118788) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 126450682740766) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 9298140911126400680014) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052578913616040) (lf 6051207674188580175886) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 1135002771930923054) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 1044959917515800588) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 6051252713483388846100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563942553) (lf 1105974) (lf 14563942553) (lf 14563942553)) (node (lf 34638307581975) (lf 16912449590) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 1130506871300915232) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800663) (lf 7231979443291280621590) (lf 8523800663) (lf 8523800663))) (node (node (lf 11208532131) (lf 981896878013235276) (lf 11208532131) (lf 11208532131)) (node (lf 34638576148511) (lf 126458199326806) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843409) (lf 1044959922616074328) (lf 1843409) (lf 1843409)) (node (lf 16712081633) (lf 7969849211738563002400) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 1006739467) (lf 3293511) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 16107044894) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 1117018059967332436) (lf 14698537163) (lf 14698537163)) (node (lf 2056431) (lf 7010456380421731205134) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328744) (lf 9371954891426951331886) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8855378520966094717072) (lf 1022399588717477908) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974965) (lf 7231952420594004721684) (lf 974965) (lf 974965))) (node (node (lf 981886983751221386) (lf 12483354682) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136351858458792) (lf 1135033558256894006) (lf 136351858458792) (lf 136351858458792)) (node (lf 14698569883) (lf 1022435873675477028) (lf 14698569883) (lf 14698569883)) (node (lf 13872496543863466033208) (lf 7674566195271317061658) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99517413499043) (lf 126452897726548) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 138553498501216) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 8559955859918876213260) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 7010555471708161441828) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286731) (lf 3178773) (lf 7674674287159932289060) (lf 286731)) (node (lf 125906229502117) (lf 139646903238740) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 138553766936676) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 7674521151578461880332) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624254603) (lf 3490127) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059301) (lf 1008918473160097822) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 1144040757645852756) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 6493974567954688507918) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 8925921287) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1035926877187260468) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 828743701940862996) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 7231970434992514236436) (lf 974899) (lf 974899))) (node (node (lf 270363) (lf 102263641767994) (lf 270363) (lf 270363)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (node (lf 8389402715) (lf 1022424878693253158) (lf 8389402715) (lf 8389402715)) (node (lf 136905775456441) (lf 7010510430214329516058) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597603) (lf 3244321) (lf 6936804530807277813808) (lf 1597603)) (node (lf 783718705347707014) (lf 1035953267681312868) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687948871) (lf 1008918473160163404) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 7305631306099873546252) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891447050372) (lf 3539291) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 1117019159478976542) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936861435992506508) (lf 8855464099248444571744) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484325) (lf 6936804512115580141582) (lf 16980484325) (lf 16980484325))) (node (node (lf 84023517438318590189256710) (lf 95666437537838) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 9298077846437966217268) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974708232082422267924) (lf 1022420479572934678) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859763) (lf 7305604289999667413014) (lf 1859763) (lf 1859763))) (node (node (lf 499725) (lf 14630821978) (lf 499725) (lf 499725)) (node (lf 102816351084699) (lf 13690896460) (lf 102816351084699) (lf 102816351084699)) (node (lf 1024085) (lf 882806688678707256) (lf 1024085) (lf 1024085)) (node (lf 2056411) (lf 6494001599448057430048) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1171591) (lf 3211569) (lf 7969849224932702535736) (lf 1171591)) (node (lf 11342766245) (lf 1135043454465704056) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 9150611993433217990732) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803303) (lf 8560136003903971360780) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 927837190414786694) (lf 3375473) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015240155279) (lf 136350985551916) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893198023) (lf 1022407284762116108) (lf 13893198023) (lf 13893198023)) (node (lf 16175194343) (lf 7010438369321756573716) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825475609) (lf 981883683739484212) (lf 3825475609) (lf 3825475609)) (node (lf 134702322458773) (lf 12482723894) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650839) (lf 1022421579353014298) (lf 16577650839) (lf 16577650839)) (node (lf 16712114357) (lf 6936768487716607623190) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214846481) (lf 16912449541) (lf 2214846481) (lf 2214846481)) (node (lf 103916399665325) (lf 14362001492) (lf 103916399665325) (lf 103916399665325)) (node (lf 139653010866382) (lf 972881979761164350) (lf 139653010866382) (lf 139653010866382)) (node (lf 17114718399) (lf 7674674284960909033504) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1187973) (lf 3473723) (lf 8560262142076933308496) (lf 1187973)) (node (lf 12550774955) (lf 1080966172666970142) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 1035945568885194836) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 7010438366023221690382) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3539321) (lf 14026940559) (lf 14026940559)) (node (lf 62125695672337) (lf 11677630510) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595533) (lf 1022408384407977998) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194321) (lf 7305631310497920057364) (lf 16175194321) (lf 16175194321))) (node (node (lf 6107160603) (lf 9060384822) (lf 6107160603) (lf 6107160603)) (node (lf 31339772813353) (lf 119852807913526) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762043033) (lf 1022431475360464928) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114800375) (lf 7674728322658879438870) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013887651) (lf 1135019265344110668) (lf 12013887651) (lf 12013887651)) (node (lf 34638307647519) (lf 123159932829786) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101206689) (lf 7010402336126691033100) (lf 15101206689) (lf 15101206689)) (node (lf 138555110064352) (lf 7674737335355692335136) (lf 138555110064352) (lf 138555110064352))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 8560136017098110894116) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1135024762163740677) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 139653412798566) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 6936669403027247153164) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476885643) (lf 3342673) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 125351037141022) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448781) (lf 1144052852273938516) (lf 5436448781) (lf 5436448781)) (node (lf 1941613) (lf 7231844330904412749838) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 102263641554974) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 12080283700) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1022421578950361108) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7674728321559367811092) (lf 2023669) (lf 2023669))) (node (node (lf 4093861901) (lf 1080966174076698682) (lf 4093861901) (lf 4093861901)) (node (lf 94905178124558541550600218) (lf 136351925076026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 745557) (lf 1044959919260631078) (lf 745557) (lf 745557)) (node (lf 136905641238713) (lf 7010609509406131847194) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 172037) (lf 3260709) (lf 7010609521500759752752) (lf 172037)) (node (lf 1035923583015338118) (lf 1135032459349426276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 1135019264605585484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 6493992581253686394892) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 3375461) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189349415) (lf 98967589650476) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027648652) (lf 9372081019704308629600) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484269) (lf 7674692289463813898254) (lf 16980484269) (lf 16980484269))) (node (node (lf 963853893275631750) (lf 11677319175) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447603) (lf 1026919677798547508) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419557713788998) (lf 1022425977131155478) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389599349) (lf 6125039690877872898070) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121435) (lf 15033491552) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224218816401005428890) (lf 126457528238156) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114603739) (lf 1022435875017654328) (lf 17114603739) (lf 17114603739)) (node (lf 16980549821) (lf 7674593220167616217120) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 139271) (lf 3424565) (lf 7674701321951836094524) (lf 139271)) (node (lf 11879653541) (lf 11677319198) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 9298276018015710412876) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 5903624714399380570126) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2214731791) (lf 3482023) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904783) (lf 9298077842039919706156) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040714383) (lf 1022418279878557708) (lf 16040714383) (lf 16040714383)) (node (lf 17114718439) (lf 6493947549655459119124) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780631) (lf 1135006071070359604) (lf 10805780631) (lf 10805780631)) (node (lf 9002839869819446395028) (lf 688182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 1022435873004388378) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135043461982748852) (lf 7010591492808599076886) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 123156108083344) (lf 17046683653) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916332548268) (lf 15435874388) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510288929) (lf 1022435875822960708) (lf 6510288929) (lf 6510288929)) (node (lf 17114833121) (lf 7305757417884556427296) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1253521) (lf 3178821) (lf 1253521) (lf 1253521)) (node (lf 11745452171) (lf 13825064990) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 1008926169741606996) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 7969669057857863204878) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 138550143057966) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595473) (lf 1022421578547707918) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177937) (lf 6789140490831622602772) (lf 16175177937) (lf 16175177937))) (node (node (lf 50031738740763) (lf 131950321729590) (lf 50031738740763) (lf 50031738740763)) (node (lf 11511025036863824265240) (lf 138546787287094) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117012018962432152) (lf 1022413883442593828) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783959) (lf 6125039693076896153626) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528894275619) (lf 1135020364855738446) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551866543) (lf 136354072559706) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 6493920523659648335884) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 8560226086891635212320) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 8560081975002093977638) (lf 1204359)) (node (lf 56628540153895) (lf 1026943869403299936) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115943860034904068) (lf 138555109113976) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798886) (lf 8559982881516640485388) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5167521805) (lf 3178841) (lf 5167521805) (lf 5167521805)) (node (lf 130304007577741) (lf 1117010363385823262) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 9298185951520720978006) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 8560009904213916385294) (lf 7584194605) (lf 7584194605))) (node (node (lf 810731505810817156) (lf 113258757996574) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824099) (lf 125356405981236) (lf 12550824099) (lf 12550824099)) (node (lf 5973385299) (lf 1022435872601735188) (lf 5973385299) (lf 5973385299)) (node (lf 2007219) (lf 5903651740395191353366) (lf 2007219) (lf 2007219))) (node (node (lf 4093911061) (lf 13825515598) (lf 4093911061) (lf 4093911061)) (node (lf 105016045559979) (lf 8043708259921224646714) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510256205) (lf 1022421580829409328) (lf 6510256205) (lf 6510256205)) (node (lf 136904835801273) (lf 7969849208440028119066) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1220741) (lf 3227943) (lf 7969840213335401267248) (lf 1220741)) (node (lf 3825541159) (lf 1080990363332509798) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 8265123241897275113548) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498665) (lf 6936768482219049484300) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370651179753903570950) (lf 3457383) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 112161729380396) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364581849158054887438) (lf 9372026979807314968678) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523751535) (lf 8560145012202737745934) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 98964972421172) (lf 1253401) (lf 1253401)) (node (lf 103915996995733) (lf 8855446060660679245876) (lf 103915996995733) (lf 103915996995733)) (node (lf 16577667287) (lf 1022405086678351898) (lf 16577667287) (lf 16577667287)) (node (lf 8389566565) (lf 7010483406417541988374) (lf 8389566565) (lf 8389566565))) (node (node (lf 17044242358287) (lf 15436128358) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860085) (lf 139651667968076) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698602703) (lf 1022424880169648188) (lf 14698602703) (lf 14698602703)) (node (lf 1720444884832141422) (lf 7010555469509138186272) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 335897) (lf 3473719) (lf 7969876248729490063420) (lf 335897)) (node (lf 15637815465) (lf 442398) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 8265123242996786741326) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 7674512145478718750734) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473613) (lf 3473779) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 11677384750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434573) (lf 1022425976460066828) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718383) (lf 7305604288900155785236) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393365) (lf 102263641554998) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930791) (lf 15301640246) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865689) (lf 1022413883174158368) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147479) (lf 7010609507207108591638) (lf 8121147479) (lf 8121147479))) (node (node (lf 123156108083344) (lf 112159112200268) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 17046683732) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101272273) (lf 1044959921408114758) (lf 15101272273) (lf 15101272273)) (node (lf 16980582641) (lf 7231979448788838760480) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1646745) (lf 3162439) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 15033171998) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 1144037459110920276) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 6493947546356924235790) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 9298086850338686091310) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353681) (lf 1022431474152505358) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 6936768486617095995412) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119857170497674) (lf 138547525812278) (lf 119857170497674) (lf 119857170497674)) (node (lf 136901614280873) (lf 1144037459110920246) (lf 136901614280873) (lf 136901614280873)) (node (lf 50033349713947) (lf 1022424878559035428) (lf 50033349713947) (lf 50033349713947)) (node (lf 66527500640313) (lf 7010483408616565243930) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274378863047984037892) (lf 123154362794068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044462) (lf 126458870415456) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 8560036937906308562980) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335435) (lf 3408159) (lf 7010609516003201613862) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1117015861816655968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 8412643151291691417676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 6789122472035066576908) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552868493) (lf 3293529) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884109) (lf 1144037459110920222) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 9298194960918998990938) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177957) (lf 6936768483318561112078) (lf 16175177957) (lf 16175177957))) (node (node (lf 98966248267908) (lf 11543814188) (lf 98966248267908) (lf 98966248267908)) (node (lf 31339638579237) (lf 138550545711156) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385285) (lf 1022407285433204758) (lf 5973385285) (lf 5973385285)) (node (lf 2056419) (lf 6789095455934860443670) (lf 2056419) (lf 2056419))) (node (node (lf 499745) (lf 688135) (lf 499745) (lf 499745)) (node (lf 103916399583387) (lf 8265123232001670463546) (lf 103916399583387) (lf 103916399583387)) (node (lf 794701) (lf 1022435874480783408) (lf 794701) (lf 794701)) (node (lf 1007707) (lf 7010501426313609642016) (lf 1007707) (lf 1007707)))) (node (node (node (lf 122887) (lf 3375405) (lf 7010609525898806263864) (lf 122887)) (node (lf 7046766629) (lf 1135033558995271782) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 9298167931624653324364) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751488355205487591464) (lf 7231952416195958210572) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 113811198697611) (lf 3359083) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155307) (lf 119858310889516) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448519) (lf 1022398488668962828) (lf 14027448519) (lf 14027448519)) (node (lf 7449927727) (lf 5682272796012252938260) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 927840488345157684) (lf 5972893719) (lf 5972893719)) (node (lf 101716973625493) (lf 8855473082258443518004) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 1022413882771505178) (lf 14430134471) (lf 14430134471)) (node (lf 7852564533) (lf 7969714098252183502870) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551816850933027127318) (lf 16107233392) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4094074925) (lf 126457662455886) (lf 4094074925) (lf 4094074925)) (node (lf 1144037465285902542) (lf 1044959920737026108) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 14093884496544902529086) (lf 8560081971703559094304) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187975) (lf 3309881) (lf 8560226106682844512324) (lf 1187975)) (node (lf 3959791659) (lf 138546787041310) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 8412724217184495861838) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 6124994650483552600078) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3375481) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 102266258800686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 1022399588314824718) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 6493974571253223391252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14564139161) (lf 112159112134710) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855654) (lf 17046683702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297449857048) (lf 1022421579755667488) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800631) (lf 7305766419586253045782) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476967587) (lf 1008918475643289676) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 131955757547606) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101206689) (lf 5460875833932270125068) (lf 15101206689) (lf 15101206689)) (node (lf 139654890193136) (lf 8560145022098342395936) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1812062219) (lf 3342663) (lf 1812062219) (lf 1812062219)) (node (lf 33538124849165) (lf 16643981342) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 1135032458745249876) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 7231817309306648477710) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 8855234388183685070992) (lf 9372080992216517935150) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855446076609906966672) (lf 1022401787740766228) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958563) (lf 7674674278363839266836) (lf 958563) (lf 958563))) (node (node (lf 981886983751221386) (lf 918836587491065914) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 136351858458776) (lf 1144052852273938486) (lf 136351858458776) (lf 136351858458776)) (node (lf 14698504347) (lf 1044959919126413348) (lf 14698504347) (lf 14698504347)) (node (lf 113643491687329514818043960) (lf 7969714100451206758426) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 125905692565667) (lf 131950321729620) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570601027) (lf 139653010145376) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076771388835266596) (lf 5903633720499123699724) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 7231916400593078714404) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p32075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46de01b80390e8e42128dacf711dbe062470e48c184c2230287cc2830d191ee63d690f90f7146ce8d99052910b233c44251b38bf2412a8d8d1af1c4206247ba51af8302065470751ad895a264a899c79b22661eb28d5c7a104c20f6c1c551a9806a00e417882630549469e4218866a11b423438651a58466363a8d1c03900763fcc80e85f92035468636386268c1317bc3a2864d0c1122d646788b4900700fc4748803016d467e3d287a9058e0fda8ceca6323370fac5a3519987be295a3fbc8dd0fee01728bbd17700b945f602e917d03e920464748810a307056c8c148d391e2234c38649ed896614b44f6519780ba1fdc46e884905d920264758808a32b113c2af51938b0e464a61bcc6f0b4630da8c9c5910b1a309a8c8c0f7024d46368c6918fa31e30fc2c58c74a31f160c2c28c2ea31b327461c859718e5462e0a9812c90b7216c424518989ee01ea42ac8e510a9461e39f88d591ca2354386489b91d2200a413c89b11ba209a8c2c3f505ad222e44587ff91d61ffa8c1c0ef00f546061ef8b5ca2ff03c403d517d90561fd28bdc55f0ff301743fc889ca2ef45dc3fb5179913645de46e888c946b1ea41e9482d91ba20b2519ca33146a01ea8bac15f00f505ee3d387a902f305ec00e8178a2e70bc48b8c6cd05b545a61c791690af145be2858409087145b68ab85810d1a144c288826904ca00a28b5c319062e449a8b4c86910da229a8b3c7a107be22aa1b1c76506c5224e4728892a1ff21b4434485790ae22de46788b691f31e841ef90fe90c310dc31247b991f221843ce87b90e0e0e2a8b2d08711d9458e17082d6a2c303cc281915f80f20c128aed1190d1938e613f8e38a2b71d6c35e87b6a2b3039406151578d061c942c0436382460d8a8aac18703323b528a9c47309494546232807aa2531ea40e983af20d20c5c18c9128a29f1a843f2514d8ff201720e9c7a90d1609c413981d290b7237442d489f913e217e454885ea297187c32c48c38d6e1eda337c8c30cdd452635288ef88fa44e23f6c7ed11dd451e26b86e2a28b09b43465137a26e224a3dec79d0f79450e3d4827302e60eba8a0c07300ee073a89fc6c10f7944f636590ca91571d7c3dd47ef8fde22aa878c05d21e20dd22b6c103026915a635b875f0f6d0c062b480770ad90bf6180807105f944ee361879d0ebe0fa43dc51398d961a3289bc8e511fd44d623f847b005144ce88291318f3a1d6c35e87b8a25f11cc888512d849a091c30548bf8be217d411447f18fe222fc3375129890644a2895c09102e244a62408028a24f11e423a8028a24b00940bb51238e564486048840b021600a288fc3cb0d5e0a8a88ec2c30605446e3188616a23317cc2fa8028a22f1d743db4881919e220288ac8ef11e22322889d06d118d444635890caa21f1adc886c79d0f71442e2f787490d4e182a884c26d05b5441e2f786ab2195441687c88f886ff0dfc3375103855244060758302a1ff0c3c1c550fd8cc219b437182b1097143ee130830f07251ede3ce87b6a1f323ec4764843919e210a097c0c9018e0074037812ea1ef089c369822aa1eb012c11386d3212943ce1b9805d21e321743fcc8c50ff143be200843a86a700e412381dd04190d261a4871706a543b607781d6814300d414980a0a1d7040407f872aa1d30c441d450e7806e1d1c08f4fe98a6614dc3954fe79fce3fa42238fec9f973f2c7d982451f7d3f2e12082431f954396085857d0a29438e8718ff108aa3fb2871c45708a63fba7f3c44908a63f9a870c03702ae01ea2a1c61f08be150a310c5f10c421a3286fc1dd0416082486ec74d0699436e0ee820aa1b30d341a487470e9a094c32c50d7809a101c2398438a1ab3f642258fdea1a7092412382a29fcb35942238d669fc33f847f584451fc93f8622584511fc1434626384070871433e0f18274a19b116422d84a4a1971ea4133868ca1931b44863c4730d19150e0258542a18b090c11f8f98822f03f408b50c387e21b5c1fa50c184820dba85fc17502ee0e9485ec57f0d1942ee07e8157022d42e63d3909b014642de13186b1213311dc34640018476001c000827b03ea426417445438456009c21e453f8a8614fc39550b582b60732859c45b097e1402858c5d9215f1bcc28150ad8f920fd41fc83a50da60b62855c04d08be01ea854c3810c8a0832853c293060942961a0837d0e8a0832851c299213542861c1837b0e8e0d4284fc0fd067e045a84ed09b01461ac4151509b806a028284cc847105723ac4155095848e425284bc15b03a9425602581dd045521de161804b049208b2431c8e910ed207e43188f1103d424e1f080b3038142463ce875f07d61efa847c46900f5423646a88e510c9422e07d811c89ff1e741f284ff20f94226037856aa10f23ec43044ffa0ea1ee227cc4f900e613fa2ffc5eb0e7e1a6c2ff508586220d42841c5ef0c1142063d384770b0141fe3d186ad08ee1ecc38a8580a0fb1e741f281650772097c1c7507b82de0e4a0dfc123037d41e620c8028a0ef1cec34e83c10f5941d647e907391e2218a460c30b071517fe0f985fe86ff23c4460437d86fe01d41be4391861e0e42838c317045541be20084590e8a107a836c8fb11f141ae3f78902a0d3160439483ae83a716042888513005107460e8806f03a5195603780750609194e32980790ca9) (ReplayFast.packedGroup 6 0xeaa926c2730759492e0d581af1ec5492603c924780ea15ca922c68b054d490e187838c95c30f9c1ee8ae0a48311cc2e0523f849608b291ec62f0c1545760b98171074a4572891c7c70f86448c865523b82b60e0a42dc85b05dd48e60b2838ca46f0c441a65235873205e214dc29b0d1948ce0a7812ca463081c917c6ab0c2148b6354841ea4570f243d9522984be0e3a913c6d90d1948961cc83f4a447099c1d4522186221caa90fc26d07f145de8bb84e0a43b022c064521b84ce43a290cc0852135485e0fe82a28c571da43155215880a106a906d0750f7544de89b8530a25b18bc21286248c571914312862b0ce21b4c896920d044d484e88287aca4231b4c312520f83c20822906c1dd0c15482e200843891471eb48b2838c912b225445152098d9e1db422e846b0c49481e0968548a40b1044435805ca4070d941a5516d8d4e45b2900c089018147fe1288382a3fb054409651fb82be15ca8fcc7310c661dea8fbc25506f547d616d82dd04d608aa8f9c84b0fe947c60ab811aa3d709b41d451e38636007c0ba51af811203228c8d0eb0235460e40887eaa2db1d2484151698112456289fc0890185446e07380c6a1fb03c40e750fb84ae195a872c1030259437e39985530ef142e63fa884b05dd42c612b865aa153039406350a7880210f2852c54f0ef1427e3d3916ca13b1e848b4507b8d8a43f2834c251215123ee02391ea91e317bc8f148eb8072437a474c0352171239601a909c91c7119c85848dd84a2429246dc7a920d123663d0907a91af065c8d748c18f422302468c0412321233e12a9182825f012409748cd87b643ea455c79d1155231629990e49163055c84f48ad81d6429a1c7c7a1071d17ee2f585fa83ef00c40fb41f9806207e20fac03103e9104e0198412882300cc20844158066105204dc02d013504a60208128824f0104093412b808204aa092c0410249044e0178112816b00fc05a40b9807e02e205bc03f016d02ee01f80ba843b010c10e421f8086087a10dc0430435088e0218222882f00cc20b4221808608821c8c7a1072110ae022842a885b01142164429808a10a2217c045085d1eee3ce87ba8c2f17b430b481d91e2207243dc8f111611fee47d87fa90a723ec4294873918a21ca41cc8c5107120be462882e90db231443d483791ba20da40ac8dd1029202e46e880a90a321b4428484190da210244ac8ad1129208645688208cdf233c33748bd919e2332459c8e511c5213e472884e91232394448487591ca22ca435c86b10e922ee43588bc914321ac450488f90d6223a43fc86b10fd22a645488ba909722a4425483b915220ea418c8a910611fa647587e890e323ac438483391d220ca386c8db0e19228e46c870c8ffb235c38647fb91a21c3202ec7fd00b91fd63fd805c8fe71fd402e47eb8fe60172006c7eb00191fa63f4800c90d321a4436890522191c2e35a85ed22351c1e1f2816f071a1c2c3ce838f0cda1c1c333910d11fa23c445185788f3f1e7489f438b8f420e2a1c9c7a107250e363d0838c8af31e7c2bc45fd8bd617f28f3c04723cd462e024918aa2b3011c8ac51a18be246828e0c6a3238145be026916ea2e7098c8b950f5848e43d287bc04b21ed028607580a0a25b17bc89650ef809a43ba88fc267223d15b6024856ca3df1b0488b50e98f5243a2868c04d21a1436e12390daa17700dc85d4543849a150a08bc037022d47b604190a2844f012c1134229809608a2115c04b045508be025822e887b013421e4441809a110221dc04d087510e60268438887f013421f422d809608b2105c039041541c6025907087631ea41d845818f4e1602053c035014d028e01a80a283d317d40f4411d806e047208cc0370231031602380c48193011c064462d8be218b2845c037211504c60248130826b012409a4133809204ca063c047018d030602380c08187011c06140a5806a0292054c0350151046e01b811a825b0124096411f806e047a305c5ef0c15183e2f7860e8c5717c431546298be218a2313c5f10c4d18962f88624841300e4104421180720842106c0390419083e01c820e883b00ec20e441b8076106a210c03b0841107e01d841e884700ec21143a98f520ea21d5c7a907550eb63d483ac875f1ea41d750778f3641da306c5ef0c1918462f786108f671e8c3d944bd808e12f28edc03923b5182634f8608a3531a948d451578f4e455a45fc04b117d41be01d906ea3d70304045808d0d19102621e85f308121caa8f4c68504e609c4395850d8a1a143c014506b8d0a1a0c0499118910f4054813835b1e8d1efe012801d090912e63ce86c109721efc8358886897b039c25e91e7811a030a8f2c04700960b62140c69b03e60a02430c76b0d9617c43238860a3c717d4342820d0549478623784d50971477e0ae81d6985f4754617858f187147767748e4f09663b9a8edc063003208328ecce231ef3068c7724f399fb23a342598fda9d1f3a3c79c81b71ef1475e00a801702ed47562d2859318e5474e54081c917f947462d38a06a39f41b445751cb8bda1afc3b191caa39b1a6439b826123930f8c8e451cb8432185a8e4c6c30f731e6c3dc51c792fe168c4c251c58e6e1a643d6c79b0f59470e13382a4a38300d401d84f3095d46fe2d1899ca37b062469b51bb8bb607528dcc037007234346b983251b45)) (q (ReplayFast.packedGroup 6 0x2322965d2cb11fd4cb631d85fd11c21dea995c63b0bf5238643d88e0a4fb22d493e532982ba43f2993c8bd0dc14c9638d8798876f1cec1db87aca4a71aac92952678f52499a889d1130dbd4a6621e843921ae4a62991c1312643041c082872aa63f0204070909b01464b5c060931d88e61b6497c422584d6089436982d6a6374c4c3f553198a4603dc08944af895e19dc2535317862e09c41d753158c2a087241ec87f1079431e20f841b0d52431a989c83304360ab40604619805a03643f544cd8c32133421d453b8c3614ec21e53118cf21a2c25541f183e21052987c74d0c214c3643f881aa617148c1fe8410a613043c1928523069e2cba175c7f510960baa983c0750ae14c160798502a60701bc2b8530181da140297fc8e30a054a2e03a928aa5fb0494004821aa5f719c433f84aaa5f31ac493452f78c62104a401c07f10054bd6081918aa5df4a8408c85730e8e43aa972c44b0fed435633b868b05453f5e357874b0f65238e24c84a10d19180e0a280f70a5a04a2274c4c10189077e3018fd9088e3f6c2748e23088a3f5c24f80ed21aa077c4718fdc8ffb22dc3fe52dd862a0e02301c60303be17647ee460383be3f742748e2321aa180c221853525b943562218fdf21aa11542288fdb1fae127c97252e982121caa0f0c1e104190d1e129802321d60d1c96dc60504193de612382268fff178c2b944e99ef2180c08c80fd03223dda24ec0fd0231125e3cb838083bf114c2248fdb1fb21ffc0738e8d03be12fc97441df88a63f6c3ff80ed1c46039c74680f31f6e01c42278fd708923f6420084571fbe110c6af8d61090e125c24e84e90876184c30c861f0d1a3eb40ef92f503b23e7c857c607083d077e13b827d1f3e181c0ef820a8fff42bc79b844f1fae11247ec8401009a114c7ed84571fbe180c2218d5f1ac24544126825304b2095c7d68f9f1f863edc0ec835b25de121c24f8497093a388c13e87ff1d1a130421d861925b61a323ffc05500b60ad403e87ff04354bbe20092ef08394ba622b8fdf089e3f5c2248fd90802110c20e86071f3e17dc2298fdb00b610ec97386130c3e03b40798fad1c463edc0ec82b525d142be22184531fb611247ec844f1fae100485752e984fa087497481f6a5eb015402d82b500fa08743ffc09b0ffe20d2857c4bf0a8a10e2301c443215e3f742248fd908a63f6c03784571fbe180c25f92e0a5e710ec3218500a5e3020c05152ef897e4b9a976c08f02ed4b9e21d864309f9180e8578fdd089e3f5c2248fd90802114c7ed84571fbe016c2218d5f1ac2106c20f84e50bee181c301843908763e7c30987710c3e3eb40ec92e71dca05340ab90eb1e6e3f0c1ad821f106a20ac0fc831d02394b9e8578fdd089e3f5c2298fdb093e068c71152db8116030a857c05b0886054c0af81591e6e3f0c77290af25b64b9c7ed8447089a11547ec8fd71fbe429c21a861f0c263eb41ad841f0bee181c7cf832503b207e410f92e9906620a2973c5e325b64b9c85792e8a5d70d6c0ec821ea5d31e4418052e7897e435296fc6ab0d1a0a2430552dba15e110c96f8fdb25ce3f5c22884451fbe3f6421f92e900de4b6c2f18500a5b713cc96d52e980de4ba2973d0af25be3f6c037844325ce4ba62f184faa5cf42bc96f8fdb02b24b9a96fc443088e11347ec920b1fad42be03784430ac64b7c85784fb1fb6111c2268fd91fae4b96200841aa5bf056496f8fd725ca3f6c973c49f23b14b9622385351fb14b8e030806900ea098c1378209062a00a296fc5630ace01bc03a844308a211142268fdf1fb23f6c96f92e18de6140296fc43709ce196a857c44325c24b7c8578fdaa5bf110c223844d25be3f62970c4431fbe435422892df8866106c7eb40b980fa02e296ec7910ae14b6e3238300a5b314d421c52d78102038406147038e061c2496ad10d25a741d41c552d1810a03b405152cf849e0832966c2510415454601d9150a59722cc3bd52c98ff6237a963c0d1019e3eea962c07f016d4b0e06e80d31d0d3bc6017803300623bc2960c4531bb54afe0ab8350a57b1f241fc4dd59baa363430a8ddca33f0394163919f11f54aee3d385c28c831fd44548640a56b01c495a52b98d3a1ce43d652b780de030295ac06f07054ace03b8382a14f116485352b1916623fa0fac1d903e94abe147820aa55b0ed41df8ab4a5571d24954c41f0949424e16380e505f5207e01d803509510e3e1f082612126207c1c752a7976213545e052a586224a8e1d7921f07554a860ac811ea53f099c1d6430d8e2e0eba0f6c30d03da0cb294ec319075d4a6e07480a8a5331b443465297810605da94ac08902ed4a4e0db8e8ca5230444195525186124942947c3b1063204d2946c50724ad131e2638548a51701bc181528984da0ec2941d14d25054a1e3a987baa50b042c28a802102ed4a0e44e855a9117222c04d528186120d8293fc06f023149f60f585fca4f71b443b884370c4949e60f9873f0bf949de1f588aaa4e30fb493852758bd62352939c3b7118149c636187bca4df1f247bb526d84c60a9a935c26305b549a6131868ca4cf0c448f490e8a4cb0e743955263a26a1a32930d1e9075d497e3b8872aa4bb1d34841525b810200a292cc6c12121495e09185318a9e14c292ac311075d494e103860a90af215c1af52518bda1d8c46a524f8622) (ReplayFast.packedGroup 6 0x17cc2f7841f1de21a0c2f88277048a4e7425682930ae24ea49d684e708764efc22893c127624ef468283251add4f0602280411a5d4efe1228dcb1b32011422593bd81b642e29d8c5ef0332340c2fc8b168ae317bc6b18d011aa64e242fc8570a73b4e7434285030df20a94051808327614ee668093b5831a34da9d8c7250d0616042cd93af8b122f22597cb2b025605a43ba83cd0bde17d49da807700f211a42308385041a047c59793b10eee4eba9dac59b16560f340958169276a4ee49de93b10eee1dd41e6837d275d4ef609581690eea4eee2f785f10de6194a9dccb2b1ad20f3403a811f276f066468b53b58be617bc20f87750be217d41068659276a373c6be8ddd0bf22f329dac5510be217bc3ba865927621ddc9d793b3070a05447f253b38bde17c4633863318c94ec62e78d6aa75f173c6ac4b2b8d5e0f34095939d02d21dd42f785f10bea17cc9c391df03ae01dc03a814f02aa083432c841f1fca2cbc2a8855318ce2cac6328633272d2cbe5978ddc9fcb1c6439285f10be6152425f843a965f17bc6e78d7d1b5e345c2fc83250ae31494597412b82d21dd41e685ef0be217d4357812b270e4e549be91df03ae01dc03a8155041a196434185ef0be6107c25285711fca373c6be8dd91a2e122c2fc852518513f963bb85cd1b5515c66ed85cd1bb904ae59881690eea0f3433d86af04ee3f940958571275a1bec1498a14a75b4ea42f785f1181618cc60153a98bde17c431c863b180115c62e88dda85df17c42fa822a825717bc2f886530dea11ac32c86db00ea08c412c824d0ae204ac2e88daa825714a40a385d11b3a362c06d82ef0a722124698881506b607240954fe58eea17bc2f882771ace4ea49cc8fe51aca01149d686530dea4e9432c86db1aae354c03a823104b2037c01885711ab214e468e813d21714eb69d485ef0be635ac20f8d670d0617bc2f884a51ac6122c5d68633175d4eae3e487e4a753359c34185ef0bea01e42358463041a35ac2528d631aa617e42458bac96634e9c5988d68a74f17442e78dd8a74b17bc2fa825304194e8e0e48a52a743131496b539f8bde17cc20f539d80ce01c407680f311e122a645487f4a73317c42f98535087905a61e581690fae1f349cc539b86b634729ccc3b316b61a0c39285f1181a30645c783df226223f4839924302c605b49c1c58117dd2cc62e68d66908f00dc9c141698d5e05a41e685ef0bea211c9c99387272a4df40eb807502aa08342cd85f10bde194c6448c7d1662321431893979afe34641928db2a72b019c03481d6a72717c42f78653181a270c6028c110c621d6a423c169108e4e3e2cd899c908f1abc3e5816907960f344234a1982ae047a4efc05d10d6105a423ca190bde17c442389d31812303c4ef8c14908f0ecc2f88847171a302c58d830b0b122fb48ab816314fa456c1f2937b91fa41cc1c649df8c621d6c9c7879313bd211e50c88470c5e1e4c460938f13bf0a649bf859b023e2c3c9c481c914e123062f785f100ca018c32b48478be21d6c2cd88470c622f3a423c5ef17991d6e6b5818703324e146a88d1900c2045a0b4c3cb079a0ecc2f785f10d5e09dc5fd937b0fae277c4d78bf517ee2e1c5fc863114324e3c149816907ff4e146b5416997f22c5434185ef0be205a432b846908ca07be252816b975616945e541698be22fdc2f78bf5135a26a433d86850bd208c4126816907b20f8c16b8aec82d318c434886bd0eb61cfc185879d2262240447f88fd116a22f446a90730bf617f436f86e107fe23041c681ef01be0ba40b581690fd2211a9c7d38f270a1e4c9c94a19a70e28624efc5ef0be201b403580350cae277a9c9c7190e2628543cc937f023e4e460cc819d197d286638c871326fa28629c7cd6b198a4dfc0c881a31a6e045c6804a199432075c9c6d37f0f3128766b885f91b5128669be91de942b285466281870332330c9ab8cbe942b06740c881a31a6e4d5c68049df8d0617bc2f8803b1432285450e84ad0c62277c66e84931ba14e1e9c3815b00ce075a9c2c187270947ce8f982e8a717094410653899ab2354c1928d00a70f4df484b53859aa206640ce8d1919ba4e0e07e9381810644629bfc5ef0be201dc03a8656a6fb01c407780e911e14dee5ff87cb17f54de60798500a6ef1d243d953758d6e1d4c88652538e9a494a8a5c45f22951fe63fc8558913f0dcc44f855aa6e71fd442f90c0a6e319c433c82da90db11241fe8523085a156c436889ca6df0d4c9b0936d8d56420a8a5c24d22954dae200841ea6d321cc44e46238c4608aa9b3d32102694d96125822aa6c703ec0a68130a6c30774104535f81d6426a15cc2b920294d7618b827107514d6e308825321054d6635882a8a6af056408b532b8e624caa9aac7850f1a1caa9a9c0ef23bd4d463af910c8423094410848df91be1df29a7c1bd1d154d36394857d03a60ec29a5c15102654d26037812ca68f15f489453458c761de2864c5f121914d0e20685fa91c323842fe534187f20ea299fd10d0cce0e2a99ec84f11662354195851b0ef94cee45988caa6730c243fd53378c8a1e6299ac42723de240444284b4a6671adc34a84dd0dbd444e35b87530c76444c886533189ca454a0dfc3eb037d480e48088ff116a22cc2fe877b03d6480a993d32712014cbe18890850696055c08c487b90f6))) (q (q (ReplayFast.packedGroup 6 0x11948199035206e40c42918113101a21cc9859473890e12340518e36a8e3041c011932106624b6aa37c22b202951b60d881ad1e8e040c7c4546b8802116420d546988c615aaa33c4470851519642f8818a8c7092c1bd546185a240baa2fc45d087151766c98d950362516e98f8e9ea8b3020407080a2a8af094c8555455846e08cc813833f1ff5514e04188e4a85303f4a1452e5808a4b92a28c74706223fa2a27c011002e01eaa26c00f002a01eaa22d4450231512e875811886630d04198872aa89301bc0398572a88f4c848c552d988ce12fc96c5445a1ce43aa902c04507fa4812a21c3310419510612c8658a87f046c19983430e5550f63688626a8770cf48f85439867a42eaa0bc085010e1a329b0c46702a6505a857c465215d091e1239360816f12cc05b52c5836e4b1204dc3fd0c2a10aa03ec07d091a026aa1bc0e12135222e01a80e900f5138622680d3091a01f444584e08bc7119c2f18502a31b11141fe8429082221c443c4fd7879a3f5a61bc405084130be617918d186e16642ce8c24985f464c8c642cb985e169c2ca85a918490b0616082cb0d1950d6221807310de4c2c24380a2a86714b4093543181da126404380a4a85f01d403b861f0cb5209e4138558a85b18141a9421f9076087aa15c4c923cd50a60ac8118a84f132c21c508980e64222a12c5c32847171c23e858083f308cc0ec81f8a843132c89f541f8a0213ec35184aca11f03cc84748d791ae37ac0c28df2a7ff4ffc0cd81851985507615182a901d6028aa0dc6850bde17d4a0480a300e203ac10682a2a83314b469a53a3a7462c52a0bc5390ad550565fa863117ed504e0449118a7034efc9c054098d0a5022a08c4b31779503e023805f05be0c0a8ced19d17262d7c1ee8a82a33b46741ef940d87ca295a6b8cb8707be2d52684d3dd1ae2368c1938d08a817033c67b540985524fd415354078dba359a9e8d3e91a3931e631c8c7881ef04e407b8124989b18e46004b418be24f445a0840f189a312e3188c4aa7a318ec3198c49081e320a9e6d3cd1ba211346ed51a5a7a246946bf5405864e07d2a01c1490282345aa00c0e1010203029ffcd43030633429fec039006a0aa29f5c6850e4e17bc2fa8713054e0a8c42393eaa7f7007408c53f990ba0dd29fbcda3030a35029fac5ef0bea4b3a9e9d3d31ab54fce0ac8572a7e304641a653ef831e34da9f6c463083d4fae1a6820ca7d305349f3c0fb02314f9607793e382aa075a9f0c35b1a594f7e1ad8b04a7bb4f7468683211a054f7619183251ae54f6e0aa80e903ad4f666dd85d31b794f5e2f885ef25670964959865882571abc09593d58e261eca9e9cd370316340295fc37d257e0e0a9e8c23f047235b29e7c033006235da9e6c45508a237328bec1d922f94f2e9e58197030a33fa9e5cd0d0302350a9e4c15709394f1e2f785f308414f1606a80dd19b14f0e9d98c6aa70f4f0c9c38cd1032a34329c3c197270d4f0e6ad8d01034233129dfc01500be028a9cec33f194d4e6612a8382a727020406250d3a1a608aa9c3c19b197d36066c08da1046a363a6c0c24304723602889c45d2731321622e857298fb344c2968cfc985701c40378384985301dc03c838482d31a44889412b82d204ac1e687d906f905a60b485e1025530360aa811e968b18c46084b418bde17c46448b3f98fa18c464241c3985a30ac3198c2882d305a46ac83cd03852cee07e811c967318c460641c3833a06640c38ccf1a124df46a0416982560f3413b8169048a4e1c59c814716761ddc3ed81c305320a4c0cc8d031a0a345c01885e31a2a115436e89bd27792cee09587db02560f343ec939296734e1c0b4812b079a17bc2f88d010fb21f6c0d18cc505320a4c9c48d5716722d0459d863116892ce62f785f10eee35a42f18d670dba2ce43198b3ea70f05a409583cd270e1f643ed93930eee4e569508d68a70f0f340b4812b0fb21f6c0c3939303861ddc9be85d91a9d4df608b8061108d32ae5878b17081e2c2a0b4c169079a1d6e9ce80370eb507be44d80b482d304ac2f785f10fb21f6c329412b879a1a0c2f785f10d5e05a43ba812b03de32ac9c3937d1ad64e5432c846b08d211946b48d671ac61294245851f184d4e561e68075023e07bc35783cd02d204ac655938726fa35ac9d2938916294df63ba85ef0be217d49ca937d03ae01dc03a8155041a19649cb8b14a70f04ac0b485ef0be236466c88bf6995704ac2f88cab17ed491e230939e995707bc35783cd270e05a43ba8cab1ad604ac2f78d918c662fd2655c5ef0be2096432c80770709329e2f785f52715070e0e18a15033a329666d8777199d26b64d68ca50c7632aa4d6c6330c72329a0f7c1ef025605a42f785f1135626bc5fa8bf70c664e120f7c12b02d21dd42f785f10d5e26b432c846908ca1a0c0f749ad84ae0964118924702d21dd42f885ef0ca61b6c09583cd04ee1bcc4d489ad162a36449d8c36b16a936466d78dab1b22052422993bca48f05a43ba85f10bde11ac9234b2f803a028a2b8cd411a760c9467f412b82d21dd42f785f102562cbc2338571248f491c32c53ad8bf2358a9d4c13b024d35be4398816965716f43f24571879a17bc2fa812b165e119c0b487750ae601d4106815f02a604dc95085f3083e2cac357939d0ae235bc0cc8d08a73b35ac0cc8d189adf) (ReplayFast.packedGroup 6 0xff43018d6f0829015e0128101204e08f47fd8245207242bc8188ef7046e40540838f4700ae184c30f9033039640dc311852d06da21b20e5c0250202409c11e8ffb048a40e48579031046e405430f903307fa008c1188215041a191430e861325b63bdc6c98d95039615bc0ae8fb5104e1cac085881a904f042440dc1811f11072e0809027048a40e411e8ffb004608c4106860125b6082411b9015020e3d1c02d805701ea007400b80111b263654294850d085a072c395887f054e042440d8f89024e06ac7da878f82ba222a10ac0250202409c11e8ffb048a40e485790311dee08dc80a81071e8e016c02b80f5063a0c541a690d90e8e184c30f903307fa188c81b81f10a5210b443c88090a4a044a0f8c56f02ba125a0e5c02304c6089a080c1071e8e08c401281cb206607c418e8315042a040477b878f06a242bc8188623206e057c412c7970705188e1fe805b00ae188c98c85230bee203443984148f1f040477b821503e20c5418e81cb2066041c7a38231004a0d043c748238c2608aa3c7c74d28f640c4311903702be4282080c21503e20c5411880231b263654080834328aa1cac80a862b8c3a08aa311c52d00b6015c98c8523100e2034407886310e622842ac855b0eea520210ac1cb03e2008c10a9039047e3fec1188239202a0cfc77b822b0ed248ec24bc1991f69085e00e909a83e3072c1188023004a364c6ca862303e240e411f82391ff64054104820d26da08ac11390f70d5618ac1318381054e1a3403b849b083507c631181cb2066041c7a3805b0462008c0128d931b2a125c81b852d03e217dc3c7822b202a08cc7fd90af20620ff44118ef70a4610544378863102210b410b86029047055c87587878f0e0e02405d3690ab11e3e315837c83e3041c7a38231004600946c98d95041a3fec11990150456184c30e90eb1dee07c4a3f449782be125a0f8c3fd00b614b42168879101221c40f846238396008c38782150f1e0df210ac231207208e480a822b21ee18920e5c2310046072c3119039047e3fec10a87450e8e083210ac1cb0462008c3119039047240541158769044e08fc7fd82151b263654875880b041208349b686ab04c61164a3582a7013e513a405cef7039608c40118623207208e480a822b0ed2089c11f8ffb042a1dd46c98d95063a0cc4287810b1f12202c3ca90369017041c7a3805b00ae202c039845908b640c481a85232632203c450855f0ba607347da480b820e3d1c02b8053046203d4012944f087212c405e8e9f258a201440585210225188e10a81cb0eea041c7a3805b00ae08c40088023004a364c6ca878708be1e3c3cb843121d640dc80a8ef704663fec85790310a46188c322906928860c7498c8807101e226c45088230ab5188e81b81071e8e016c02b8053003a005c0088023004a364c6ca843b087a12c4294850d0ab61cac265889702123a7c44d8622842b072c3c982148863187c115421583960de411880110046365481c823f04723fec80a88dd041208349b6822b044e1aac131882528d5072e118821508623bdc91d81cb1f69208e0838f4700a600946c98d950a5251e421c861b0962509c3958e9f0216188e9628f88886308c40118d931b2a055c875838128aa188c80a41cb842a520c81b8231003a005c0088023004a364c6ca81cb0a1a10c441190150456089c30f877120721cac11f92dd062a3fec104820d26da4b8c355841b104b0a9c24d86209047520c81b81cb0a5208540838f4700b6015c0298231004a364c6ca8239046640e47fd90af2062148c41185cb0ba640d4379853f216601bc96e4823904e5212218c23108be10c4a3a41cb820e3d1c02b8053046200948a59485104620944088809039601dc22c838120620c7498c514b8ba640d422d84bf087108568a5837c8397009421c84b1020e3d1c02b8053046203d40119427097e3a7c81a946d0ba604940e58823113602ec15682152913089c80a5487a8423a7aa42c1cb032a517471b514b8e2a1c3c6c98d9506621d347fd8233047e40548a59038a90708c40af8382a903016c11883fd085210b4208861309aa1964234903483e3016c02b93190a4607c2a3fd03128f7119420f547988be10f2270c15f09c151c626580c2a6db08249b6820ca85b057c3cb84e188d615ba083c23109c2409c0a8810706f545fe00b801108c245fa985c48711d703a405144e181f63bdc0818f8909c2053c98544e1848a40e41188023046e4054115861f2066009411e8ffb1b26365430e9321285a42bc81883fd063a184c07d8ef700b6015c07a84e1206e148c089880710c610b4294813289c3009411e8ffb048a40e46c98d950462008c11b901504561874990942d215e40c43a3860506ca03ec08288eb04ee187c8198ef702063e2423584e1261706047da44e1802e004403d865d1116038c07886db1c6e3a7c81a84b309c1041e0a8930b020e08c46c98d9528e2405411994791ff551c60a8947b20724c2c07d81050462364c6ca861d28e24282a30d4611d3d51f6074909aa8f74c2c08382311b26365411f82451ff6409c0a8947986621da41c1530b8462008c9859475a07208e4a37530b863a03ec77b805b00ae08c407a801d1b263654a3a93210e9a1d1c9858658a8ef030c74f547581f60414118870f069a05443c38382a61701cc22f846908d6)) (q (ReplayFast.packedGroup 6 0x14a47a3807d8082016c81c8107206e115c02c8ef7005e015c07a801d002e008c6c98d950a42068c71b931f111603a474f815b2136028c81387770ab6225c44e8811229a04a4069807d206a43dc113849925f108867a3804100b640e4083903708ae016477b802f00ae0074012843909620aac11083310fee223425f9427206a3a7ca368fb50346173471b930b09bd0cc601282a085570094020805b2072041c81b845700b23bdc0178057102e4534150c439097e509c81a80d31d3d0886012843d087212c47a3804100b640e4083903708ae016477b802f00ae03d40118125097e509c81a8e9f01a61fac44d92c501763e241568227202a0d74856902e842b131407380c2840f1e2c3c19320820f041c0e5cfb5029f066477b41078bb6074202ccef702723d1c0818f8900b2062471b40ad88ce02b202ccef7028a40dc0a08fb500b204dc02d9039003a005c01180e9111611742318467206640c481a83fd02424c2c083887910e21494208410787fa026c2158823202901f60a7815b110d016e77b805b092e081c00b807d0a4240da03ec46b0f1d016e77b84971dee016c0838f4700fa072c103c1a31c6d07c615086790555072e09c8ffb00ae03d400e80170046222c074909b02b6239413b902704c60c94089880d105e07d4a444107802e040c7c4818103123ed471b814f1115016e039844308be11a42358465206640d481b9031028a016c0838f4680b711ac81b84652062117c81983fd08d240d42218073003a14b402d886328ce048625884b328ed041e0178057003a364c6ca81031f12062471b931f01463a7c243810680fb3bdc03e8f47020606347c4410781a64812080d45b1c6d02bea388e9e80fb00940579033039640c403e844f089a40dc96c9034815b0574078944e80fb02bc81981cb2062117c77b8139008200bc02b801700460094056853b020201bc06587eb0fee20444008121020e3ed444580f101c638dc81a8e9f00fa09dc104820b062a4372090c01d002e00440118d931b2a1e5c270850d06620e02080c45f0272010401780570022008c01290ab02be409c0908819102e217c8a686230202083418e836e824305747da815f020f117c09080f5004a14d421e94270c3e3a7c443946d024904060ae8fb508be037406790351d3e130421c856325e502b60579033039640c422f8ef7004640dc29180ad0bee04041048107204e07c430085f70a46117c09c8041005e015c07a801d004a364c6ca8207082e21bc438886b102222643f9880f2632085414480a3253214a4094836b0ab5085671b82a701b20334131903509d23a7a103c01d090e028c2498e3683e3148c09c8041005e015c07a801701961fac02e914d10222284435880d082e4c6410a8fb5032a38dc076945d206a04942e9836b0abd041e01182090c0a17dc22f8139008200bc02b8017020e01744358417090e07c403782151f6a060410381091f110856037888b01e238dc2469034840f364c6ca81811f12042c3c3872a83e3007400890ab0146056c71b81951f69041e22f8011004a364c6ca80cb2156056c7da80d501ba033c71b90351d3e0a2426084cd11c64b9a080c0ad0c0a17dc77b80af2066072c8188523027201040178057003a004418e8315040e4c641a6880d10e6453420b80cb090e42ac052815b1c6e03547da40ad815e40cc0e5903108be3bdc09c8041024200bc02b80f50046083418e83152632201c406881110664534065810121b20d34309861f0e2a4054443810d024a088405694868203004406590ab0046083422f80251b2636540ad83791f6a196406e80cf0c3640d474f83310982143c21c40af9dee00943018101206e041c2968139008200bc02b80f5003a008c1fe852303e24c6418e820d0bee1054437887110c6204405787f283e314b4020805701ea0074403880d10c620448a680af885250cc06584b1015e51da080c60302023bdc09c8041005e015c0118d931b2a11ac0e5903107fa188c3f5861910c6083418a821521b20d343098747085a14a40f846238242005c0088023019601ec0af815d204e221c7da8359044e033ca3046198bee0ff409c8041024200bc02b80230fd60174431886b0826121c30c862304562094443462388d6184c322842d0a5215ba30cc46b024201bc0af9027110e0d641158227205e184c32182d108563a7c25884b309fa40d2301c445039640c2080cef7027201040178057020240dc23581cb20620ff430c805d10d6180c2fb85250829180e01186030419186600e80170022032c03d815d1f6a037406790351d3e13140614603862a3bdc0809037039640c41fe846b027203d46c98d95042a0d3486c87470c260d1c294836d8bb20c021a3c12906834c342164215862a11ac00e80170022008c3cb942d06821964286925e839700948574101804600940808107a15e40c2080c6031026202409c81cb263217dc18e820c80b704e40208057003a11a4232903520621864a1a8e3680af008c118805b020e3d1c0809027047a09147fd903900ae117c2358465206640dc81882151dee188c18e8367041a17dc0e542158202409c1229039047a3fec11b90150462008c6c98d950429015e0809027048a40e411e8ffb046e405411880231b26365402b82158c560d1a02bc101204e08dc80a82310046015c11541cb8a46) (q (ReplayFast.packedGroup 6 0x4c5632d860aa6174ba403c84650412182a981c4af095600ec89350b18d560a34305861108ca42c297fc383069d4bce0728304a0f3091c3074201840241e2974c61126b60822973c083014d49f631d87310d2242749ba82e1120249f415152cd86224b9c07e9085259a0d32973c311265e082c03a825127e1485e132921694b30f7c1f28a58a5cb18bc37052e384da43a296fd34b026605341a652dd88ee1a8c8ae52db8d321cdc2fe52d98622450c0b8850b2232180a967c47722214b1e01c806b006e01a4850834893fb17c44fe9118a58b1a94961c26705454abe9369316a55718ec9659374a13b1adc34893750c764c9a382c2630d4a1a32332c16f0f7a1eec33386650e0a427294cc7ad220a49da946c73f0c76498289ec6a508fa44f20e0c6c30166070488652738d624d6496782a6a4db007c0118176a4274ac49ba48418782097417190770502210447b5189a426443227ac4f52311215e3b1821910ae49b21dbc3b722ca49ca936c631239548e618583b5247131e631d8c78a4c30dac3ac877a913f052c44f525d81da4bfa92bc7a924c145763d4915c91431a4c4504605889e18120a7c459029d48162229204a463055ca1f522d80c6503a910c67327d5482e35692aaa3f317bc96f47658eca495a8f4c7a923d11026026840890d31d7c434517f80de12728bac7a928a10a8606982a0a29719cca0d511b8d824cd2381c6630e0543d63b2928c91e319cc4784b35861e2cd2877c6b726a104a609f812880af034c02b409b88a2026a86ec5e103a110a62408428a1b708cca0250d9806a4e02857c239262942b63aa91f8a157131488d481384a6204a274c3c909d1423e12992daa0df175c9b04431849a10c20fac23303e941a6348932aa07319cca045035849e4aba819c0d3258d234606f92c2919b04e446848c58f422332458c405118922b601b88b0908b095445642ed81a20bb40f7c1ef108940c60409436a02b11649b54f8981c24e4a7bcc463273d36563a692309adf116490541dd83ba43d264ec45921dd31be01c90da90d30f7c43488f8966b097c1ef838a91bb191432187e48f1f0c543c748a1a4264d42330c2f124d9197e32f866125a922662358572911711dc38d8580910f09548ba434382ae047c1a1944a8c33173430c40b9883602e420f487981da02a2439c6ad0f6521b622d84bf087d04a629680f9025121ae020813f0fed20ce104925d041520be11c85f903b207da413c7450c15209603c80730db21b2c1814823849a18743c086589043039c262913e90371b6426848138c0e0832408c6a50df5203e07584169017039490042cf859e1a3202dc15900b60462404c6710d020a8a403c257211d2006048808f0d190aae07682aa8f1f0c4c014478783ba3de2315c6cb08e6188e351868c8c33113428f848b0c0b202c20846038f5248822b1c2c10abb039447d455b88b610ea29dc15503990b76039930285ab0b7434082d48a1f1a9c9bb44e9a1d21d2c270c6790f6513362c0850b0b8d129e3d384a10106455ca0b42898512129224bd22d095510be25384ab0d524daa215d11920de100439583170051070621581c0837f49dc0df842b9042240a214c021004a14440ba8580882f020c84d42218b12088220acc6f0b4e3272198c5a90b4e309a144c6b1213612ba110c5950b1e31d20a7c53f2415049e8a6889d0ab904863bb83251669041e21c943d0879040608592e881731aa430540b785121a32005c00b03ed000e05b8fb5000601d403881cc816f061c7c480fd029d02be0ec821a815b238c051407d806611348a6405b802e00440ac846700f5016622e807a8007016407e8f890006061c7da405780fe02da001c059002e0554001888b1c6e03f40c88f888007000c03993e300b1000e00185e5206d000e2218073015a40d402c815501f63d1c02080fd1f12015c00e8025027e000c819845f08b240e4818803300b602bc29480b9229a227403e81cf0b96147c2af407d8eea1ddc03e40af806603ec7a3813f0082015c07a8127102e04048a6405b836e02ba001c05901f63d1c09f844300e602b481a80fd1f1203d400e80230a5a048481884652072041c001822110c62044a1981b71d3e016c06184b1085d088607d8f47027e110c198410780b202b481a81212062119481c80fb1e8e14b409f844302aa041c44b85cd04421572090c0fb1e8e14b42218073003a0ff420a8863024210a220ac03301f63d1c09f83318082015c08087ea815b01640aa80fb1e8e010402b8017002202b4078917f206e01ec818813f088611a422d8033207240cc29683fd020e21bc3f5851f0661041e0118863020d0cc600e8411090e028c04b8e36854306ec05b405980b2040c7c4818d1ded08863ba87770706409a083c05b0859038e2ef81ce81730a8422d903501b2034c71b8e9f09964b5a03ed23b204d016e309861528dd01667a3804100b640e4083903708ae016477b802f00ae008c11090330a5a06647da807d019603a407180f125ca1fac71b8e9f206a201443184b3017210bc156861529110aae24f80a280fb073403b807c84433d1c00e822100e6116c22c9035206251cc0808107206e3bdc291804100b640e422b8059005e015c011914d0fe620344389319082e0c742fb85f9041a3fea080cd931b2a0364069810084433bdc0cc8fb50442) (ReplayFast.packedGroup 6 0x53fca80c5a5175553fe96e907ea9fb13fc3ba94fb8f921f82a7cd4f90f9213faa7cc3f509fd53de32f9188a10f23b4333908711f1539623994e4a9eb11f4a79c6d924d1228e0b288a2a9e317c481f548f8d8e1dc43218624a9170dac08883b506550e4e1878392a0d31ccc8344105820a04d2455d0f5112622aa9a5c6b71141497e4278328903f1a8c40f452f8d8e14ba40fc03b006a52f440f512d84aa4382846c31902e20eaa81fc50b24bd19ae1b583df061e1d4c3d087030cd6522a6d6c3b9166915e61ef830f0b02058c2bc87ba91bf523c9ba48d984be21a2462c02302e9225623786df225a12d2336d33911bd13fe5aa889509fe2ffc1f58a7689ff225433484ff1b8e2d543ac87330eea29dc1f38aed23f616e43368b1506fa0c045ec836b0a0e36b2452cb3b023a0c641d548958eea371c27f8b5503a222941e48b1506fa0dac0888fc31df6061c44a48a58eea371c27f81d116aa13a458a837d06d6044481f8fc31df6061444acb3b1f1919b6183830923d60f2458a46698b1e2f9a27fc4ff14ed15e683a839289ff1ccc5aa8759170e19a45ff857917ce0f7c1878dc70eea1f948b388fd20e613fc0b28667072513fe8b388fd20e61a841ef830f0f4605949bd84ff07260ecc560825b025619b44628aec8cdb1b3485b934a8cd32e1c5aa87590e6629dc2bc8be70b721e843ba8301112a2f622bcc3dd061e1e84284816f114a15e43368669211a2362a77c7750fc1371e2d38bfc912b2d5453b8765861e153c28387590e660f743b28dc7112922961ee830f02de2292a76c753118553ae3a583c924cd53a635b9116a9cf0f649ba48eb810623aaa72c6cb09ce528c80a84a4912323f488645278a9e141c39988911166539429352d587c61b0c13092d4a9cb525c852520d87ca483483e54e3900205d29bdc16507ca4dec886431f8c761a443a98733120223fca4788b5116617f418f877aa91f18ec2f587530f3a1ccc48088ff116a22cca4788d4a9c31b1423787f0a9bf1a0415354dd8d4a0a92a6dc6c10f6d4dce35282a6a62b18cc93c51c98776097c34e91c8a61709049b9452f8eae153c2838893116614bc89690a4a5730eec95c4b378d2219ba594c20926164c52474d13d04ce1e9c8a286cd05e2120c96282a725ae23a416c80ed212a0d4c46e8810964b2ca459248ab91fe22aa594cb3709ae2ca2a6cc0a725ce021c2c054d78ede1caaa6ac3350e55534e0c08f0aa9a300e401b83509d433edc7a481b11d41453e8a787b2a6970bc49a548a7914e41faa67c6cb09ce1bea386c79d0e1953063d090732981507e8ab941f0b01528e27394a3297d41a631d90690a3e1de299fc7a70d9a42da381c8650e051c36335870d11aa43fc381c8ff267d19ae3358702a28b1b348a247058d9a1c12a66c4630ae5532e3d286d7228953260b981712231531e3d286d7216d531699e88f2871f05941c7549da93a0ec2a61c39f0d19530638488d2a90b190c37d541f8a22144ca42868c903f01b401d803500ce507c40f54bf8d46139ca2d54bd89ce11cc25454bb83d61d2491e503d8ba240f2a5cc7c91f6d52de95a81d6a3f70f248fd41a183423822a5ac3cb244551d644c846b28e94ce63ac9338a9671b3c31252698d5e04ac93454b188c6108aa57c03b007218428fdc3ef25c530a661491fa8a63141c29854ad89e652ae35194a988ee12aaa53c7790a3e17eaa52c6cd07f1528e81884d0a943505c053549f88ae049aa4ec26707ad526e3c7872a8ec3141c3b047098cd61c241c5549987620eb418883d6882717e4209532784da0ec41d6831706324c9c33f848309024c640258028a64b1c5499254978c5e103484154958ed21892a49c7170e3a1e62a48c6a9104d523e3bc851920d118b6025804d0c59523634582a49073086c40bc839102d522e3ac830926795226354860c8ec317b43b04b2f80de2cbaa43d0eb02395216137826b0051520e34d85faa903142c39550a58e6642929c9c733272551fe36c847d0d1951de20f84aea14b1d5c852547580ea1972a39c6910c761b7aa38c4d70dbd21ee43d86dea2c719549cc47618ec2235230bc6e122c6185aa37c6cf0eda189a453cb3b1df122963d088a5114e235487f866b07254cf6399933ca8db118c20d442f895e11642175467807200d40f8545da61e51743055461804200940ba45318eae14c2a2ec4650835516e23984aaa1331a8c84c54558ee24682a28c07500de0beaa21c25505f550fe1338311078e0eba90dc3c7243550f60d58f4ea28f1ae48a3543784da0eb2100c74d040132e631d8cb88947126c251868ca5130fbc944532d8d224cb2a1ad417014550ce2d58176a85b507404182a8a84f1a4431d906910f61b82a0dc0eb01514fae338867f0949138627083ae9d9f3b3c0cc93eaa81f1da431342018d52420c100860aa24b0084892540980ba223c26f540580e64fc603b81cca7d73b3c0c68f70a3b347640cc819d1be93b3e76781871dbd4e4e3ab854f0ef94e0631781eb0c154dde0ac811aa6d7092c11451638426458a9b4c0ed082d4bce63782d705be093c979536189a612ba9adc2d705aa1b6489f40ef8caa03bc0e6535184ae0c12964c091010612aa6d8d32b0e5536b62a7877d1b6236b4964534b854e5164935533581e60c12995c40b0a294c9e394839d0b014c6616b915905bd))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd4a3f8c1b17ae2134473885106fa459c59081110b4a2edc83f88a71676166c0cf8bff0bc23b82428d47f183621345eb874b10e62142473d14717ad21365eb914717ae2134428c5a5176d21361d98bd728e62e4ca3f8c1b07922c84399916706124a4442888e7109a4204285939317c92136a3f8c1b07662f5ca398b9307922c84399916706124a4442681110eea0df459d8d071a16166c99c8bff0a0e522aa5dc80102ed52ce00e949780de046aa0ec219181d0aa6133812b07961a843d4911f283a0aa43749416a4bf497c479522784da489aa45c5ab17c952162ca8bf2a8ff169c5eb4b358956203c59a547383ee13fc5eb5455a5ae0a92332c3e50cc94c5634d9314a28b1ea48a2441388a2104a85bc7a7216d47063d3947ea1331e9c84c42a180fe0a825ddc69f1775207e8e0881ea6f71e9ca7853458d4652f2934c7a324d149e634d9278a68717949a9531b80864c6a984c3652611448e3d49122a4071cc4901442b809a10aa32ec0710cb91dfe42788b3065252ec3bf533b87b6293a8b3c36b16412ea623384fa964f1db4a5947658b4a169c59347098b1e16945d444ff8b4e459c27f85af0e1113fe27f81f70f420e1c5f2859b0f8e176454183f50ec9459e8b392810f9e1c22940c58f17e149ee36d87e6976b16645da52758b4e16945da4a5187b62942930c6a7295d190e321860c89ff498427f526f80de13ea930c59b24c1498e31d8ab9267646aa930c5ab0f8d13fe9319167070e498427f817903a229d41ee81c902ca49ba931d2610b0613fa930c5b322cd46ae35c84d90dbd459e0fb91478b1e2fca81fcfdd03623ad26d6d32102592f8e18791aa95ef09841c548df8d2a451a335c6b909b251ca333c2f105b107de0fb91668af30bc440841f78cd623f483981f70e662bda0fbcbe303ee19ac33388fd20e615e41ef830f0a1e1f6c6d688de83ef199c0fb874b0af21ed43ba914e91bf2b1446f8ac297c719ac47e907315ef36b455d41f78cd623f48398dad03ee2aba335c6670af21abc335872d0f6519ae3338fd717c6199c1ef830f207e1f1c93087db15ee0dac3354af791fe2f8c9308af7207e1f1c459884f272616aca2a4af7909e1d6418787a115ee49d2930c6670af2143a81fc59b17c7199c13b81f71fae2c3a0fbc8ff116621541ef8759061e0dac0fb466b962e237c58d46678cd60ef4333466ba4c223f483988ff11661ed43ac830f0f4236b45648bd50e66163c5f8866b180e17ac46a850717c616aca77466b97aa1d64929862f21be4294335903ea4c323f48398dad11fe22cc42a83df0eb20c3c58f836b0e6a07de930836106be08e40fb524388021072843c2f10df540fe27f8c7499231b2c2684c1f89b21b8a5e0c6b70dbd2efe3d385f10da642da5ddc6c729092cd637d84a50c5e4d0a591c6cb24c5125636f9497092914ae41d821c83ef23fc459877d11fa41cc42783b524724b54194870d065607dc295881911992b5639a9260957f1e8412f86970cdd2af60d3819f1c452ae63989344920b136426e8c1e91f3137459148918f4653ca432ca9b02463242383c6d924d507de0ec81f68ccb1c1c83a86648e07098c36682f105ad198e36682d88af315e433183b317aa199e3ac872f0cbd15e64828663157a198c2bc8735161d07de41d8831043a42b40fb457987661d6433185790e06199c43288f88e070f7c88688fd20e6490c0b68bc88af30ecc448836b07be0c3c3ac8703109e0cac38685051572199c2bc4ab987be443447e9073031a490a448c3b31122198c55c8abd879a2aea55cc663161d24161d9889190ca2cd22bcc3b310d21b0433187590af211f45dc4865a1fe24148b346638cc61ed43ba87e10cc60ecc39990870eb20c3c1ef870d0a122fc4283866b8b562f8a331c66310ca1ccc1d983df0eb20c3c386866b0a122c4c5f683cd0d6e236455f46638cc6219439983b307be1d64187870d0e06141c45985ad09fe154c3bc862f11220f345dd86b70d7a49ec5ef489187660c3c3ac86630cd64b543d1928129ea2b52331c66310ca1ccc1d983df0eb20c3c44886b70e1a19ac43485091626097c1e68abe91232f045f685091121198e43283b30f6a1dd433183cd0fca1d2c3d1873307be1d64187870d0a0a141c55c86c110d2097c2d58abc8cc70ecc331870897770c3c434937b29152ae655c899713322eec12f88690af21af43418483090240fc5df548b84be292a432c7db0e13166c27f46638b561ccc1ef8759061e1e8433188f90e12199c88688ff109e235428394548cc71ccc1ef8759061e1e8443290ff109e2414331945595ee2c42940c387079d49d65898b170a1249d293dd27b18152246a6086c11121421e3ac865e8cc7141c46a866322192bde399830f29151ff636187fc8cbf0c3c1ef865f0f5a421ca7b4ad184c60b62554cc9911562aa2526cad1115629323fec6c115ed18a636386288bdb17b43fe91caa07f1e3c81f48ab87d622aa429cee5033e3c123e3c4ff16a91f0e1b592808c4f099c17d44ffa9f21d6427f83d90e661dd4a7f83b329fa0f2458a836b06120444195884d10a241b442988e706be49849c982130c5e2f64a2a83ef0f8e1f0c576862704322fdaa2acbff0fca44c4a2a8bf68b17162c5d554ffa9fe19a2a81c58d17f953fe27f87c90eea53f43f294f9135e26ac27f83f90d9a) (ReplayFast.packedGroup 6 0x148c5eb544f82a2513c8fe551d97260f6c5af551b81e2425aa26d44d213546f68de9519832a060c67f551793a2274c9a183feaa2b274c3428727108e0ebc1de8b9289e301cc27880a2aa2733146ab827d1aa5544668d8ce1036234da69dcd3b1a7e09f4661550d90ea23cc83b550b9aa635641908d5aa37b46f468054fd88d61ee2a78c06b00ce0bea6bac07300e21ee2687cd751b4a0c94687420380721a1433982a7040603b403d54ef8b422ffa24fc49f083914f62f885f30a7a10f2646cd6d0bf2361a643cc870c6632329d6d3ad1aa54f669ec8d5aa9a3132c64e4b438bde17c459e8631168547462f28d6b23a24e12a5ecd050a463662a53c1f3159552762f785f100e601c432b549b8bde17c46048631181d522e57882e31595520e38c87130f3217643f154818bde17d4146824f0415501e6b594071aad51c634185ef0ce617cc230945789561082a09c10328255036a24933188ce1402969d2d317f54bfe23487b8a4cf05a4a689266a5a71f1c63b52c788ce13d42b94c738b4208842cd8c72a53b1f1c5fd52878cd24ebc5e546698b3619a2940d49d075527d63e389f4a49b14bc3be523d867a0dea914c6c1222d484e367876d0c59191e3239494a34f00e4a2b51818d624cc28b2c2c111f526764ce89a100f5443605180a90d4a505a02cc04d00b11006239849f08021342877c6af0f653a9e1dc92288d7f1afc75346fd8d861bf2186c6af0796099c18687b2a14b0304900924ca13b116c21e505782d21e9c341848329351c36283875d0e192cde2f58b368f7317c42f786588dfb1ee437e870125a51bf688686fd0f713d361ef90ee9e8f1a4c3d64ea787b62f8c10c91a7057538f6129820a99430c5c13883b0993f505c0504c9b9c7a060c7e14c399d5a3f340d88f56986b3d1c0d88e9e98173a9c0d88f4c980f1ec491e86e097431d04088832c973b047459d929c9737020c0144b738f4e52025b4c169007200dc1a74b3582d201ac01c803700d24bfa567c16906960d0c1a8474b88ee14520b4d4ef29fa1d2c0b485af159d2b66785852520ad2b3e2cd87c695673a540de8f3e955718ec3198c0a95532d6427f8b8c94d3160c5f84a5f972213fc5ae4a59a2ca47123a5c74b17aa29640b485af0b422f2a52cd48b2a19228e1de88a28aaf1ae42ab46618d4a1982526c4770949279e34584a482d305a4a7e884d909a2d7a4e5c3eb15b11d1e3a987468e230f8c38847fd87d62d4a3a3d21315711c461f48b468aeb2e640fb8b688aaf18eca38452f8aa61f1a0b4ca590b4a05a452c874b0aea4a020b4cc0729fa2964388855702d2542c3e3874b139614bc5d08a69169616ac4558b9c8e232b4ca76452f8aae53f4a858a590f8e1d2c2978711151230e45b288ab0b5630d2388cc070d3609dc2ab94fd2a1629643e387530f6a1d343a3874b0e5a1c4c388870f0d4613cc3fe8b75153649dc48088ff116a22cca53862f0c66327c36391a117ca18940f190150d1a12bc23c935e8ffb53f4a858a590f8e13cc3518c070d3609dc2ab87530e961cb438a87130b5a16ac23b9081228a12943fe840d0f6e240445a8b3529061b1c3198aa916f9272e5558b59194222ac2d58c9a8a5f155ca7e950b14b21f1c3a58bf10a5e0f1c526452f8f6a53f43a587170e264b1c95189cb07f20e94366909913ce14bc56749cba4362aca2abc5a714b114be35294f082d353f43a98c0703ee05a429791c511da41b4a0687ba8a5f05a4a7e81f72a1629643e38c070e961c3c2ab88b314be19945ba85ab16e6153c85292b10c662d642978b7c8aaf460447f9286838303f40ba4169877a1d2c0b483b9159105a6a7e8a59180e1d2c18e872d077a07040fb87531502271c4e58c1307ca4ac484e92ab02d215542ab80df261507063a583bd15020f94a7e950b14b21f1c3a981650e264a0493a819f267e16b457781c11789296660394fd0ea62e6ca5e83bd14b152f6a5e8b80aa1f1ac42524a59a38a23b48368a590f752e6e3a594fd297a2e6c0fb8b6ea97b1d2c5ea8a712a161d2ca5e951111fa1fb42d4950eaa2349dc5a7550f980e1c5c8e283b32a22543c5d3551187b20fb48f58ae6aa1f1c54840816308ee301ca7e91c507661d4c3898711078a067c5e58abb0b5a099c3588bb924fa07045e8870515cd54363a58bd4a5631d4ca7692b11571542e2e587b50e8e1d2c3f0465f8776197aa84c17925e2099c15355078b4e16a4616550597a6160c5fd54ff8b5e2fbc2c68bd2a39f473ca4151b3a366402aa7ec74729fa2f4a553c631154d53f63a585a70e8e305aa7cc75f16b51ef635b87bca9ef1b3484c4c07980e1d345e654f58b321f1aa79c5ab17d153c61d2915d285a07f489552cb8d464512603c5a7180d322629c8300980f1d343a58c0695a7240447f88b5116641a2559cad3149b2acc2d58a4c99071d4c96594ec98f731ec644863319052cfe63c8b3ea9df1d2ca60d281297b2f54a45c59517914a062d39280996b18e43188cb4915322a431f5339863e53b2834c75320d14bf622e843ca2fb02240ba51678ed61e6288bc7530f6d234e184874111a50af637d86a10fc1078e12481e3057a089a41bd0a52562445a119c23322f9205640a883725f9451e149880e9a170a341234d0781d60c125f2c6a30df613cc3f04bb79c3e068c77048a788e6214627384a4909b)) (q (ReplayFast.packedGroup 6 0x145e2b8851729dd17a6a8981ab030633022b8c38b183510f668e81b719c502f6342867b07fe02f416c83670716479410187190e26290460d884d0a2e0b468e88798817b02f4168836987162902168c43d109902f618e838b04061b6c3ef80bd274a520a05ec14d071602f418e83d702c61c943428673054a51648408a8302ce2fca05ec31d0d0a19ec1ff91e50716053410185ef0be217d405e908b05a20b64115836700e201d411881171a82338469f8d5106d200fc1eb81cd2936303c60482771a6e18d44e793bc85a30f546a382d11a350f5601b85f50be6022407e8028817b0c741ff838b029a17bc2fa83d5017a01d4106870a87ab0c74101867b0d0a17c416d82d9212a17a205ec6850cf60ffc8f2838b029a080c2b880bd07a915c62f8812d0ae200e484a91190112346a2b8cd0f0ae20e648be43d5a5ae0c7433d86850bde17c42fa8011003a030c038822b041a23c416b857107320f5205ec31d07fe0e2c0a6867b0d0a17bc2f885f5017a1c2c84a820f274a0b5c14c873f07a20e6428b8d508e7f0e2c0a681cf07a20e648de8cc28e170c741c5814d0406343c2f4c57107320f4229ec67b0d0a0b5c1b38dc88a2f2134a4d843d8fba30521ffd3d515e10e2e0a6812b070e0f2421e838b07e648ec17e8d968717213421e814d070e0f2409583b304061c642f785f10e26303c6048acb172630543b1863104be0c3c1c58867116e1c2c109851707fe545c3cc45178cf61a148c2443d8fae21321ffd49d26a10e1e2f88c0f0ec62c842fa812b0bde083c2f483091812213456582ed0e7e1f5c65d8c15293635fc93c8791115e35f43fd851717ad0d9e2f885f502df0934115414da7aa36841c38db5029a04ac10185ef0bea05bc1078d7305db2c84a538c08829b080c6d183ff0cf61a0c34287270ce605341d782ed23724574a428c1a85db080c590816f8e4e368c2f8871306960d3484a93d6829b080c393871302de349c0a693e9069905360a68b2082df05341018da30e4e17bc2f885f50e2601041ad813d1b0608ac11782d110ee4254118824d19da364c1a58dbf01a2254c59e8b430c6a465a0a6c2031b4617c42fa831d06ce05346c1822b045e0b4443b909500ea09346768d931a1236fc9f38d2702de045c6a1416f80fe06dca4d82ec829b080c6d1836b063a17bc2fa835b1a4e05bc0968075029a08349ee416f863a080c6d187190bde17c42fa85f30e2603ec08193dd1a864e941068dbf00f218546dc843b087a14f42db8799155a328c0b78ba287ff012402583fe870f0e1c69e812b16420efc5654d3d96420f0c60d43879b424f5410186850e4e17bc33985f50e260d2c1a681eb15e230241c3862f1c7a04ac60d86992a2a4b6c153866110ea0b8460a88cb1a5f1ad4370438784061c9c389834d0e32213410187130f3205643428727070e2e4c24e83ae870f0e1c1dc952b2a4134866908d350c2a34ba68dcd3d1a360d6c6a04d299b4a36141ad8d28a7374e6c6aa53d7a7d20ffa9eac5f10bea0ab4117941d07f23612960c58117e532de423805f082d0ffe693835b1b05080e65b93d7040600ec9cf806500ee01e41c187dd2a6217841ff523d80ee01e41bd523ba916305265bc203196e17bc80a4cb7840609fc9eb85f1196e48ec2308463181e340c6ea85d317fd48ee9cf8202996f080c9cf8a410256080c13f93d70be201cc03b807908c20e0c3eb8305212e32bca038cb69a07340c6e94caf995e3592850d0a108ae11546ec50a1a58237726d0c5f1181d340e6ed86151b1532be6aa86151ad5323e03b939e840717bc1018c08990f114422b8dce9903055c91e427f8be217d49b242038be2303c9ea833f040618cc13f8a4098ef17c42f9843d0b6e10ea520ca4118ee169c6574a418b42166c647427f84064f543eb87db04fe166c5fd4a079b9617e46bc49798bf224d66be85231a05199e66a8cdb0a4632fa19fc7dd109909fe2f785f1190e3202119d3990df5080e9ea93d70cf619cc101879502be0e0c9cc80790ffe1bea101d3d71ba23774119820300ee09fc91e8a4084ff08cc101807706f64f5c6ee8dd127aa09fc333833f1481199e9eb85f10bea08ac6c786850ce60a8c178952484ff4f5c6df8233040601dc03289790d0a1c9c2f785f5041635fc8508acb04fe3374423952284674f5c342867304a209546bf8da1046636fc151827b159508ce9eb8ddd1ba24f5ca8f95291a31080e9eb8dd11bba113c01993d50be217d41158d8f008648ec13b8667040624d41bd923d063a0cec68c8d7f028a148c1198a07019601ea49ad3d702ae2902101c5f10bea08ac9eb8d8f0cce36fc101815b02ae35ac0cb8d188407080c1bd46678cf61a142f880470cce24d2101c6730d0a4ff433d807b05f2204410182a2a47725e49eb923b02ae48f41bd8dbf2a421a1439385ef0bea1c4ca96523ba7ae37746e88a41aa3e34624bcd3d71bba4f543eb87db247635ac2e792d2926b25e45208219126954c6a4d8c14aa5f095499a53d5982a526c9eb8dd127aa2f5aa95c12b15954f569eb952b27a954b696683aeaa5754a42928d18aa530cf450c53d5a7ae1a143938dbf27aa1f7ca908795075e37749e485231a314f5633993d4aa4f4eb46b5484d909a3062a92d41d15e14f5e3c993d6aa470ebca90cb93077a306aa5ed4bd1b3d5076a0e8b5eaa3f) (ReplayFast.packedGroup 6 0x164e653939d0676356c0d28d0084b309648704545868a4e9229dc5ef0be21bdc87d449f81d214ea150c0e913d9015e05582330cf61a0c39285ef0be21ad42c98d37148211846b380d30b02064c0c68d5b1a023de46b485cd08a6127c243854509a2359425984df1112226c02b82a102ca059c0a68b9718ae316462d908b26c60f242d980bd18ba1a6439b91328a8b034c05585f1193a429c25884df0a8a22240a68802893f11846b380ab0cf61a0c2f785f3083a01cc22c80a909a23594095849e948334dc0c88cc48b27164c1199471273d127e259849e8b27164c11949ed8bb6477a4e7c9cf18ae165463049cf8b42162462e459381d24fc49cf449f893e30842ca8c1c893f164c2d48c5c88c317bc2f98461093d26b602481030f2d1ad611992470d6926062eb93288d6b08cc35a895da80a4e7a35ac2331ef21ad239fc7910ca51ad605582330cf61a0c2f786b5202a134235acd671ad21ad411987190e4a17bc2f88713193a3594259873f0f2e040c2a48d1d0a5a314462988c11ad632bc3198c5504fe1e62460c5ef0be651ea39fc73f10a334040d18cc48e7f08cc07e85708d6b359c6b480ab0cf61a0c024804d0c6a347426889ed1ac915c69cf8077023108ce1198d630ae208cc5908d628467178411946358e321c94024804d0a910f56023925a846708cc31a8d110d061c941ea8581139e15c631a8d11033e06746db8cd52872211c6d48049009634b46c3835b12b90f561ea82330c6a344434187250ce61604252819d01fa436466a437588ce4fca119c23306ea2b2c59e8bfb0f960882119c3750bde17c43ba82330ca61bcc3e6873e84670dd456586351a2237444608dcf190e1ddc6d486b5273a35dc9e7823f046621443e48dc10c6a344436d86f912a636646b180db02924ef48cb827704fa0adc66a903119e108ce31a8d111ba223046e787771b52055c3ba867b0ce6373411986351a221ddc6d481570eea15c42e994b71ac523061ba8acb1182119c39f87cd10a11cfe56586830ce61cfa460c6351a221dd49f9473f894a1cfa428c5890ae317bc2f889ac86eb0dd43ba85710fc91d8e07d91188ae315c41ba80bd159616242c982210c5e1a0c2f786730be204ac37984a5187630f45668731239e456a2b8c375159637442b885ef0be216242ca8cad0c6632a239fd193231d15c631a8d110ae2335439f895314811cfe66a86351a2219ec33986fb033a4f946b1457182560dd43ba867b0ae2506c43c82bc8ae315c42e24657a7f6426a2b8c6830ce621421bac3750ae21f5c1108aca8ae3541456543758fca0dd46e88acb0bde17c42c48bf517ee18c45fc43d583a2358a1bad37f293a230433d86830bde17c43c887931b9e36a40a586571b9a114c2b88d9921f6117c8a08dcb1ac6174c1ba8cf109a250421bacdcd01ba1d8c31a8d1107aa26046a58375030a08f46db94811aed15c66e68acb0be217cc12080df0e7e33c44c08375008a01046e585711a5926063418673005a3354403c4a528b11cfe6e680df048218d4688867b0d0617bc2fa80ab007e0dd401693cf19aa38f48d393a5108e372c268943f1a9612cc0b6898086eb18d468887f521e6217c1ba8367063a361c84593e08caf052c9bf949d118218d468880370bde17c423490b3100e1cfc28086571b963664262824d04a601142248cf11b0e4f3c06887f521e6217c1ad83751a5a2d0e18e908a959718d46888acb082a2cf663986351a222b2e09581d11ac62b2c66a8cb71643061c6a54acb83a229060ce8d62939f358c4a9c15521f923c602383d490ef17c42f9909c8c6b18d40cc8d628c6b07440d18cd501d21a0c33985e7094a18d23b1c043007e1d8a3cbc5f50be600d45cd476399e2361c162c249058a22fa39fc5ef0be208c412282411ba2366437b84690cad1c2e16392008d6b010c13f8d868c6b06340d18d4b25e2335230bc2590f2e4bfa2f4c255058e0dec84983f1240250fa2b8c4cb0a8a110229ec7270e2652041a693f48a2f0a4c17e443d810202821ffc2570dea195a10dc23706b6086a1c8c2df06d20b6a1c5c3df15bd0bd606780db19d10bb64d89279123d0b463198b44829b10f40d581ad19bd02f605e814d06ce213416887dd148102f605e83d905ea2bc40a68b5f0cf61a1439382d7109a2a0c1ee8b9305da0ea21c3c04700960b7a17acb5f017a0f9c54142f38dc244547a3420387620f4a0a6c20305e605341e48b9285e702f41ec86850e4e0ea45c94203829a02f45af83db02560f64101867b0d0a1c9c2f785f10e26303c6048af1159621343b1869b04be1f5c60a92f329361ad41a583b305e60e4443388b7117a185a179c6830e4a058c0b692c0829b0e1c5af40bd96be21349ea8af1017a0e2c0a682ed93a217c460785ef1812306c34c836929020b841d982030e321c9c38991c511ea22f428b8c150dea0bc417982f50f320bb41ff81591ef24fa402c8c8d143a0d6c69042ed84061c9c2f787131b6635fc6c782ed06b60d3c9f48d348a2f17c4607949b1a5d0ffe1a783d686d317c42fa824904550cfe9cd8d58817b0ffc28b853d017a0fd2168c84d0406520a05ec3ff0a2e14f410180bd0ae21a1433d91e5029a1c6438983991642213454183c715960da419f82d10cf61a1439385ef0bea1c4c1b38e3d293a4dfc16c834f039a40c49f485e91a75))) (q (q (ReplayFast.packedGroup 6 0x32c0dc81b719a632f426084cb19b2031c06f82c7199504861a0805707fa330417a8cc500a210340908cbd0c32336406f8ccb058a33240ae85930b96176c3338cdb091614b4302415d997e330402b840d0e4e1c4c0ad815d0a7a333c3338cc7069e0c949ef459385ea164c662461985ea33142ef81d082430d0466082f5198a032c06980d119b2332c2ef861903ae1cfc66e8cbf0e321c9c389807702b605747f2853d199e0d3c3cc8cdb0242331a30cc0d319b2034466582f5198a177c296935319b50d0666082f5198a0d042968cdb0bb60bd466281550b27032c0ea434180ae0ff41a08cd905ea33140aa80510196015c30c91bb19b50d0617a8cc50196038e0aa80e285eb015402b80d5019e0bd42c993c5197a1cfc1628cdd1992130466b83fd0c2a18f46608821198603e40d58341105a10b498693a8905b130466b85290a5a336c2eb846702b215aa1a0c59301aa18f46608055278a033c65e82f5058a332439f8cdd0982335c30a8821198606ac416805707fa011c06587270be21c4c65f83410a5a336c23388870a7a333c1a78cc7064a0d6c58343418682233231ec0d50b260bd49e2873f19ba033c65e82c51992130466b8615105a011ca09863c905b015c2f785f1007222e4512463d8b26035417a80cf197a0b1466493c50e7e33742608cd70c2a1a1439385f1198620b466883af17160e2431e48b98bf2331a416c59301aa0bd40678cbd058a33249e2873f19ba130466b861500ae17bc2f89481198e17e4600463d99a60b1c855459385ea037431e882d087a011c1628dbb1b16164c45c85f50bde40d46bd88471a2a436c13b880e9173037431e82f5105a10f46dd81851a9908ce04082328b27037431e85f505ea17bc81a8d7b105a0b146c581d9010210f406588290b2634c441782331b89164e01a89ad0b264f2a417c05301960d74989463d85ea0da406793a1140e2574679805705ea1cfc67d85f50bde40d467285f900aa014c6738615141e2c8431e88b90df220aca978277105d2c8612a85f50bde40d439387130eea1be442292be941f33e467d87190bde17c4389879919d61ddc6584a07819e4e844ae8cf300ae0bd439f8cfb0bea17bc81a8ce50bf200d406585f108ce41bc66f836919ce1854513888719d60d6c5bc495d897e156a260c4c10ab520e602b840d140e1854646455b8be217cc2ad473f88d214ea31bc83902490bd606d895d05ea03749d08d9c8ae306640c38d05108e34fa2afc5ef0be21bcc39f4233858e030202bc2331ef2015a230c5ef0bea360481a91a484ff09fc6c040578466491c11985ef0be619cc02b868328ad015e02b823308c2157c06e80db105a367404080a1033e36ea2afc2330ae24e7c03980650bde40542af846100ae00ec9c2863713db061c0cc8cfe8c6f4edca01872521424e9c38c85ef0be226b420b8549278204ac59089ed0b4e325c64c8a0f0c6e18cc0934b21a76e066463e4acd833234524f6c5ef0be2319c63293b318d6318c31887dd18d115c64f6849d0ae12b2e2f785f10c7618e4513457193da047c2b88057067a1d8e0c38aca8b2701243b14571959a157c11984610cf61c9c2f786730bea1c4c2c986fb206a15c41a5459380ae061c02b87190abe1c4c3cc823308c235446a68593033e30446a186dd1a7e15c6050801d0ae12b364f6811e9597067c6a149ed991e08ca26fc45309be45e42ac495d81b6035466548c18a5a1fe245fc5b525ad21ae11888bf234920b606e940a8def3774a0c8dd68d6b1be43f345939a9e35443bb8d4080af08cc4ae80568abf2304119405780ae08cc2f785f319c651ec2af43ff8bde17c41ff455fa48e35ac2c98d53047e00c4023803b0be217d46b384550abe3de46b486f71aae501c35a80df13da20b44358d1d01f64464040951326ca35545a181f493db037c4468f791ad217342718487091e516466246f78abe3de46b48d671ad6011c01d87190be217d42f98713058a355437b80d9198a020401480fb1a3a27b46ac87990eee0d6c5bd94d1195d27b62af80470be617d401d8d670dee03646628081005203ec68e8f791ad20b1407287190e4a17c412a90e108b2359465785490a5a2f7237bc5931aa60b146aa81d901ca157c7bc8d6911e235ac6b38455047e00c4023803b0d0a1c9c2fa85f30dee3314040802901f6347409f931b06ba0d6c6af8d59058e09540ab8c8127320c0c1d788898fa20fd237bcd55008635ac6b384551aa608fc01886f70fea20ec4448d591aaa35ac11f85ef202a4fa465792eb1a3922266b584551aa608fc6aa804300621bdc3fa883b012a0764342825521c211646b290af278e0ab4640935905f51bde7bc8d69027e4f422afc8511a02157c0a286f68abf011c2f985f5007602040148d011ace35ac2c98d53047e157c06f8d5728020b1c40194132769200e6af8d53058a35540ec808101c2340439286850e4e1c4c68e810d06ba451c9898d5b06a20ea4414832721b60ee4580455fa8b235ac2c98d53047e00c46b384551006453444e87f7111a121c7bc8d0108aa17bc2f88d690b9a14842718c790abd200e2f78045202a359237bcf791ad11ad66ac8d6b0e321c4c2a587770f321ad22c9cd6b0b26356492387190bde17d43898f791ad21e643bb86b50a7a40d4a4088f1198a4fbc6ad46b58cf619cca0386fb1821) (ReplayFast.packedGroup 6 0x289219fc33f0959104e2f5918688233e6c1938fc087ab3ddc9498f3687132744034806700d601b44ce858f134e16bc2cd89aa868f137480843418e8a48ba19fc4730a010b1e1e491b6858b37cc77181831da50a060a38f0084b325ec27f895a846725d427f8990844301a4033806b00da267210fc57f02ed08761e5811484371a6434e892283eb25d44a7836b148d07661e391b682bb17ac3f8883f050104863a49260822b098c35793fc81c7012c023868b0cfe0b7a005c5f90016104a058c459248502be36e8455232d025e87b926b044d01fe1f28ade80a74a840b4944a809f1e8c3d483d0801b0c947864009801a002417a81d11a39002617a800d1a3a002402b840d0d0619cc2ef8d3101a6201c66f400d801a014c2ef804e80ab31cc110841480a7003400480cb00ae103434187250ce6129494d92f1025601462c082ca809f0744006c00905ea1c9434287270bde17d405780e3001a359c06980df19c6355c04082c5012e40c481a843d021a09dc1d781151432356ca85833f077a2c02006c2f501c634dc07c80af0012014402a80530196015c3928727001a005c00e810d0146426c243807f1aae034467184c11aca0ff40278d53016211a41b38d5503b209646ac833f02424c4c156885910de3e241b9841109ca53d2090c2f5001202bc0718d3701f200343928727021a032c00e909b00fe355c0688ce3009e354c05883671aaa07642608d6504ee014c6ac833f04364c4c41d8829103207d4094831d272902c617a8057081a549c058404f8532013a058c7250d0616042f785a70b2a31c203fc01d1a6e0284027c1931ab5003617a8d37001217bc2fa809719c6034403f8d57206a1cfc6a9836912ba015c17a8d6507fa35ac02780530066355465781d9001a1fa443f8835013602c410e40e380120bd402b840d0bde17c42fa80e31ace04843cb80970096013467180d11aae40d439f9527195e289a090c2f5001203f40ae8ce301a204846ab415d85ea038c4108d66824334048a381a51ab5038e00482f500a6032c2f785f5024102be00482f500a6032c2f785f5015e038c6b3812181a6037c6718d57012e23c481a870b1005038e00480cb015e105c09582f500ae103439385ef0e26038c07e8d010a4a057463f81a51ab60a64a938617069e4e2459940e385ea17c43cb809700ca012c0268a3f19c632bc068853b1aad02be00482f500a2014c0658057081a17bc33985f50e2634dc07c8121043e025c671814d01a2355c81a873f1aa6549c071812b0f661be442282fd060a0ab41248d55067e049440b80ae843f002406586830e4a007484d812b0b0253020aec0571ad2164c28f887718da14b46b2412185ea34dc00480cb0d0a1c9c6b380d301be338c6ab82c5206210f46aa812b1ab60ebc1198d5f06ba0e245a5411585ea354c1628d5503b2032c3938713063a0d2c08a81f5105220bc2f48d5e81c734dc0a685ef1549025e01a85f50be60f52004c12101ae05741a085e50b2621dc0048d9b1a46035c6cf852d05ea355c06593e301ae033467480cb00ae103468294bd0312025c69f918d096244fa004c5e50682164c43b815d0242033417a80cb00ae10342f785f10e7e038c0048369212e34746718d691ad635546578d6506ba14b46af8c93058e4eb4900939d23790026071815d0242033417a80cb00120b1484b8ce28013038c2f2873f0682164c43b815d05ea014402a80530196015c2ac90971ad235546578d6507fa14b4216834710fa002410f455981c6057417a80cb212e3472071c5e50e7e0d042c9887702ba0bd406583690ab2038c38c87130f3218146ac40e386d21cfc2c9887701c6254c2ad46058be235a46b58caf0eee2dea071c0e30a7915661b4833f0ab243b22c9c7190e4a164c2a4455986d21cfc03b81551fca14f443b855b0c0a015c39385ef0e2634cc69a8cfd1a3e34942ac93088c0b1c4c38c87990c0a186431e8d8f06b636ca31ec5ef278615640918a8e8c33015c2f789350a4614bc68c8c7d0bf23252302cdaf06b636322adc0570e261c643cc85ef0be2186449a86051baa156c6ee46198e4e1c4c1a785ef0be22dac5b68b0510724e5a302c0570a4614bc63e8b708bcb0d040ae812101ae033406c82f50196015c39387131ace34c467b8d9d1bb20b146c590971b560d6c0ea81551a2a14f41a785231af60c94582434182420d0406c82f51ace035c9a18d9c8ab717e45bc4341819605748ef83408ab3015c20685f9191a28741ad8d1e8683119c0ae812101ae033417a80cb19c6355c26286f90a010576090815d0bae036417a85e51acd057609080d905ea1c64392815d0a9216c42ad85e11acd057609082f502ba0d0430286190ab2177c68e46198bbe35a2302c057081a176e3418673095915662e580d7019a0bd4028805500ae17bc2f885df19c6355c6b2873f058a0ff42968caf085a30c46498863081e225c2ac434182ba048406c8057081a1a0c33984a91a62374c6ec852d1bb2015c249851f1845057609080cd01b217c42f988770882132c67b41219982048466b834105ea33140658057081a1a0c33991130bbe336c2568cd90916147c0698cbd28422a140ae8cc28b27116c7f243418242335c2f885f30b2621dc1a084408b27048466b911305ea33142f885f3228210ec7f28341899633640698cbc82bb)) (q (ReplayFast.packedGroup 6 0x38e47fe4121824226c4008806700d60c0c01c893903e605741df8ffa82bb0ecc3d8815c8657045401583070022019c03583030d8600d401c86af28ce447c15283b312f6096c434895a84b3270c3a9832b120222f4008806700d600ac1818307024204543618039137626c4348863b0dc20b8c48f825928ce447c49c897b07660cb2195c32b02290e2601c803b295e183c34792e486ab05a4842402b805627243ed938f13550d1e2cd899c865b0c2c96a415d824209dc0088035007200eca78893913621a6c0f9815d1c5e3ffc236848923590c1e01589c884b30044033806b079a0c0ca33400d8642003210ec03900765222015c32d06aa00ac1a3821d04b24724171830712a9096610e8347065a0d54008825912510876008821d0b4e24ca10ec34700561a4c1c4821d12a90e26196835500561adc01a803907d20c1c45082e1076607c448f4347865a00ac36d8341068e247a1aac72d0e721cdc0fa89f8868f00ac08a82e312b60c1e196802b0d261adc01a803b22760c1c48043418022019c01a803900d61ac4133830305490cb68df85a713ad08761de83e30439096612c8926865744ec4ad423387d2256a110c6c70c8d087613086fc805700ac11041d98d3e0762015c02b1375076601c803b0c850456008892c805700ac2d1899308ee207a015c58d134d004608a802b002208740ec91a904c608841c4895b137625ec4e48f4d220a08ca08ac21d00220f3408a4233846600d401c8f470b460ecc9ac8992843b00ac00882210712247c4ad8233043a272434e825912f646dc1d99299122109663af865e843b247c008802b058e25ec1dc802b0022256c163897b061e0e241ef82210466247c46c870d0d6e1b044d1821d137621844cb42338e7a1ce44d88121139108761c486bd0d6e00ac3eb8a3683eb00e401d86a90c2105b635b86e0802308840158039007624e4008816d136204843a286110d5214ec4e4416d923e07cc0fa89c9043a1ab40b6421d844200ac0338039007601b44c9840f0fb21f5c4d58503068e26ea0fac91f03e617ac11083890782471447a88f311da22d442785ff12b61d043ce875f06121fec28e832c82db00ac3ec87d700ce00d401d806d067e12ba008c939044200ac1c48067006e00d4008800f002600e40368263235226ec11989b103ea264c3589273054a0ecc170832b13921e8c10e812b04b21f644bd817d263a269c4d58111132e14040b684d91db10cae34886b7006a00ec8e288f5060f22f49b086e2846700e401d834083eb1694110402b871207d44e1872f0ab200ac119896503ee261422c894120ee0f040f9836b0612497a119c02b03ea15641c489c304660c1c4aa92b911ea23cc47688b5116641b42d1895f065641a44b7432b806a00ec9a2922912c10c1e119802b0ab207d44e1826d08b224dc83b88f50b4622d44af931524f225b431d85f10da625bc84c858d12d108ce11981f5078a1562119c3890f3a07d44e18753005617ac0fb872f238a23cc476906d06560c1c46a85070a1208cc22c8989131616dc9148982846707d44e183890ea600ac2f5879d0ab208cc49c430793860d9401581f507121e743a985590bd608cc34e872f0f5600d401d830706aa2da49a59189129a1b0449e93450ec90cae4e1802b03ea0e248e288f311661e743a985590bd608cc2fb872f0f5642b43be939306562354183838316d21d3c4a5894526f616344a3438380d201ac1c1432b80d200dc01d806b0a3614641c18efc846741dc1e0836b06125312015c559071207d44e1872f0ea61e74034803b00d6177c47988b300560e0411989f912d625241b583c106561df2119c02b0bbe23b48368389138600e401d84370c1a1a7c35485551272177c47988b3071207d44e1872f0ea61794119877c8bcb07d42ac83c100d601a401583810bbe23cc1c489c30e5e1d4c3ce803b0656168c4af432b909e0dac184933d0656148c6d34555a9da27fa21bc5df11e622cc0fa89c30e5e0e243a9862f0ef608cc49c802b8bbe23cc45988f5117a07d42ac869d0712270c3978753007200ec035806d063a05a422c85e5261e183c34f86a90c5e196c3bd877906ca152c5b4871d0e5200ac4c2898f12fe153c35b86df1312135c21b89828057052c01581f712ca241c4b785550d6e1b84173930a8bcb27e44b584ff1319177e0fa89c30e5e156434e83c50f59156e34f860c8ab3247c8d489bb04c60e240fa89c30e5e00d401c803b0d6e1a4c2ac82a527fa0b841d98f4711ea22f4370862f0c7618344d84559844207d4358853b8b46264a0fac9c903ea264c12c89a700d2019c035806d0b1e267212cc6ad006a00ec23b84ac83eb07d409089b113860884207806b00d20e0c033825912b613fc29d8277060a15641b5893908b225ea2acc035007200ec8028e3f04fa40aa29dc389081e00d401c84ff0a761adca13891f05c2098c35782a48a77263c10e892484b346a448f82210a76116412c453b881e01ac0348383127200e401d81f3200a08ce1b5895a83eb280c523873307121d4c3ce8069006e00d401d806b12ea08cc22c894f070207d429d8e3f1be2333428e85230cd914ee5018a47046611640fa806b00d20e044a780370076124c0888efc89830b6c87b82d486530dac184832888b30c4459a443780d2004421b9206887b41b4a7644158c72) (q (ReplayFast.packedGroup 6 0x1714030805f002e005435382291fae073c84d8175295213341198017002a05d41fa80e300fe096448d890f03ee243212cc047009207241ea407f8e2201fc48442338d4e143c0b485ef0036171c3b58b73066a517200cc5c50466006448e891b0b8e0134024850b0ed615243c882588033006428789cc803326644e685c5003225f412e893a80331a9c3a4805f002a006400d80650796426c97494a9083509761f2879f11fa41cc91c42338466245c4f7893f0a1e097429789ea84bb0ecc4b187350d4e1d4c93b836b06121dfc47f42338466242c39a922911fe22cc3a9825d0efa0dac486425d8a5e2462119c9af245223fc45988550ea61dd42e28061009a0124031823312a21cd42e3850b04ba15243b88977070228fc1f5836b15aa0c243be835f0c2a1734824425d8e6a152c3be836b12ed08ce4d785c5245223fc459875304b218bc86f82331285096628786a70e92006400d806300ca45b405c841b04120a64a544233a1be2b544b342298792143a10ec05f002a426a10dd47314fd07d60ac93f303ea1dac2b541f582b24bba0ecc4cf09921a320aec3d307ae0e74090c169069d045608a852f17f6153454b4115951a2a2c2a88a9081ef054409681330a8e4c82060c05719a612346e240bfa152133c2ae40b3897a031c061850109f6022c36686228127039490080c308e60b02036c02d019a1faa035c07300e2196a034c7850f1a0402029c15900a5019e34887570aa2498a01dca7314fa1ae4536846f09ae1a540358a830f3a446c8f78a7b1202221445e806d0ed200ec3698a4f00d241ec59b806714f101b653e8a6d0d2a135c35c8a8323de240445e888108de29fc3ef855714f21a9c3a484950a1e01b41e58099149501b6531947314ad01ae03587cf0b522a02035ca770b2e29c2034ca4f14c609843d08a7d14da1a5426b846f0d7212c454183f723de0f8c480866f1b86177427c40678d2a135c23787450d72019c541879d223647bc53d890111fa1da401d8881110a22f43f686710d02237c83d849505c20b8c337809514961bfc15383cb07663d1c54040678fa61f2c53b8a810b3229c201dc6b9117a221426b889480732a7c52d83df14c900de0419432806b09bc05f809280573f1c74484b31f89004e34f864d104d00461ac80f6801f003c0908011125a25ec01b8383007600ac008801300d6089c033803513a224b44ad830f07b600e41b28857136e1e4ca37403980ce00444968121006f256c20a803b006e00e41a483b314b22f8a033c00f12f500ee007803b024226340b481f5238e105201dc1210076019c6ca89b080cf048401c803b00ce4c3c4d84067923e030420a83bb03b210541dd81150022004c035822704362324033806907b62f8c87f88f70f5a1cbc0598a2a80d325ac34f896e80cf04840b4802b00d2019c035806d0db61aec17186e1071218bc5198a2b28de057210dc41520e61fb45f187ad0e5e25ca0ecc121001e05a401c803b1362183c34f864504ba26ea060c415024200e401d868f261e086a059c039007604840b4860f0c5e4c3c34f84150e021cbc57b8c1110ce191445b896f239628da007c02b13a2003c0908169006e00e4842801106222cd41e3892d123e0b8c01ac32b1375003e090801102d200dc01c9085078e53c40348067001e03040e681d90b6a24b4488899701663a1c01b80351bc6065472841d98242019c0348169006e00e484281cd00220f1ca78892d12b624444d583e703923edc1cc825882430484008801300d607641198229056218bc1578a4313ca08745178631058e28f2157c22913260abc48f8011125a24e4158862f043a0e1442089b0856307644dd8115045224e409086bb1392264c39d8693055e247c1e082e305e50abe008806700d60764181812106820bb2114c347132e04541c2841509ae1a54033806d03b20d1c24384fd127200dc01c803b0f361cec11487ad055e124c80883271e1d0abe01b8035007237ec1938e328453135c34a86c508de019c03681d9068e121c27e8233001e0044062801300d623d44768885117a1b8c36f862f056212dc67a842529c22c9c15782291d390ac626b86950022004c03582b1056a53841138d88868f00ac1a389d0876f3aa415a9018870b07644dd4347882a16d42dd89ab0b0e269a183c1b5037a3cc2176c3d128cd07660ec893884331a9486541d980562744035806906560e140088067002601b420a879b0e7624b44e183070c5e0bb44d881d9133a08a44db895b0eaa00dc01d830906d617b410c901b0a3a3bd2176c9c3060e18bc2fb83b712f61bd43768347123e54341764347806a00e48e14307886e26c422c8011002601ac1838347136d0c1e008892d002601ac3098229060d1166008892d002601ac3b68229136e0c1e4ad836b060d0ede34c8011125a0edc008892d07c2244221bc0390076156a20ac12113910d1e11391a0865700ac3e889d0860f08648d1412184660484034806700d601b43e5834713ea287a12ec011125a247c171825c858f089ca37425d802224b44db897b12b6098435f415d82ba105212cc037006a46d2006c00d208a0c9c7814233805627420aec63b0c6628da090c02b0f9e2742015c11504660454015830704b226ec008806700d60c0c36187b50f3a00d401c832b123e09741718121058e25ec4ad83f311b2) (ReplayFast.packedGroup 6 0x3d92103c5f50ce61c9c41981208263081c09847e983663952092c0ed0a0503e607c81248f5b0e2c57847ab8d46229a3cfc6ab0e8a420a33ec7a50cfa19d43d187e10fc61e4437d479b8f4a4aea3c7c6730d0612a219cc16906721caa3bfc77f0f1e090c11a901c8f1f1dfc809823920591dfe11b82450482405a25bc541096d0dbe0a98058802304e41ac801128ca0dba34ac75d0d291df61f689ca8ef70b140cd88d68edb3a2c7ba81b71e69063e0c5818f1bd90b168d882c48ecb3c8c7bb81b11cf91d5e1f38ade8eab1d540dd81af0372396a3aac3d5035a06ac7334005856a001225ac46d09690cce19990ba8e9f1554888474d82d2535239dc0fd252d1ce6127828d06091cde22b82450eee049a396c1450292052c77047238d0619ec268446988d24b82388c16924551c365ac836b18211c2e73b8f7103623c720caced51eee0654708470183ca08aa37fcfe3092638a237ece931f5e0ad47dd41898312060c772416782ca059c5cf466f83ce09d400e831a8cd718c461e4393a0ea1ef2126c04b049a01ea12fc25f07250e1e33c8671070d199e0198031005a38c2316c0ab097117ee15a91968b6301e403a856a89c317e4228864089b705a418883c909c10cb61da832c89130c4c10544718902199a1bdc06f06f510f6399924c84f71cc443a88b30bfa1dec0f58365069509e63168a3a83df101420f400184f6034411d82b705d200040f740ada82e02b2094c041025211248c140678c761a4439885eb125e24ac21e86b909122bc43ce875300ce2bac23894db12024ac464188b5117a19bc0a585fb0bfa2f040b6844f047609e426d91f280cf2b9c2448af100ce16ac37e44898f9e019a21ec06715ca10f42da8af0887b2b94033863b15ce12242d88ae880cf2bb437f8ae50cd6019c463843d15e11bfe57686ff0e022baa37fc5b70b762ba457885512561019e576806715d22b9c37f85b915d51c0657386ff8b062bb237ecae90a9e4ac21c5c71107162b5a31bcbb105c62b8a05ac5ef0e8a1caa057c6ab104d001e12180ae800b08d440a8805016a001400386368d8b0564a3446c384da0b62360c8d311f91afe3d186c70d421a3230ec61d21291af605380a9003a49fa35dc78300a51a7604181748d3709441bd46998d32169c4cd4699938e1f644e04695824644dc848468fa1d64dda336c7c1290d04960dc813d06b20494a3290c0801f003c9634667801e415a02cc00f00b119960078b228cbf003ca754647801e507a322c00f264d080600782008c87003c96e463d801e27f2311c00f25b113d600784f48c33003c3c7442b801e10aa30bc00f2709184e007934c8c0b003c9a34603801e495a286c00f0a1917fe00791228bdb003c8f445e9801e41aa2f2c00f2241177e00788ce8aeb003c8b541d3801e074a2aec00f213d156e00791288ab3003c89a4557801e44aa2aac00f224d152e00791188053003c014407b801e01ea29dc13f118114762d491d48a3716bc1fa45198fba0742284c6c9294913f63d294d689ab003c3918319062e099c59144b78e4a1c6c390871526cd049609e8124801708fc005449592f2015a248c31124cd12363e3857489131adc41b43898d960e2223fc72100a511be3d4922686571cc4195403588fe00d222cc169246d10de0b48602869705a41a5435182d20d421a6c169069910560b4874e87c705a484743db82d2480a1e0c16925990eee40090be871311cca5143858d4653921c1c16925bd0dfe9cf90c686bf1d04948434f8eba48321a3c73126590d063a6945c86571d4c95542f380664812176c04b24590b1e5a08056856305a499742af868a342a130c40528f50966147880e84670f141e18aae84471b2c27386a308ee1e9c2db94bf094a103402b931f282e1344853901517760284287421d8796143a0eac6ad219101fe00794c922ad00664d780190446013402385c308fa075400d80650b420874252807f0b36281203fc07f0e92107a10ec59f132901fe00c804d008e088c2e1847d03aa12ac4e989131036018402f8017002a21cc10e83cb039e05d41fb807f04b1088e4d78223003216dc119859f13b909763a187b2846716244d74223803216dc1118a110b1e27da111c0190b6e088c11985870b062812119c9f30b32284a111c01908e6011c02681d5095616dc4e9805f002a006c032920b0f660ecc84d83cb0b3627cc48c8665130d0756338867709a1006600c822303aa27a2111c2230032171423b84cd04660974524423380be005c00a87430d5a21cc11994a884bb168451142238032288c1118a490b322822111c7e50032171402f8017002a1a8411189e908ee0974a5484cd0466143a111c01903ab167c5114019935e075400c89150b2e24620eac1d5135e00642cd89d883b706d40de8f3c8033171423b801900be005400d8065083e0a220eac9af04c21b0400c879d009a012c00d804700ca121c26a846f083a07548f08ebb1d3a33d475c8883110a171c24883fd088a0dfc480852903b64964938915b085a20f411141d589aa121c02481d51ece124c9df8e0683ab1354243806100be06c49df82af092607547f142af80c2017c0ea8e2884c300644d785a113de09742cf89d484bb171400d806508ee1ab49544233a28e47b40ba911f213500664d785a1003101fe1f583e512ad006600c89cd135e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c25441078d621e94458872b073a10fa021c6db0b62422418083030f8a01443c587830f221e9414e879f01ae010c900810680871e9418080510d76422489f8042820f422436d85e30b620c043e287830f2216ec268845d224a49b4113810680874224180805123be1e5497a883f0f961e443d287c5053a1b6c2f185b106061f243c5878304ee0b1414d822d185e15f4395839d23b220ec021895707ba0f8456b4043a3b21dfc44b80d500850b16904893b164d035e080857f064e4cac06b40518f8a0c043d282c50f924224028828b0f4a0a7c34694170602477c3c88299052616c43e587830f2a15d43b282d700a61c0449f4765a8020f543b285bb08e616423b2c5c108ee028a162c153026101463e282c521121b6c02886b10ec91dee011932a8ecb23d42574287852a43e2141c8a1114e3fe411f902c80a30b143d283010f221e543c1878b0f961f2484486db050e16c4029893f0e52014414a828306061a342ba894328560b7a2bad2090ec901461938050850f0c043cf85b1050e035c2bd82ca81af1d3406b42c586021e443c587cb08c61e9414e856b00c20b1405c840521020152162c7a5050e100c20f925307a215d43e49280853b118ca58841b015e100c143400d86924e8c4ad829d00190686a2c86db026224720c7c77b058a063c0d08ecc92b7298c1de8a8092af298c0e48b8680f301e49834955a37a3314a8c8cbf0302330a4a8c19d030e383a4a7c1a31c5125369ff894b9ab6064c69b49498692294c48f890e8b2329b453a85911501212688987228087010c7f089190fee212417482b3056e3a124a3c19d1bf50f0e1da83c31721246648c8ede8513027404f8288923f247c497493f824224fa14ed3a323a6243c1e186dd053925160a390f0928709243804941822e24fe94083d0927b021c051493ba8de10e40138226920b0a1414b868c89af241462f890509ae30ea49cc939033a067c72349399c5a069c7ea49378512028a49acf0903023e42497c92f033e066478649339f6a1b747e8492f9faa0694776492d8cee4912495c67129bd24a64958929034a069c6f6492b833e06640ce8df2925338840d18ee28c7318ec31c8c4291032204493c199030e3b6a440c883031a3e0242cd209110120fe41f8858887f1e9408094e28537117421f4287850e0a6a440c7a528de2c9c4408620924b1ac42554923833206746fe408d811a0322490c6dd1c2d247e36e8ece923b0f5401d491b87aa20ea48cc1a31c39245e0d18e2c91db23b456348e18d221cc44708ab8922b0f948cd48ed956251cc55a41e583ca1caa1dbc3b720511d5e1ee875688231564268429d9ff6409c1928ef6816f0a7405b43278cee5232000c8831f7e3e944768fd51d2e0c9c000432188223b7477083211dc5243e48a890f1e120c94806487d90fa3ba248ac90f06460c84779400d801a403a488ccb5197232ca43ecfc7064a3e8226cc5f11a1213646bd8dbb1b5621f46ed490fa00e3bfc193904080870114021803f1d35225e0178033005a37da06bd36d03c2225a06ac0d501ad24360d981b11d65201e02288069217090411d8eee90b32164760813d1dc1242648481af03563d22484cf8b03663c7247cc04500823da226cc6db164a136447c48cf919e31346024231846208b43bf454b9212152a450c8a71141242609d81471e8a1b747aa49078db617c4329940681ab036c06a40d781aa037c06b8e2891ef293c1718a4a91eb119c19f48f3aa4e544c56148ed9fbe1b747ed44dd89b213745d248df9d2e237c7a048d791ae2a8c31c8aa091bf06f47ef43f19d823b940de8e4e86bb0d641ae8fa887ab0fc41ea48d78c762a9a469c67913cd152e09d81471ea10436086854a919f18ec59c48cd83723dd2437c04110dd232673f81b11e49076e73681db1ec121de020887690771b6c01d475581b620ea1eac3d50eaa39cc0de8f169107220c77448c186ae3cba45cc81f107520fe0a0883e916f0e5439548b5847609047cd481f81be207a453c2430476090444a90089143225444348978bea1caa44ac23126de1dfa443c23d048a4002441cedf0dba3bb2440c407087121f61908b170c622c622fcc0310bf211444ef4877808a010c7a1486f808600fc72f466b8cd630ea434c04b049201ea208c41106460c947ce48679d5206cc73148578cf209ac13188329053215c4144863847e08e47fa42818e5a0a02430cf2b03663e5a42cc143028204e4799485790ae06b40d58e4a90af3b040db8e4e8ecb434459343f18eaa1d940da81b31cb10b3e86182cf07e103761ad837081ab215c06a80dd1c75215e70e80d91f7520de41b8e87019a3872067c0cf10b2215a420c8411d25216606c80d31bc1215e71480cd1d25033e06a80dd019e37a2420c1db1fb520fe0a3813b1d8520f630a8af481c3011c070807a907740cc4688ea28fe3173c81e47e98fe21fa47254839849e0954090483781aa033c6f1403b807629ba19fc33f0a0518de31b8ab6906b3ba476481b11cad20be49882e3124120b67618ee10362394a401c141100520a67268ecd03623afa413c4d71779207e0688e929033111c832481783623ca240ac5d10b9e419a13ec27d1585201e01f8e6a900b034406b8de08a77010429d4803828a04e479f47fb8276052476547f1836206d476347ed836639c23f5c1b1036a) (ReplayFast.packedGroup 6 0x205c49f8e0903463b3249fc191031a37b249dc93b129e3ba2499c285122e1b74499893b8332251a499c285122e1b744a7888280b301642ba4205840a02ba491c6910d2e2b0a403c18d100d247e6258c46923b0f4c1e882990241245e49189171dd920de41b815f069920de1a691ff06a120164028836923716a42d38a8492333efc7a581b11d4923d6247848b1c4923261dc83bd159122e675781b11eb122c630c8350914f057c2b548a181060e740ba488182560402086c1a5090a06347ba409d813a043441d485988ee490241dc6b105161a3240dc4731035209ea0b909a829b0534a8845718ae2355a40bc199030e06746f5480581b62012403c1a3034a383a3aac75511710c9619280108bc7178c40381ad102d201e74181ab1cd91e7e4138baa8f1f3a5c7c081b71e811dee71481a71fa11d9608d80ff12811d2e26491648e1729c454086c58b1a29d2347c15928da108c90a8025016a0cdc08d459d9d1e23240d681ab1cd115d62ba859d1dd1192e149941a8c431c2c31081ad03563982310ce87036e3cc22f1cf3d1d2606dc7be45758332061c76c454b8c9601ea24bd49907a512260d981b51cc912160cc819f030e3b4a19ac335241d0e4621b868e86df0f5c1d7436d8b3229a210bcfdb1e7a06e47be4001800216d42dd821700a9089e113819f034e3872113cfb5033a38da10bc7cb0f9e0c02101cb09161e2c0c27f8b1c800b04f400241e59ef20682028c4af004211e424b400183ca50a410181e50bb20c043e5878b0f2a1f143e080010db6422499885b1082e12bc10b8f79116210dc21f83d30d52014210bc3d72112105c8ef892884070794a1485d906021f2c0f280010f2a1f0484482c50f4a477c20b892907a60f5c0ae8c2f0afa01fc3a641e58bb20c043c587910db6422499887c50f821f2400087a503ca080c0ac86c50d76046410b878e8407422436d85b1060a080c06380c30042007c137945f05ae2c9c1154203a112477c36d85b1060a1e942e0908122ae1444a23945f07aa2c9c8fa88f71d9d079600085d921121b6c2d8830506021f2c3c587950f220b143e287c90f4a02a40f2836d02b24a8435d8119062a1a14101822686db1b6c3d28c2f2856031c06185810c8a191c010826f0e520f4c359946d05ae0d3483c41e58bb2422418087cb23be1e2c3e087c90f4a0794a23891a8693067c4a843038326069c70442ef833e06747224285923206740cc8dee834319cc34184a480a301441a6405b92663f5202ccecf0dba2202028c4890691010e1cc83d280771a141c8400180020db2006ca5f17a90006028803b013e010c3d287750f221f4c3ca85b123be00040ac86c5093a4a849f4805b0d76016418e872700ae4f34177846100124f041a58033051e501c2a590f127ed00060068000821b1c9c392810c801b1f4c3e583028003010c3e486db00a200ec3ca87830f161f4c2d882c50f8a178c94f81a1013e4cc48ef87cb0f221e9426c8285164e51bc2ba836f090a4be405b940107aa00344ad89330001178e04f913f0bc61a14177922105be44022f1c6b10f4a10fc080935d0e9d0a1696b809f23be1b6c99882c50b6224bc142941489b34f2c9e942858db61e9426c828522020b7c1b4894304564be485b877b0e55136648f84d9110616760c68f7c89b302743d293cb0392252405b84d908ea15be30c834c89b308340f080b7004e008c3a5872a8343014401d878b0f221e943cf849b0f8a47e201dc36d0f9201443e990890342477c0ac849d0f9600ec2dd93630b2251641ea403b8fa642240d081590f9201448ef849d0db64d8c01d92d707a9121614282970c410c9e1938bab176a2e9a193c32717fa168c5e543278b2e16745ea42c580ca01842b541a18db61f4c84485e30b621e543c8805100861e948ef92f128b2028c04381a10be21b3c5939417016e0dbc14b89490f920f520d0c0510fa64224051802125fa021ca2c92f123be1b6c2f1879500861e943e487c509a20b140d0815312390b161a683490e4e02da0d0c0510fa64224051808728b21b6c2f1802125fa1f1426887c90f2251b43cf801f25e2477c2d8878b0f2a010c3d2936d09b20682002c35b0009014602185d906021e54028872720720d34113c1592112477c24e894c80a3176418087a50d76176484491df1252010e36d80430be201441138f790d0617643e4908906021e5419382c502b2046422ec01d126d0c9e2ec812b08ce4c04181c5bb00a90b1614c812b0d061c9c49f829d810624da028c79100a1089e0218f790d0619cc2ec822702b215ac23384a9285204ac14dd157185d089e02185d906021e548448f790d061c9c33986db23be12b42f18227051a048450a4227a722501a0f2d1570595010e2ec804282ff01044034107a4da05e41e3820c81af01140208f3a80a311ac32d80750add010e84483010f061e2c028804305160a7c97887a502021f1421f868d259e0e746d840438f4a0c04028878b0f0604043c890890db61f243e2804304c6041c89f80d724d60b7ca6392f905da155499581e4820f1e9408085bb252a49ac14a94ba81af1e9413190890b6244fc93582df052a200434688590afe1214013822a80871f14180878b0f061e9402881010b621e4484486db0606010c358880101ae16ec897817e81af1ac42d8830121121e9499881070f3e)) (q (ReplayFast.packedGroup 6 0x16dc19a8057067e0bb217ac057081a17bc2f885f308760bd426b9527030e4e4424e83fd833a330a17ac057081a4f340198ddb1b5633646b38dd3048a051c24982f507f9100e02b840d03410cfe2e8848b0cd50cd62f785f11282376a176cd6b19ba060c6a842e186b62d8a079c0250db6119c9bc85bd13021b6c012846726f2008407984d300ae103433d86830d0a17bc33985f105c202f435b874d025620cc17e892310d21b8c19f88c7228e4d7c818906d003a0b7c1ec910f2262462c3af814d14b9008601085bd0db61f9401085b7004a4d4c36b87a30ed61d0c02982ed0c9614cc36a881685db008436b87fb004a1b6c356945b0a6a0a4c818881b05f9008601085b90a6e1b5c3d180250db6014c9a982ed0c960cd441d83cb09310cd636b87cb00410bb636d80250dae00842dc87a30ff61ab428b8c9f262212ac25789610f961f24201883b05da4fb432390b0804314dc36b87a30ff6009436d805326a6008414a8293051a207c25584af12c21f943c8840308c602e2010c6d70f461fec01286db107615943a18fe90f621e4419a910b0042192c01287fb0dae1e8c29b80530db620ec2b287b10f221d0c7f48335221600849a9881e866b093c19a481f89ba24ea010c81f26be327c01093ed27d522868f382c0913335c45ff481f903e12aa44ac04f116e0f4236bc6db0941145e36b851725f520ee32a944922be15ca40fc47528ed1fee4c086db004a119c9bc930508e6207c35688330ff61e8c07985330a6e130c2db86d500a60e4c40b42bf857e0b2434648338caa2244945481f8db60094233896526f11fee3a185728fdb2fec3e38c268f5b0e2ca8e87ac8d9f1afc7488f3b036e3dea35fc6bf1d0206c479346bf835a06ac73546bb88e6479a216c39707e90ff602287f300ba21c443f83fd25ee10b2343c057081a4c042ed84f88ceb040c94b41e597f61f1c5e540598a164202012c059004a1b6c3f3812b0fca07442f885ef0ca651242de940d03ca241c054865b919e1a1a02cc059004a1b6c2dc87e488d706643f440598cea016423580250db62264a3a807500c2191c32d468f97f61f1c54646478d9e1e943b780532892074436d89610fce1ec4347881724da2004323468fa82e50d41c990a30936184233ac025112901660128675112a1e943b780532892074436d89610fce24cc4a880588cfb36b41ea4675804a1b6ca0680250db62caa327c6dd1599191e28686d489ab1c9c26a424984924472140c1410501188e1ee933a838302240e0406d807e01b2166c08b059917fe08488a0807719ec01d40db81b6207a2f4c1410ff512162f886be88ff1c6c23f42058c9e0812215c3a30bfd0f963a48c06800f037c003438d8f4e191a183c1690c4504963d4842a81f73a841838e6103663a1a04ec3e5071900963ca81d10db600943f185b903a20154012c09d004a19f43b580530db61f2c33a856712c650a424240258db6009427c85b70aca1dac04e856712c62604092850300e2017c0738c2f28521e8c02987b10d1e17d42f785e9025620cc07d88f3029a292c0c38d3a804b027436d8565004a03b498086bb12c9009604e856712c61594012409d8db60274250c7e3054316e402a409d813a19f436d89610ace258c29984a105421dac02c87ed03ca04ac97347ed8e560404450474d8db61f8a36ac95f02f112862b38963013a0744499449982f2205a083c8df0fd61fb204ec6db12c21dac2b2810701da4c042db809d12ae259204ec6db0aca041c98085b700aa12842b386db0aca041c092849901da0744095944d00c619ec38f85650db614e404e44a18db61594083812509424c0424c80ed0e9a1f8c3d286d507251d3636d8565020e4c0409284a1093203b43d184c30727505c41d41078ace258c2b286db0726259c3a686730bde1c9c7bc85db02420cfc27c80710b6e041c103474d92ce0e4c36d89610ace258c3b5856512d20f243a681790b6e13e24b4c9670db60e4c3f185b922ea05e23a6c17b0f620f24a3081790a1611dc3a680b9095925962de87e28727074436d804f12ce0e4c27c8a150b6e05e436d839d12c23fa21c9c9670db62584027876b12ca04042998fe912be478a1c6c3930719259e0e8881692430f3481846758cea24840f286bc8d77056495083cd0cad1a1e0ce8cdc890b1214a0346758f46014a012c78b02b24a8408c8345004a02e42ed86bb0cea1a1c25649659ef2176a4b1c791113112365fd848d25a5225636d87e482fb1e8c1e5817c910316242cf859b184905f6440817c8507225414149618f5e1e2c3f3495f8f5249924aecdff03463b02443cde10346393a123c77f048e221a4abd369025625463d181010106105c1e5817c813b205c04e921924ba27b49dc483b9076426a48dc91b15121694549487b90f617f245ac8b51f3208f47d942cd859a433a49fc199127d244648885a90c71247e14c90a300e2082a31cc639123d23d696b940128b240c423988908dff23d437f4485830e06742428e12929f3dc47c086dd1ef924863d1812b0d761f92242c9211c1504364a7810d090a064c766494f821a1214771494985de089c36e89388ef7067c0c38d4485df0bbc3bd479f87460fd226ec4dd0f3d251e34e89289287203c4944941928250542c28be90c622faa4a0cbad0c622eba30bc6171ad524fe0ce8df8902f) (ReplayFast.packedGroup 6 0x27640ce81871c1527667b881911c39275e4e489d593aa426c037811e93ab007408e49c9939206740c38e0c939327247b949d393a606640c38ed093a73dcc0c68ee093a33bec0cc8fc293972edc0cc819d1be127260c88e1e938f2cec49449c3902e0e648ec49bb96262d4c1b58bee895713cc35184aa936f1b4ca4a44ff96a613fc5e449b3a8e62d3a196cae7065a2c3a1dcc3b911b113fe27f8bee91c318ec47047098e122b9a4d8c5a70b522e9a4d5c5a7179100360068c168da31b44a0741ff83fe182420c8028934f120c24080e30051268e3b48745266d2676054909b12d2128c35180870949189e13686268723056464243138f520e420cac3cb21dd06260ca81891c4606046fa41fd87a20f4c18981fd024105f6041817d082d03469df8470800b0344002499784fa40ba26ec4dd17f126562c086778f4e19dc33f84772869165e2f488031dd516162cb85851791264e26e92a6849b117ca17824c921f184c2c048cf919e300c5558c108aa7094410443218642174c487454d8a9a154a4c8c07700de14024bfc2570f31085e4bf82168aa7308c2a98c32931f50dc852486190c23dfc7ee81b91e7d263638987190f3109f68d9900b04fa39020ddc1bb1d11262e33b867f0df5262616a937100960e324c3c13f028a3b1a4c2c4cf0ac5237e46f8ab293070afc1fb496f889225ba2a8c6790d021bea2a6c5510a9a30b20ddcf7303763f0a4c0c151264525fe4bf81af03563d824bfcf9503663ca24bec1ad03563992430d24b10c125ee54e8595153125e620b892887b718ec1ed49779c4206447ba47a18f4237fa4bacb95188207dc5b04331866230fc2d28c7492e72b6428f85211e0d25b609f896c92df115c7f5496981da25a443c496d82963cca4b5c14702763d4a4b4d21911c51bf63f886fd0ba2173474a82b51f612596798852d1f71258e36c82da894f129c84d495180de50d23f8c7f112a23eea4b0c47708fa13e2130c26126491bf637e87f10b9e409415a8ebc92af06940cf888292a317347de49418f121e04395493181da4bc232ec0730cb9225644a85cd0b9e3f6a483ce490ba238aa40ac8151fde17347f848df836606d473748d5827a3cfa20ac41502012326366838c912b416c2e88fdc903719e416c473da296020c81c458b9036225439e8be717964a7412e86ad0b151cf644a881b0e7a156c46a816317964a7412e86ad25ce24a49f488c891ab43bc3a181e491932f645ff8bab158229dc5aa80998132048c0df87a1833e380a39ec8951036143c0f287d717b22e1c5ff8bf917ea2f2c283875d0e7a2264887473d8e7a17ac3d088ff11aa0c3c5aa489b833a3f3244ac5c31036226c41d8894906720cc5e3855317c1231695683b9155d22de12e87e491371f9412e86ad112b166c2cf8ba690d30694775483b8446171a419c5510a9a2f4a40fc1b11d7907fe0ff801290371b5c5fe85a7179508ce1198ac9077e2c7a1e2c8c9156a0f145c847fb80ee49ba32dc65b0b9e174482c474d9eb606c475844e1847e1382375c26500511b8e07e94e28daf16842cd8bd48cd71e9c8a44669a51647da036c89b00d9196e7e985cd1fa1191e0738ba889331b9c24c45f9955a29ac53084ff152916f635291388b33015c2fc82f31af1161e34286730be217d4117909528aa00ea26bc4d7182110c621885868437295c10d8a628b0f0d4ca4790948b0721345c28b5303ee2fba29bc243047608d47fb453589561b9c346451780ae124c2458cd889af2aa45e840b381ce02ca250d43109331bbc34644639e3e39e40d88f72871f0564a66436d80ae11442228dd686bf2e34a398b58866b2d341b58b0c851b0a3401087d706690be65e88c03081e2ec2146c28d05f228842d389f6851b159414685f10be601540e885b708760be43c8804b0be2244c4dc81c9195d0be6146805522ae50a42b2939f0e4e01fc3ca891d0bb60c9a146c2f90fae0be4146836d0ace1dac2b2835f0a1610dc1c7805f0b7216dc00c84fb0dd642041cf9098871f0bdc1eb435f85f21f4414682f906da159c2b285c50d9645d41eb829505ee432c25d8018867f0c641cd866485f30a341b6876b09421d0c1e582fd067e142c5b9895f072a16dc322428d851a1f2c14687a506da1dac029935307a60a4c2dc8498851b0d7c3eb835f06da159c2b283b308c60f4c178828d05ee004c4e6897d126247344d942f785ee0be403d436d871e1f441b6802117f10db61c787cb071e008426b836d0fa22f4226bc5b9071f0d7c3eb838f17960e3c2d08bd4871f0d7c3eb8dc7064e14d41af85170a6e135c1c785990a2e1dac28584370f4e014c0e8847706be4b2c58f91d315de04441f68ee50f1622521c7c59907662e445e291d307a60e3c99f8aee8a6f166454045358b32306a28bc35f0a6a1f5c28b453586be1f5c29a8be70b322fc229ac5832a05145e5e48bd50b0e2f2a26bc7910d46533a231cbff0807166c5eb435f80420cd219fc02105e90cd65e8859b17f10bd63348bd081e7007c462402586120d7a010c6db004a0084079927b025620ea176c5ef0be2196a079c025004203cc2b285670806192c36d85ef0be243ec9a994810a521e5417a85b705da25046b542ed804203cc01284030c960bb4a14939085db008407980250aca159c20186db0bde17c487d94810f2a14a49a9864b05ea))) (q (q (ReplayFast.packedGroup 6 0x5040e883b70cee028c98f907f077a1f9ca7d87e10d920f542dc8905022a025c50443b780420dfe0a081d106050c961ea8114830300840a081d10219027e26e844c804305040e8804f07a204ac3d7809f0c4a00848459487023e047495087c10ee201d401184390fca17141fa8415045645cc37c84e70f5a0eda010c625013e0f443d786af0256013c0a081d1102e0a4c14c828b11ea0dfc3e487c50f9a02b4010818101ee14ca0c0c1d107aa0df47678181064900860e88141102e0f4447a8c29191200844e983d50e190dfe47a86af025607443f285c514de288431585bd102250d423d807300e201bca24837f0c2219643b88dad0829189604f83d10f5e04ac02785c30cda0f4409587c503a2050440b809f14ba30ac299ca2513a510e604f83d10256013c0a081d1263e0df4524409f87a21ebc095804f0282074421c87e50b721f043e285bb290e205c45a8a5d0aea027c26e443987a210e43d7812b009e05040e887cd0a66422c4f49487023e1c6c037858108fa50ac3fd84148a670f443e68439025605040e8881705260a2c47a8a2107ea1234278d171145d10e60a081d125420c04a248533102e016449e8580882b0fd48b983d50f5a22545fd8a6528e6296a1a4c59d0916178a0a0c179028210543f2414182820f3c0bc857f28c2074421c86a10f660d24973841726d201cc905443982f21f8420ac5b9167605041e788c503a224a420b936918560b7432d832d942627f20a0cb3b02f215fc0e88a55125205043f287e70b7216ec3e487c5060249a419687c710d220cc0a2432d8fce143c3f287c50f82074407684690c4a27d20a0c1790afe05ec0a0812b0e0a1f3419641418d4a05e40e88a5512521a7408180830afe51840bd83bd29f61f842dc85bb0f821f1496b9173060205043e382ab0d6a24c437984f112e6000c243892f0872090c20a805700120bcc6dc4415816e105252ac3d102561abc52a87af0fca2a2e3e087c5087d29561e8812b02f215fc0bd81d10e0a1f343d783f714aa17fc1458a210b7a171c7f48a2f091929560bd81790afe0f4409587050f9a0fdc0e887ad23b10a1e3748286865b12344268a590b360cb24fcc6e90de2538a4cacc0b1f811fae75b87eb1fbd25ae79081b11cf51f1e4b5865b0f8e1a3a312c0ed216611a4312496b9e0a06647e64869833e21a24b0c1b3035e3c8249fcfcd1eae06ac7c747c797f61f1c4fc83e11731242e06494b3018d1c363868a54916b1e9c4b0880312d1201e7568f57036e3e3a306c8071be6064476941a3927e3b9c0d18e26882b183420a423b81da455c4ca4181916a0904485823b03023e0a40cc45508a6206246ac14912d623547e44a8580de4642094c9090251186e2a8861b192129ee07e869c94df1b2436585c494d729ac70a819d1efd29ae0c381911c5529a6866843a94c30a5c075879b286a21644824a5f9a0a355c0c08d3e94bb0a7c3cd880310b250d23bbc777250525ee03a8b28864b1a3c2ba89d30ba20c922c4c97b0b12168454d42b985660ae252cc97f1099292651289c887d30fa45734a479e0a06347c74a4384ce486251ecc17163e0dac5ae4a3b831a39ca51bc18d1ef5101e14f94171006101c0144a338e2a1c8438d8725290d00167b18eb5208e408c002903a847f091411f9002945f1eb444a4a2b80c21432510c6a10f462882512c9bb0b12284a511c19d0332377a510c6e7015b03b40564a1f8dce25a2509cbfb27622c52503c5d31f990ace1598a06856b407c81782b51d59283e16a8703206108d611d8241046a3fca094cfb91c3a3edc7d98fbd1e623dc47d3802d06ae08dc0a481288bd31ea4a6144e38bd2138a4ffc6830ced200e145829f0d191c263848191031a37c2384ce0d03463b421dbc37d0e12200c1db497f8ea653e24bbc97716ce16545b749778b4e163c5ba4845852621144bf8d06869324a459d830386920c0c4bb49ef8ba2173471581911efd24d67bb818d1dc921f635786ad25cd0c9644a832513de173443e48039376163c4f2472d8332061c76b461f833e066476245978106512484d44e39006165c09f8ec088a31ddca4f42818502284c833845120b9093636e84e280d7093430f806a889b27fc49a428188a611320a1c2810e5a050a192ceeb1f460c9479f496d941e3f4a0a4c14912d928462298a10943b03ac16494348f0f114c8bd41439f92050c0a38eea889b113422a906083bb1e1c0ee91089427113c22b905e9413282481b4a11889e4152324c041007e39922a5cfcd1f1e060478243b58c92152a0a2cb15076a2e1a0a0c1411dc605147e94141829205047854935926a3f42507d4d31f2523064608f328703018c03083809413410c7ad8eb1000a4082503c2b71d31281650c811f25424e34a434a03849643da4ffc9ff030a065c76c49ff9efa062c77449fd9f82066477c49f997f61f1c57c4993971e0dac5a344dd932613724fac8cf125d0cd619a8bc285730ae474f437b80e20dea4f9c3d107ae4a04650872706321d3a4f7c5890b362cb24f6cf1303323fb24f5ce2b03463baa4d9cbd313662e024f4cb3b023a144c84048c5a55a231458449e78b4216245f843c387d22d4a1dec3c316120ef458f432d865a2e0243dc69110f527965878bd306d62d3a4efc2e315cd277605394b3015111e66b784a508f2435c039909a93b3) (ReplayFast.packedGroup 6 0xac3428727004200f41d4812b29f500f601586850e4e024c010803d02560b741d887c9007a00ac049812b05ba455c02b840d0cf61f942e287ab0c9602a443c8d7505790b7602b840d25ce4da40d0403d87ae024c14c87e10f9200ac04980210e4e4a044d6800926fa07442f7837d107e015403f85b900ca018c01e804b009a4efc18087b9090e1d6c2308599092a166c50b410fa2ae0152015c0930042043c190802b03a20b741bf402b8642043c04983b70042043c19093170056024c3d4929f04ce1abc98f87e507f214240dc8a2124d20bc456882bd08624352190c02b012600841e589d5064200ac01081d10796043c04987a9263e1ebc3d887c50f821f24a0b909b00de30ac4e9867d09710c86010802b021e024c1e587a90f5e1ec43f28a1f00320c8415483890c560e6c0e9853f0b850c863d480a729420c841398a6f0a1606e2190d4a129b229ba015c10f012600843d4802b03a204343f083210fce53ec3e287c10d464a0494f94170e2e2a1484d43218042024c087802b0fc2074408689dd05bb1f2494f402b821e024c01087a9263e0f5c13382dd0fce53ec3f087c50c5642644f988e30092013403083810eca00aa16ec09307ae0a7c0108267021e1ea498f93bf0fce53ec3f087c519424a0486580ad282e50d418c84d500de30ac20380290eca04b4240802a8553171402c85c6845b1f04080410f81260b7443e81d10042043c116850f0fca1ecc38b8b3b27561f14a5a83a906b64b9c20b88d30cba40544978b27119d08b63d483cb25ce1ab43f287af0f8a1f0427e410f85ba08b43508b3b0f661c5c28781d10126008408794b526ba105c9b48597041e0794615865b10d20c8458e852f161d043e08782dd0f9a1a8404980210f520e9451083570a12128a087c2dd045a1a843d987170e1e024c01087a925ce24c49789223055203ac284810e845b0b743e6809300420b741e5841700e21ea41cf92e726d2451c98f839922e21a840e883572892126c242822d03ca1bf4196c59b15cd0b763f3835903a2024c01094fb0fc21b241ad8397082e08cc03782dd1856196c08b832c85bb07449ab837d05ba27f42dc8a24872f1a948659223021203221adc7a926d224c413388e286b31f9c010835907ae1f8436492cf00a900ae4f381d1142629dc41681990056273a1acc7e701260f5c14f80210fc21b242f4857f185d0d5e8a984a50afe1712087c6a510220eec01183e30201024e049810f03a20d5c1be84b91ab235040c18cce86af024c08781d112aa422c39380210d0a0ec438c8725029a1f248ab8a150b8a170c2658548821f024c08781d106fa086219fc8f714f906a60d4835906ae380478d81831e5d06a62c8835b1c6a3eb40c18f86821f024c01087a90352422c0e8833f07aa043c1d5898f0e2e1c74542410f8352008408787a90fce1f943e087af290d0cfe08793aa866b24ac0f8892d220e0832046c68d03b20232087c09303a20df4087821989722722087c0930042043c3e487cd25021c5c3e081d10d921ea40d4908b23220f54037898f285608641eb41a98126259a087c09300421ea408781d1031e4a8c38b871d290d043e04980210f5207443f086a1102e043c65081a904da45141d880e306320cfc4d385c48353024c1be89c909720df4845809300421ea41ea8047121629240e981d8821f074404987e1102e422c08787af0d4200841d987a9072a0e5c0dc852914664a8429f872b06fa14241fc875113921a344268a130b520cd40d484b994a629fc1b58a5683530f643dd88fd103a11b40e486250baa00b46ff81a913de06dc25c45d593b209040e4861107b21eec48187ef08da17544f7862d0bc517560e480d709a612f437985d5100a1e3c4b7859b0eed189637c919f13de178a308c13d02963cfa2d4c09306fa470452441b98b8623bc2e341b38b5206e40d98f728b533ccc0d78f1e8b233cdc70281831e45156664d8f8c8a6748741ea446388c614cc74481b71e6514ce0d681ab1cc5024e0e8847b03a2024c4e3421f8f52189c378868c812700843d48093043e1f943e087b10f5e1f1427ec101019217a210fc0930fcd0326048821e8127024c3e680930d4200841cc839f03a21ea406491d724da29bc2e285e9297e07642ac810301fa10e4440868e8193008404986a10afe17a436585c7228a05cc064839f073a07443d484990f5e14fc59d837d047e24ec0d189cb09660cd2049c02107320e741cf81d10f520f5c35287e10d9217a4400857f23ae49b40bb85e5020603f44e185330b821efc27e8591012610e42c44591a4da1a940e88285054a0f8c4088821047e10e48b982b7149d14ce1eb86a500421ea43f086c9100217a42bf817701fa040c1cc839f03a252fc0ec84390b2111ee59d8451a7222142226c44d0b3e1684544444d950e16a454e4439847e47640da81bd12b9105657985a915f508fe51188868043008411f83cf02820ede0e8837f93aa043211fc021079e0dfa11dc93f12c2233479a402180424a1a0c0cfc306b63eb208fc01f002a00741348664812f0f542c44021804205040e881812116047c08e92a1143201dc03a81370046144c04b85ef00ae04ac81c800918ee1ee41068033077a08ec9e08db91b7e349c6de8da327b214b411f8450812f060408e801d0046047c037807514324a8484587a70042)) (q (ReplayFast.packedGroup 6 0x1a0c254808d089a025e3398057081a1a0c25481c90a2e2eaa007c039004200143e694fb00ae103433d86830d0a1c9c2f786730bea025c37d800f078e0ec471e8121196e12a405d807f185d02ee03280630f71003e1e98057081a1a0c3938673094a003c9df9459123a211c8ab80ba812f00e401080050f9a53ec02b840d0d061a143938673012e0f1c1d882dd095a114461785bb0ff6127204bc72707a6003c48e8a7b22ae025c3819401017705342c440978be217d42c3822f098a1c1a007c6850ce60a941a28450800b00e402b840d0d0619cc0108005001e0cf437c84a50c961142007c039000a520402b840d0d0619cc01083690fc21be437a83c9094a192c007808c8127514424e408b830e0ff2007c3f50116003a046c6730d06015c20684a50bde356468e95270dfe0b846aa408b87ea46740e480c114d9003e5fd8899018225d2002c03900ae103433d86830bde19cc2f880210fc204ac002833d08a2003c15e84a5288201b603980a8801f0b748ab87190d061c9433985f10be621e407684e714d2426c2df80150a9249240af800e800b008401c87e1079219ec00282bd017a19ec34283f5091a0d9c16b838b1abe17446e24005804200e43f083c902564eec05e86db0cf61a142f785f10bea0fd4246806d0b26171c1c284c505b60e2c1178d5f03920012036c00900ae00cc33d86850be217d488993c106da01b416d8231071608bc6d28d971abe33bc6c281470bf501b602b840d0d0619cc81884c5095a191a035cb590be217d4117812d1a5100e60e88038800b01b40024039812e00e43d18a348073022c111808b012e01ac818803900421f841e487b1102e0cf419b834500421f94818881707ea05a429f8fe9063a4fa404985c5099a0aa42148b7306421a2c33f848323ce0d040469159263201cc41186fa812740c44e484c5099207644c282cd01aa06a452b89590251022e010816901161f0401c809700d640c440b83370e561f243e2804701261ec4a25928700de15ec1c688fa8127011c1e981e3092d022e04b806b206200e401081690fc21f943d88817008e170c2e381b908fa022c04988c9256d01ae01c8097004205a403580bb06220f2415b8fe90a7e53ec3f08ca129321f0413985ed06ae0194031805f00c2513440b40bb817601ac111c5b9250d02ee04b83d30f6201ac01c80210fca02ec50f823f02d200642e28a6f0446505c29f84330c3108fe2858114844717145378389294102ee01c881727d20fd41ea821a80d700e404b802100d60f24a7d83c9293202ec521805f03c7074c02a40bb8602205c9f480ba822b4204a6c406d8b3e1532035c09707a61ec401c802102d20c0408a87c50f821f2403593e928960f54037882700d901ae04b83d3022a1f343e487c10f8a0c043d88039004205a440b89692942505c64f909b0aea2164767805f00de1294346932307aa1a3c44a81e30b82100426886190e561454011827505aa01ac40a86dd14f9078e4c480be822b0c0404b83d30f6200e43f285c30b8e11f436582230b025284289881727d2046403088c907ee02ee1ea806d822a29aa01cc021007201b4023808903c60f243f080bb0b7249b428641e3807201b498f809707a607040bc87b10afe16e416781a3a33a4762036c02102d201b41e487b115161f9401c809702f215fc24683f503c6068c07e9429029227e424c84f083c70fd424680f302f2451c20b93690bfe01c4a24889526f608ac50787ac83470fd48ec87ad0d9a538c08184390bf24664531406d80720a843f04039804200e4410931f06020d6405d83c9038201b40f240bb812e00840b483d30fc21f044af4039804205a41ad83c90f622a2c3f2837f00420d6c1e487b102d22a2c3f2809700724b9c41d8178807300841ad83c90f62025c01c406d9066241c0ce89ea807308fc180802102d22a2c3f2817901e651842e381b90afe088c25886cb011e538c13a83150206040415684e30346033c648946b050a1bd44c1883903c6245c140843923b2215c01c81150176241c431806c850b324430d94790aa1068e11f803f0db61be437984bf09d6201414289170346106c121844b112e465a1bfc149037109ae13582fa86b7025c1e980210fc21f0421b83598afa4a121abc5491456512a15bc5470a8210da06bc2b711290116022804111f2035c2e98f6a864312f426284cc83fb0f9c1f08b4883731e6c0dc412d825a2b845ac40938d161a24049858082931a0434486790dc504b65ac8a5114cd04a643b8129042e21842298149025a06cc2ac412d83524c2a068c1470c21025e0e88096817f295c3118a62812f00841e687e10fce1b243528169078e1f0421f87a529f602fc145880301a2025c9f4931f07aa1c2a04bc021079a1f843f386c90d4a05a41e387c1087e02fc3d2828b10060344a7d931f025a03dc04b412da63e24740fe83150b120f54024812d0aaa2542068d0990af6034205fc021079a1f843f386c90d4a05a41e387c1087e1e94a7d8817066e0d143958321054a1a34178857b102e4fa405f8096864300841e687e10f4a05a43e087e70d921a941e3843f102e1a2c02a855d00c2512a049c71b289500f607e87a50d921a94a71402b8f4e42f2010c021012600ac2f886730bde1c9c342867b007a0ebc1d48321101e105c9b4807300e2196437d93aa8643) (q (ReplayFast.packedGroup 6 0x4f0401d9221026e111429e873f21a6185c23086f90fe60174980800b10fe12c404d8d6c80d7024c0d48001051a1144392806b02561f2c9b4811480d706a402a809303520004233828d114e1c9c22882c500fe247201dcd650332344a000c0930352015c206867301ea000414694290342097414d400181261e5407a81a90d0a4d8c11892a10116253447888490b8e00043e487d121d200ec035408b812603d411892a100ae1034341867309524d8c3ca81e3035217c42fa8345011623c442485c70f921f2c01d844d045e025c0464231812603d40ac8057081a06a43418119211211720fec4dd05dd03d604981a900ae1034393879508a203d414684d9069a068439e82dc81eb024c0d48057081a1a0c07a808303f903d60d4872501ea04ac3e58115822a170a07ac4d901261e540f181a90462171c4249401206203d43f141fda11224da0f1c7910127044c04981e303fa08fc4c6827501fa1c9c2f785f508f6043c08c834b00ee01d471e83ff244109d611f898d012615140f181fd01fa06a434286730bea17cc0878119005201dc9bf83ff0fae0a941e9817300a908fe04993c903c507f6087884683c7022c0f1898d012606a48ab805502561f5ca4e937f0cad078e04981a90ce6455ca94825d00a9024e04981138352074207ac67b0ce6421a049c1a908a2024c16e812b00aa1c64389823f0f3217c40fe8451012626b42c9886d05ba04ac2718083045a06a42f982750fa216ec34380650f2e01fc07a8113228e096445883bd1ab60664686411380ca185c9e0800900ae113c3ba803304fe48f48a6831d101a078c08985cf1a01044e291811283c7015c01993c1089e00248a6889d232a078ca4f4275935a164c49882dd0256015c0d4840d0fc61eac2e3423f88a2024c0fe80ed05ba04ac0d486f308d201542dd87e283fb114404982dd0256020c4d680570352103438c86830e4a24dc03981fd0a9231dc02a41fd88a2024c16e8057081a020c341893705124efc075857100e64364a2c8277135a138c004822d089e1dd401987190e4e1c7c2f885f50e26102439193c1047e1e6430b827f03fa0174175888f11760ab431f936b195e340c9d3848b049908fe0758071025606a43938793293a48843e8891d02e216fa049c1a9012508c634287270f920ec448e400b905621c4005422da76e35a20f1c52318f906a60f185e10fb21f742ec85dd045a11440d4808a845b015c20681a1277e01fc1654223825602a20f1c1e322ae015c20687d90bba068416541e383c6178402b840d0d0617bc0418a7b0d3a005c3ee85dd034224dc075949d0ae2185c17c81fd8c9e501a0f1c5e103c6022e0458a4083c7178422887dd0bb206a624e93c926fe26320a6c06500be140a0a3c87d0f6503e601e8005004205a407c87a927d203dc22c40f9800a00f407c812927d20432094c1030d3903e69f48928807b0014010803d017e04a407c83110f920eaa07cc03d017e04a401080050d921e9407c80eb221a0434351941726be0a3c4828a6108ea1dbc0878619159d03e605f87a5007a4c7c0948021000a1f3418e87c10f920f544ad80f90b72162207cc301064a414481b8f931eb625b407c8343208504a60108005028e1e940b487c10f92040421b857d0251051e04187a502d208b40ba412d9b222fea087c01700c20462060c77b1a72064c6ae40bf800a00840b480c0807b001401e830280f31f241fa403d807a00840b48005018224a407e810f025215f43d287c1086e27e201ec005044e00840b480c10f9a1b243d2892901fa043c064803d025215f42dc85bb025a051c3e084370672052407994e322e2126434f86ed078a196c1c8838f00f22c9c13e822b056602fc3ab8ad6828f0084002810f125203f40b480c1025216ec096857d0f9a1b243e08437029242648b8841514ee07f4007412da35e02249718174825305e497690e8807b1b241cb803c821f001401081690f9203068a787e0807300b470c400f957a226c720400583a200e4002800f135a024e8ab9286801f00e400293e908a1001601c80050fce04ac00791630042003c19e8039000a1f9c095867b0d0a11449d5892105ba0b6c0a6915714be23dc17a400f8072003c2f8872706d20084a408121000a1f9c09582fd0bde194c02b840d0cf61a0c342867327560b7c4788921095a022c8b0808c801f008401c80050fce0f2409585ef0be2194c3f28057081a19ec34186850ce64eac00784a50126248416e93bf05b6053430b88d700d5024e01c8057081a008400285ef0be2194c3f393ab079204ac33d868508a20d14479808b03820b6c2f785f10ca60bb4035400f879204ac33d8685001e248416e80ed21360b6c0a6801500d623dc2b8400f80ae103434185ef0ce61144256834509f223cc2dd81790115001600287cd0042003c19e8039012611448a3810e8127003c01c867b0bde19cc2f8809325661bea049c039001e53ec010833d0d0a1c9c04983c707624da422840938072003ca7d8021067a0cec00283d30d0a19cc152827727761b6c34185f10be6043c410893122e6139c534886b06da4f04041800900ae00cc0bc81750b72005c180857109c642e2007c00500721a1439380210f9a53ec0079481024203041e383b111e200ec04940c18072003ca4080050f9a0da437a86b507a60a4c3398057081a) (ReplayFast.packedGroup 6 0x81e352820687830fac53843bb87d22d3a1dbc7590f850dce3b5850d0519093e038824f2a1100ae120885b06e50006000802a856f000415b411f8002047a056c001015906e600081b8829300040a4403d800200f2143c001050d087e000821e81f3000407c4397800217a21c9c00110050e460008980871f00048c8431380020c4a1c5c00113390e2600094f6870b00044a04383800224121c0c00112d10dfe000849886eb0004335436d800216f21b4c00126a90afe00082be86cf00042504365800214d21adc00107250d5e00086d4868700044af4341800250d219cc0010e950cc600094a0816f000405b432580021d3a098c001026103de00080f680d3000403443218002128a0ecc00103b10be6000846e85eb000496540b3800202ca179c00108fd07d600081f480a7000402942ed80024432175c0010ac50b860008b7285bf000456742dd8002199216dc001290d0b5600088e885a300048a242cf80022002166c00129950b1e000931c858b00048e042c18002426215ec0010e090ace000913c85430004967429b800218aa146c001086d0a260009174850b0004a0b428380020b02080c001020109fe000944a829f00040a7427d800248c213cc001288909d60009320849b000498f42478002238a11fc001085508c600088fa845b0004875422380024442107c0010a7d082e0008fe8840f000486541e380020eea0e1c0010d1906a6000872a8343099c5ce417d87ce2d7a0afc4ff1709050618892a3255e0f02046d459011904ee29983b082731b342bc413787862baa09ac02f05d504b60da8f4e82571a7c37d409b813629c208acd4903563582046c08d07a9044e00087a9086e464207ad0a90002039445040ed95ce0f9c5a740dd97a6044458e403b8076402a05dc001017502f64ef8aba8177506c14b8a1c813729fc2a78a72812f117c8b7409387d62b5a046c133165e04d203fc3f507a9017622a824c80af04141c14033848200ca004c13d0011015635284d4807700c4270403386ca091a005c9430219002611b80dc800343740008057081a17bc2f885f500160024031804b009a02ec0198caf1ad6286c51393ad041604ac2d08a3e80670024087800900c2019400580010ae6017411685cf13ed002602b840d011a06840198467001600049f9805700aa01fc6b58033081a02340d08467090e002c00086830ce617c42f98d010ae6149409b815f02a6024c6ac80090f5609141798a69007501fe02b840d011a06842af803280ab023402b840d0002002c02a803306ea068202ac057081a02340d0803308ce002c00087270ce61c4c2b9815f012e1ecc1a6805522ae01fc0a040978066015c206808d0342002c2ed80ed0e321c4c04b805502fa026a04bc0010602015c20681a10bb603b433d84a70b7204ac3f0408d80160234019800b0002015c20685ef0bea0c04a249249012e35ac05e8ddb08ce2ea42b985b702b2057c617812b040e083c9cb8caa817b000402b848b0ba21fb204bc00129f900ce02b840d012e176c00580010be217bc019812d166202f4095936922ae002c94340bd801600042f885ef00661b5c096409b800200143b14097801600cc046c0010be217bc096859f0b360452019c6170002015c206803327760682019c0012776002c0008b310fda145c19880970445002e05e81390bae000405d804d0092172c02b85ef0c6a00cc279811300161bdc04685a3081e1f6c518408d802e005400085ef0c7a280431989fa8067000405d804d0096012402b840d0e3219ec07a809b0bb6118401980931596147c6ea827880670db400480570066377469a808d1bad04e605e85cb0bb2015c20681a1000202ec026836d0092002402580330226145c24584611bb2374c0468d30822701340248001017618d400586f7009617c44f189e1022a153c6ea40bd8bba176402b840d034202f400085f10bde1f6c32981131bba376c28f848b174d044e02b840d0342024c09c851f022504e600085f10bde18e462282d1189102f62ec85dd0179045600085ef0be2070a089c48b1bb102f602b840d034204543ea80bd000219ec34285ef0ce617c4165811322ae01fc09d851708a2127447893c900ee01d432c86fb07ea0da448d813905be1df46af413ba2ae015c20681a10cf61c94a6c92f101d6025c40841158bba015c20681a1022a00042f885ef0ca60b2c8ab807f14f6145c30b8911058e311209cc19d194a185a08ac0010be217bc329805d0126185a089d507189e169464540f58092013400080bb0c6a002c37b85ef01362b2c1638a2c813718d400080bb009a01242f785f1141a28a451c82d10ded025e0008d74812700042f785f1167e00042f785f118f5023628f853a80bb017402b408b8ac20a32035c82f137d017628f85251a2d002e02b85ef13b627c42078a0a8003044c000800b012650a43b1894a8003024c00581590002119c0d4828d0ad5002e000806b270e024c23381a900161364339825d00aa16dc98086db00ba4da413b89ad0012020c07680570066103434287270bde1c4c88993c1007611143ca87910df20d3414188e52172476c2b8405da70e13644d6805d1a0204e468e405d8276187a005c06b270e000426c936904ee03b49788487135a002404984670352015c01986850ce617c42fa85f325fa0b142d8856b114e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea43d38166830b062c0c281971da906be0dd81af036a39e2127c24f07d60f9c57e424f95b60fb45bb421397fe0fac5aa416782ce3522100c1010635075614683f482db142c07b854882970bc413194dc8037006c75e85d11d29019e03387db0fae10ca033cbd100ce052c1e590ef0e2e1f24a5a414b83aa17dc033816d0fb2080c0a586af07960c34133942d255e093c10641d580ce0f2c2878bcc82db019c35783cb0db622da0a5cfd700cd03b616483f880cf019c0a587cf23f602f436d82fd1796074453881c901da52e20a5c0670f961184033cbd702da052c010814b02da019c5e686db06fa27940ea86a70e921e8c100821313ae274a109cc0d0e1251f4074801f050a0734369897a8403019c0a5816d179a143c4f2837d167648d45a783c10bc227420eac6db05fa02f41dd83f9205105b69d787d91795052e1148bcd00cf019c5eb93af0f9e2f2a033c067029605b455d8631179e1a4453882011202210c0ea8585174d08062b48b4e83ab1ab43b4862f0d6e1e8c44288bd04020b8c36e8ae704da1b4c90881d50386109425a8bb884031ab435b87a3089a2ee423981d50da20be412d821315ce0fb415d416d8d2209ec46588c710ea41b446187bd29d21d441ec816d04022f1a13dc6b726661b848d58ba70d5a2aec5dc82e308e60be457341f388e60be20b6cabb24f22c3a0a5c30b17a5019e3488bcb0fb22f4c3a987310c76019c0b688cb10ea17f40a58b0f03e62aea0a5c3c9062209ea033cbd30ea61a444cd899f15760b9417182e700ce052c58783c906224b8c1ed94e6829718ec39887530d6e07cc93c834711c221ec457814b08a641b4a7487f886171a4435b91170c764ac448088bd0b9a1b7a10dc3a100c504ae326812a813b0c2c04e4203909a10f47eb83f506fa26cc101811112fe086c48a858f221e160c47e89e920e63bec91c8992887b10f45e9846702d22c743d18717296a0fe416387490f3a25fc5ad8bc3180a536c184858f11fe104c5f78507004216ac5f0443d88ce1c5ca5a816907b21d241e582670d5e1d4c9ba927d11fe2f3444988b316ae29e40b290f50b1e10f4a798bda88f70a2c98842478516091a238c5211dc911be8aa893483173ddc0c58ee488d3040434e4467879621ca230c7cf0041054e229845720c504c60a9813084d308b48f84015802a09a21b9c01506e5104600a8410876b00541da41ff802a07fa20dc015121d0e3600a88c886bb00548964325802a162a17bc01505ed0c1e00a930285ff00542b742dd802a0c9202ac01500a908fe00a84708447005416e4201802a197a0e9c0150719073e00a8200837f00543214181802a0c1a0a6c01509e9046e00a861882330054309410f802a1242071c0150c0901fe00a915080f70054301406b802a1432032c015047d018e00a85ec80c300542f2405f802a177a026c01503a5012e00a855a809300542ab4047802a1552014c015005100f600a807a80331f540e880188037173c2e68e9280331f443ea80f8802f005c1ae8180802f230479b4015922600f4030805f002e0054023804900c6019400d81cf009a0064071804b0a02130c25d814d0b76088c0bb82ff00d61882025c04d0032018402f801b039e005c00a80470092012c84d807f07aa475c2be847b02361f04146407f8f920062025c0190f92013413380190f52018402f801b039e005c00a804700920f5490d80c9023611ec49b93bf0f8a0c8200cc04d00c2017c00d81cf007a0054023804900c6019403f91d70032106c28084c30542426c182810f009620bc07d8399044d012e02580470d85043e00d805f00ca00f403f91d7003214042db816308c2291450681bf12e101fe01e89bf007a006c023806100be073c02487e50fc61d0c087862100fe0062087c05f009a00f40318195060901fe026801b007a017c0328501098612ec0a682230d5a0be4417404d80c2017c00d81cf008e012400b801502ea0f540318065021e20a440b810d031a06649df944d053e0a2c69c87c900320aa426180ac8037005c00a8047009211a4026807f08ce11a4030805f002e005423785dd08ce11a4030801701920464030805f0036018c03293bf289a482c0ca407f82ea01fa233c4671399046608c847b802e005440b8175008e012423ac81712520e6421c446f861a136c84d811b102d11a6030805f039900f601e84678b4e2682230c1c9135d109e78d81b11ce9013690985af0b6616d402f8061039a005400b8177009a26e44d28427133100f64e6805f00c2073402487d70fb600f21f7c6c9038506de74281b71edd0e1e51e89e50b1a26ea071c3ef01c60e1c166445f896606c47af445d8b9a237a228c6a929510136026804700921b3a226c6b9183d112e23986b1038511165888b5106d62f8221fc27103d110de3a0876083c307841c241db908224340ed4165980a2c5c1b58b56813b059404e443383a203e201ac285006910c626e821688570f24952428982d20a248b3441b80be01942818018882b114c0a587f4881f0cdc0d4440d82ae1a6a059c4c5016504de09b8bf2823f1a9408f4409903e3db2203c14b0e6d1006045916682df05bc9b2879887ff119c3ff43fda3fa524a1f4c76b05c10f8e1fc83ac87c30f6c9ba43cd8dd2070a134c2690dd50f0e125935a876f21541db40b5a42a02d21abd28506ad) (ReplayFast.packedGroup 6 0x88428783b304460d7c12f88ed109a53b45a3884d11fa41cc83e801084bf143c1d9884d1fae004448a937511fe23f4427907304be2c0c91c8b4684bf21340fb8b0906d600944d94223909a2e3c5ad8c1107be3d3435b88fd11b241cc1504221801a1f6442687db04462e3c5ad8c0518220f7c7a685eb0d6e240447e90730442097c150cac71fae2c7491c801084bf141455f825f08da15dc0b19382844300343ec884d04462e3c3ed8c1116b63d3447f86b7180a0c3c3ce8a5908262c747eb822111d9088e00687d91366003411187db06be1f644268011122a2b4c9ba4223971251cc5ab4221971e0ee45ad42198432003447342198fb21f6c008858f17da2c4c5f48bef063e1ff49ba41bb8fbe00343f341b3a35e3a341cc8e8a835f30645e98c050d6e141c2f582f282bf057c83085251e29057e290851f1e2104be2f08816801b057c09787cf0fa600345c08b4f00220f740d7872f061e1f5426b8693114506be3e787d329fe305a0afc7d3025e1f3c006858d0b5e057a09dc2b9056904be2f0812f0f921f3c3e981af036616bc2da8011070e0c44944813a836704bc3e787d30f8216cc2d7838706b20a320d7c1af0b6615b20d7c7c90f9e1f042d984b7020a0a34940412f8bc204bc11187c9035e00442d785b303763a247e181bd03663cca0ddc5af0b6604b40d9d3630cea272a0d7c12f04461f2400881bb035e3e340d68ea8825f088c3e482190b6a16cc09791af0366004210cc223043216d489f806f117e088408b89ca843316cc11182210f921f4c94488bf020a08640d9c1b31f1a50f47e1422384421f4c1be4221844608843e481690f8216cc2d782a106ae43a2096c867036204b2150c7c1051a05a43d281010b5e16cc2da85dd0f92486c3ea87cf04da023c1cf8271243a0bf40148355080a4d8c469801102fa03ea111c7c9044205a43d287c10b5e040411190e902ee0cec1a280831395088e0b487a502024bb2110c7c906220ec4944921b02d21f543d28221044616d490e422387aa4fa407b89d284430c4494482fd02d21e9419f89d91d9e290c03787c104fd083e150926d05b900de2b693e9020600dc142417d8a3a18da0acc169081d05560b4832f035105361f6817c8127024c578410f890600a201ac6d9006903c627c8fec80f71b9437681c2807b00f403d85dd01f1039e3d484bd01ce0b44118407b8622179c0788953212e0d32031c5c309da1722029c7a9044609cc014403d80a605a401e83790fa2018c379916680c700f41bc845902aa1f74192403d807a194402983770fa21f740b491670a320c9201ec31102d21ea40a6803d0ed6018c03d83e9021e1be40ac8351041e20845378221212a0b643e883f882b31dac3d48278807b053418881690f520dbc01e84eb02b10dbe18881690f5213bc0acc5c101c606a43b385c680a70c44029834d0f2a0c4441b805382b20ffc3c187a900a5080ea1b826d26b506460ad81908023004404dca6d0b4a29c2008c01114e2166c53b401181362a045388011150616bc3624011802229c204dca710f9e2a0c008c36f0b56004454085a714e10046539875d14e21ed435687d914fe026c39987db14fa4ac4a768a7911fe23f43a48893116641cc293853127261de41228a7d0222080c0c68a530022292c1148ea714c50dbe2c78a7486cf49d44d88bd486b717342908bca860f52a49368306816b02d42114347a62224941b743418ce2206a19cc07107850ca60ad869a84a70d4c84a87690519078612987a9051a0782189c37306490c3685d91f101fe0eaa185c7a507dd0bce3ce875f0d824242175d03f1ec50b966f38e050362388a16ac11905190b3e306947d0219054e87181531032102215dcfdd1e6e14b47ec42af857e0bf2155c3f723b10a463d683f708dd08c606386cb046105b63d3816c830b06142a54285938624a213dc6e706cd073626781cc83371c540cd425b8e2e096a131c735065100d6167803480bb037c02e425785e60c4a11ec04d11b5054e2248152842f1a9416a41f183e2265a0fac35b068107360728338838f1a8c25241c5a4320e2a0dac69f05d62eea0cdc71b04fd06461bd81cc82eb0c7401041678522180471e407f84ae01fa09ec7e91dc903664298199034a3f32061c839060902ce05981d101b2030c7118a7b1676486c8bf8416818729dc05993e903a2036407e813d0362059c5aa812317b21dac0ba9295011215f42db828d292e030a0bac1671bce1cec2be828d1675059e07e8a7b02ea02246f3413d94ee071c0bd8e05049a067c7ab9147287203ec7a7824113521dd409e94291ec504f6733803f010604f4229844f03b60aac7ae413d928a0c7459d40d981664fa40e88167008200b43ba8a77012a50e40ce81df1f8604f4a148fdd01b20624093914d0246217459d831d06e1062611e827b1f3d036606680d91d1a20847ed4095812a2af444d4167833a3cda059c1d10322079405993e908dd02ce53b8f77038a071c3ba816707aa3c8c1268e11031200b40cd8f8f2a52156413181b5088602cc0fa821708a62182131c241047a08dc4848f85055e3e1a0dac04121e62514091831d024e4a84430419194ee07440da818927d2098c0c88e2284f7090411b8fb7055e3eb2131c1ab0306381212dc71d066e0e3a0dac1d114ee059c126846f03174fa49ed83d482cf)) (q (ReplayFast.packedGroup 6 0x1a2c34083bd0fba1f443d387850f1a1e54080851306d205641f987ad0cde3e3c7e68383030639020acc68b0cf20afc11d8a77233a413c5039050821309541bd87a706360da42888015005209bc17d40ff8fba03fc3e8951b064903fe1bd86ef0f4e1b9c0ac81c30fba1f443c2878d07d2079ca8d81651486467418d83f501fe04240c24165aa36079c0b1821b074e0c340c74163863603fc084818e82b305643ee847d08ee0dec27d41598f1a1e143ee87d10f2a116c0b6807300ee075c1924085804a02841498085092d043e2058513021d051e01283c4828b00945fe41318a7204c2096c02507ad04762d5809e822302ac2ba84b30e5a28dc8ee40bd817a066451d40f39a92061c6b040f18b2a26aa063c7a925ae031c8d7921d0606205c037825b076102f672781871c99027e01294c080af1b5c012c057004a4a1a04ec3cd054d019e1fa846e80af03cc00881c9004a0744033809d017a044427c84dd01e2027c02b8fdb0b8e142c3b581d480cf02f407980670b3e2c2a088c7d7013d03ce01280bd17960094a8040f18f96027e01281e503a202f4008809d013e0c0441981c901f21374078409f8b7200940e880f9013d02f6079816910e602f4012800481e7009401080bd817a1ab412e809d08ee00943e584cd03a21f5c3a180570f46171c1f481090bfe0c1c4c8825b07ea476205ec6ad004a027438880210f9604b42e3409f804a1f9204ac09502b2476202bc09f233a1f2c012800500ad027e02b8025000a1f2c02b83d902321d0c012809d0b8e1dac1a183e906320f2408e81d107964204a6c881680af0274012809f00ae1f2c2e3919d08561dac0c04057813e05a4439809d004a074402b81470f661a8427c81fc80af027c1ec924f233a009404f816910e607441ec80f90b72015c012809d09f210c4008409f804a008404e80bd20fe00943eb84f903a2027c3a183d90f460b6c4528767233902f6012802103a21d0c0a389c68127053404940ada5a202b204ec5bb004a00442db806703a202f47eb809d01e6019c2db8025002202f40e8809d1fae100c2cd8bc715760d3c5c040f3804a2f645c38bff069e2b0205ec025162a166c587409d804a0f24192406582d2486c032943e80cf00940ba8025250e051405e809d004a0c740e8811100ce058c38d87830f0a1e043b48325079e171c01283f5002207240e8847d112216043d680f30ada22540ef8fdd1fbe3f0c11784bf0b36091400b82bb113d058e01287d70e861e8c2e38a0508fa00940e88163021a0f3c448829082c710a401281d10f4603cc08080290d3a023c49487b1058a1eb41554145863a1f5c3a187a30ed628143eb85b7004a07440a2805909ba13e42ba4145863a1d0c05e876b07d21e8c0798200817b0c7404e8111017a04b63a183e90a161dac01281d100221e8c2db82db028a0f640a6809302ca191205ec025002207443eb87430f46065409681630b8e11f40d7841b021a1ec417c82af1d9e166c05e8bd0835f00940e8835902cb0d0c0a3892882c700940e8871b0f060c943d88025064a171c23e82f90b020fe41cb856d0986133c0a0c1db08ba2252096c0250e861e8c5028b3b0e36508a04ec0250fae1d0c0888bf9013a04b41df8195158104b60129287022200943eb8bf9013a2ffc18e801104262f2c0b18bd902821ef43ae8507025a23fa0b1c7430f461dac1f482db028b142c01281d10b6e065414294d905520e744394141822200945ff8bf722b623fc5ec879d0e82141c9288b54825b04b41848b54825b213c0128bff0f3a2e840f5841317ea2374885409d804a2ffc18e8011028a02745c34111804a0c743e5802081bb04b47998e89037a3f0a04ccf7f03623caa033c775063a0084012c7db001a1f6442681f7004a019c06e8c1117be04440b48fd70792136c4398ac502c615b45d881470131044658d801107d649dc09183b711fd037600687d9109a1adc52c87b70282143c1d981f7043a1d243538111001a1f6442686b700ce00943ce8a59120223fc45e884f10aa05944e089c5163a2f8456383090d2e00441f5812306c60d8411b80dd13ca141c3a0843717421a540f681eb0c160f9431782e705c62f04295841482cb23fc0b28b11002222ac58741659166213c56a938104c505063ec8111004a06bc47f8141116630140b28bdb27262f320d7c00d0fb2213435b8a590f6d05060888067004a00343ec884d00220fac0a08b1d035e2f820a0c8ff11660cac3a3928d088a153c587411180ce00940fb87d9001a296442681691fae0f2426d84e9062208a4439892302c615b41ec910f02820f6c5638bb302222f820a0c16315862f6c5d68111a5ce026604c801080cf07dc3ec800d14b221343ed8b5916b6050400687d9109a1f6c5ac8b5b00ce2d5c5819339169d019e581800d0fb221343ed8b59004a2d445ad86a70e9253b447f8b4f0222149a012c1f70b5600945a9858f00cd05067eb83c909d20c44114892307b20f845ab4025801a07dc10c83c9004a16ac7eb8140843300942d581f70432019a012c5ab03ee00343ec884d0fb608a428783b300ce00941f58010804b296442680250b1e2fb2012d10f0b1e23fc4dd8b13109e00920fbc7d9001a07dc2d585830b1e26ca0fbc00d0fb22134008825f04421f6c28783b3044607dc5c188ab1365097e3ec800d0fb6) (q (ReplayFast.packedGroup 6 0xfe2009c78d0f0a009c86e800700da1f4404087a700ba0a3416a85110afa15ec07180f7009a0cec1bf801307f20bd421088172062026c1a4816b0b362e9a040c7a7067a08b413e850b064901763c68785004e43741bc87a704f20172036c00721ba009c1bc87a70f0a1e3409a82790f920b5402e4007804e001c3c6878521ba1e9c0068379035e486c8ce82790f4e0204237857d02a9001e2ee802721ba1e343c287a706f209e4003805d825e0202003d0dd0376009c3ca85ad03461e343c287a70b560e441bc82790fba00343c9828d023214442be80e307f20cec0368007009a4b5c3aa84e30b961e9c3ba8ecf0aea02a41408ef100ba004441480bd0332063404c878f218a00fc8bd40a98aea121c27185cb0eea35bc190817f10320b4c34c85372812044405e405d890e172c1408ef102be1b7402e8243111a26f43fb4007801a0fe4156857d0b5a4b5c27187a7015230dc02f833100e63bc4169916f10ee3b3c2ba80b9000e057a05ccba706920042036c60f292201b405c41a38f0a009c86e83790f4e09e40d1828d0afa205a0d1c00d07ea068a0ddc78d0f0a009c86e87dd06ee0de43d3879303760c1499a8d0700e609e40e194a9095e1aa420f81ef051a10a20e1c92905fa1e9c0aa833b025e15ec90a860f0232017c15f41bb804e1e543c6878521ba1f7400681af243646741bc87a704f2036442291d8835f0fd40ea83c701c505f62bd823e804b00940be4195804a28f20c8c02512ed063e01283bc830b00941194183804a24720bac025092d05b6012832680870094021415d804a05720b2c02517c9058e012886482b700946174159804a0b2a0a8c02523a504ee01281ba826b00943f1412f804a0f4a087c02515b904260128b7e81bf009457f40b5804a304a052c02516c9017e01286b2804f009c3c2878d01be017c2be834280bf037c02f87c9015d017e01280a50f1a1e9c06f80270f0a1e4c084839506d20b84288857b0b8e177405a810f07ae0a6402f950e821f00941a340b5821e02943c6878501be009c084839505c2171c2f087a704d2004405a92d7025d02d65d387a704d203dc4148525016a1672087c0a50f1a1e1406f802702120e5417085c70bba17843d3826901ee0044243812f25ae0d2405ad23d0169042605780de814b009406f80270b5a16ec05287e281ff00941b340df804a0f4401340c5804a0f42057c04d1942106c1d88481090600a618c8028814b0acc1eb40a3849e29da02fd23d0171009e3c687850f4e09a4013800d00be0744040c10d08d224a2013c1910f0a1e9c3c680270202017c1348946804f009c3c687850f4e09a401287e30bc2043202fc78d00be012c45687850f4e040412880810f260dec19480c526ba00a4106936d0832028c494405f804e1e9c3c2878d06f602bc025810101be03fc052824900be0da207fc66926ba269c008866906f6012c12a8305217642d407f82cd052e24a207fc02506f642d485d80d907d651fc60d40df809642ec1bd87850f4e1e3408080810f26037c13680c526ba47ac1018339005241c426089b7086a44fa06fd2bd009642d43c287a70f1a0404040935d005214441b483a701bd02be01380810f4e1e4c062935d211a00a42888369004a42349ae8029090214445ac837b0b020e9c19990b501be09543348305015e2d5c494892f014618c45df8b6d0b4e2df206fd453125103163d380a501c60da2052c319062e02040148481074608f2040c48302e608f202fc7290a2614448a1843f0051009e07f87d10f4e1e143c6879306f6009c04085511316017c05281010106514c20b92f1007607fc1fc935d271502962a8837b075a14242a882c1102202a2040c37b0dd2095410f857f0095017e1bd87dd00be42ec84b892880bf009c07f8793131608f2013c7a70f0a009c3c6879301fe1e543e887dd0212144c1b48775045a09d402f802306f6425c0b1405f86f61e9c02f86e905820bb202fc025003a008c1de837b0db6262c001803b07e61eb4827905320a23d5c782845301be090c4c38041005e19042fb938b11c900ee3d38389057a0292013c10906f603fc3c980270d9a0e2401d801f00be15e4052405f911200ec01386cd02121e9c04086f100be15fc0e140818cc21b3407f812b044a0b5c108824b0e02020202fd23d06f60d7402f818e81031f743e887850f1a0b840f4946302b60c9201dc0250212009c1c486cd077a48f43e887a70f0a1e4c18d8369016a144408786090052070c9c586f107ea45c4040919d03e1009e0128109077a48f407f87d10db61e9c3c2878d0f2a1e4c3ba83f30f5a413c829905108a6054481780df0486009c18d836905c214441c88f57008204fc06282c1102204ac20e85530076412a062c6db0d961b1c501916f203e413430a89b51151009e829904f247a0dec013801f026a056436586c7018a48fc21d8ead203e04ec82684b310790566160812b014a107410881f0826b007c829902f0486413c06f905108a648f41bd86db04ee1a944088375054607ec36380c50652103484a944f0c92138c782813b0269054601287d107e60ef43ca87ad20a203fc8278109247a0dec3ee87a723ee1ba4378805f288605440e18fcd06ea120c2e980c5187229da084c37b01fe1e4c2a8825502b20424132826a82b3009407f87930aa247dc0a8923d00be) (ReplayFast.packedGroup 6 0xa5c03c83a507320f642f08053973a0a1201ac079004e068c12383a507320f643d4942d04b2178414280fd022e05dc01a81f6804f01e40068247004e0614019c1ed0041009e2f080790f520e940fe81ab0206000497381e10962172c1cc83d9224a49b4008828505de035484590bb01fa4d5c08b88d5252a014c20880750c9226540a281e9037602c41048033004e28443339408820701e41cc90dd0002002a055c23301fd01ae055806b03b5039e2be85af0f4e036e3cf8384812f517c04b9324819b0fb41f5810e8153012401e835b03b5028e0df92e6813b0744048c1ef01f101b635d823680d7134c22f8f388093237c175403d8fd20fc2015c0dd11aa05fc172802d087206740c48e8d03be3f7415d80cd024d006e2ff817b0351005e0008015834604d2000c0210f5207340f681ef002e0e74000912524da005400d810300a6171200dc03d0b8500563c5820a8003005c01081ed03de099c11080010116171a000c2670442005c00a802103da07441cc81ef00221ea400085c700da15fc111814102d500060e682670036079c000401b804207b400b81d10f5200541cc81f103de15fc117802b0fe2006c196402ba7d200541cc81f11796028c05485a702a1005e0488017020605dc2bf80210f52005c081802b04ce01ec10383fd042e0ea2015c7a90261005e048802103da07440f780110eea099c3d4827700d61e0c3ca878b0202095c22c883f02ee088410280e7235e15942b382e104360c5c1d181ff009203ec09481dd01ba088c06d8093005604f49d180168123073413387a90122020c04e40e784ce07340dc406b804207b40f781cd04ce06e401081ef03da099c3d4806b03fa1714036c76b0f5205c40b984770a16088c2a48125038d01ae010876b03da07bc0e68267285a01ac003850b030201b40c3820529264d02035d2af007b00843b582670f52171408f821f00d6131a00ac399073a0f1c0e6802104ce1ea4073824d002a19fc01e8231101646bc038812b047a08840cd403d835e052c106812b06a5008686e802080770c840324021807a0df40ca801104ce1ea4010811d03f608b40cb823b01ba0e644ca81a7034a387c41680830e76045c2d7857f00de0fe409d803a8477093459d89ca845b0044231824d1391065e59d80110f52272c4e9824d01ba20b41cc8197181507ee845856d13a501968a98a4d0b9101860cf8c34802b099c3d4821f0402005201ec2670f5250fc1e390e90276073401e8251045a07fc90b8065049a096c10381fb00c208ec0ea861d0169096e13383c7042e43a2128c13b035e08ee13383c721d200641fc41cb8396067c0d28ede836340dc0cf8fbc8143020c00880a10bfe48941c2818f83b603ec36e80d6827b0c741918117027904a661c80c58912094203cd0dd0476031403c818f036204a212ac19f034a0fc2094c17b002224a406c8129049a11ac128d34f1e6906c659d823a80b706c46f24003925e255c001805b0dba22e211dc0c521ba063c00880790476422c08642478b8a04742e440ad821a205c123829f0159082e10585c2849f09fc24e888a84970934152419593ca169c0ca40b58cc602d2023c0470169026e36d809a849310cc05a41c7838e02d2026c04d016900ee01d80b4827304e405a409d813a02d2012c6db004900f601e80b480f701ec05a405380a602d2122c30b0169018e03180b481cf039c05a4231846202d20dac1b5016908fea5680b481871b6c06140ef8db603ba11ed4dd0169006600c80b4825704ac05a414b829602d2103c207016908de25580b4823f047c05a4233a95602d20dcc1b9016908be14380b481f303e405a422da6e602d20e2c1c5016908a61c680b4844b45c405a422386fe02d2110c3750169087e1b680b4843b09ec05a421b85ee02d20afc15f0169086636d873880ab015405a42178a1202d20b2c1650169084631480b4841b1c0c05a4205842e02d2101d4bf016906fe0df80b484030af405a41ffa58a02d20fec29b016907ee40880b483ef1b6c94541f1a2e602d209dc6db027504d636d813483df1f4405a41ed8fba02d20f5c6f1016907a637680b483cf1b9c05a41e58d9a02d20f0c6cb0169075e36380b4839b1a9405a41c38d4602d20ddc69f016906de36d8654835f0bc405a41ad89e602d20d5c4ed0169041e27b80b480bf1b6c02f4029862e00a206bc1070fd5006e06b801a8347003402b419ba4da08320c3c78103c102168a3808482fb1c840cd415f8d460d9205acbd10b4e02d20aaceab1ea206c47e341458e9a3f4a088c311069503d680a89a31939002e59d800a808f011c17a405d839a03d2013c05d004d035606a8821100903de07b81b70356109a07bcf2f1e3606b472f40b99e323cb40d68e5c816f1db44be896a815311c47ee406d8e8a01b43268134807304bc146812c806300c401c405780ae2f2c2d380570289026e13386ab040a440c96140999e7a067c7ac40818f1a03da00ac015235e0ec2036c0070f310176247849320a9009e2458e42802b09b490e4013830e067c4b54007804e004c2be800721ba0de43c287a704f2205a009c007004e0de43c287a704f243740aa8928800f1e14013817d0026001c3d38015051a0da42c083150d3900560be87a70e52142c2898511002a017433887c5037204d202ec393016e0b7a026c3f505ea)))) (q (q (ReplayFast.packedGroup 6 0x7e01f93e900060044009800b002a00341a283c707ea467400f81151a55007e02e824a8027178400a400b802a1784001803f002a0c0c06093e9002209341ea800b0d7a056406f851a8017000c00a803f27d2177418180c1049a00442f18013016e064c73980d31e2e17647bf83d5090e002c09f80150022047400685cb048e03c40c884b102c6048c2c784de8017012c28d4003802a178409d8015001a05ec01f80fd0056000c34e85dd00160fe401380bb0592083c407400b807e000c39d813b000e03f434e802b001609640888b3a801700fc00a805f02f6000c12680110ada1cec2ee813b01fa1a740c7878105aa2cea001c02b0276005401f80fd005a000c04481770b5a45a4005913f018e01bc9718116800700ac02f856d00061e840ce81a71e69000e0158015001a017c016856d0bba00d4001813b004e0fe4161886f007e03f406485d9002a04ec3ba800d0d320bbc49c845507f20b0c06780110b96007c0ce81a7091e3f4c7d5813f0472049c8bd81230a5a169c0248fce803f033c008801f033e016a00fc0531c55000e00a800d02f60fe401f80fd019204ec2ee802b004e0afc01b8793004a15f400f800302ce0442029c13f002a0bbc229800d07f20b0c70d813b0eea00442e5893904721a64a4f917b024614b42d385a51c4e012621780a4806b017c008856d001e04a40cf81a7006900b60158015001a0fd48ce800e805700fc0158a7b00d100ae0388015001a017c912803f027605ec008856d073a00ac2d6857d0bba0e140c7917f227d00ae1cf8071002a00342e5805f244a00fc07e943b02761dd4008856d0e7605dc04480dd01f620142ee85d9048e034412081db009212c44b184530dba014c06b82e50056150c016848f10de5022038d14700d200540069225007e2cec90d81b7093901a600a800d0b96017c912803f01fa50ec09d877502f600442b6807902f207048ce946102d20cdc2ec85ad0afa00ac06281a880bf047400a403f802a178401f4051948e064c0d28ed4807f04ec01f8015023a15b40bd801100a2001c034817902ee4a54041847480a3005401f811d0ada17642ee817b00e200340b0805100be01cc20b92f11486451c14b8065064201fc0769493244501ce02f803f002a04742b6817b002201c449484750432017414a815c80bf00fc00a800d07ea01ca028c03f002a04742b685d902c20034028805f00e7467407791d880bf005401f811d0ada17740bd8011001a01cc1cf805f08ea0d64050405f807e014400a85d902f601c489f92010112017c2d6935b0f121e041da926d02dd01ce01f8015023a15b42ee817b002224a412680f480a300542ee800d244a009a01fc01100e200542e5810d102e04742ec85dd0aea01cc05e803f01a604ec03a87750f52290c028839501863b3c040882909c606340cc80e3129e09043c9822c810300542ee857500e2043440b811d00e601d45218051072a030c76786dd0f5204ec3ba80bd01a600fc2ec85cb096e02041c289d30286249c12080e311050146028801080eb0054006806680e7005440b800d049a1ea4033407180e2177400a4071802a1784038405380a6165409b407180e201bc00a881721ca05ec0088929001a04ec912843923b20224072919d073a04741ac807480e3032c037807100e600542e580e901d6038408185751d9e004405e811d0bb200fc09984e3105206340cc813b129e1dd43c980e30482274a081c07300e201bc07080eb01d20054006801102f6439407a813b014204741ac40f5802a04ec013803d034a04a2077c08300f2518408d818305fd030e0758293018604b2033d19d00cd039e0ab90e701ce1dac19240e782fa044a071c02f033206347bf85210f0d037ea1f81a081b702c40a340cd888e2512062c769088102c610083f2813704642a085c2813309540624075870a017a030c56d251d017e12682151265014e06680df07ce0422028c3b1020a0f52020c5ad013d00d66ff81bd1bc1009e013803503d900de006817b01b5009e0f68027001a047459d917f06b207549788781129100d608e835900161d543ba85cb02f6004400685d907ea0e8c1c28369125e050c01b81cb0dba090c01a89ec806f00341fa83d9006d00d622b883501320554017804121e6048c20340278276009c0bd8a7b074604ec39d80e3070a16b40d1808301fa03249f4800b0eaa1dd42e580110bb20da446a8b3b22fe0a7407a81cf0562105c0bf815304a60fe413b877f0d320ab43fa884b05d205fc48c81b100c22594a4f402781fa12bc4a4846500a200960738176801705ec12688211252252407e80e72529000e005803500f2009c0d1824707460e6400887a9004a139402990310e76020c33a81770216000c1c2813a80a701e41d2839907b2014a012c035030a002c03c80270346091c1cc83d924da00449738285044e422c85d80fd26ae045c064929500ea265401282f90682065402f89a30455002e01a802700f20e64077800a806b01e401383a3073249b43d48021013602c401a807907320f6419a8075022e178414240b1823a004449888eb0e764bc412680830cea03ac0bb9285070a000a04dc0790042009c0d18247074a0e64892926d0f52112c35882c709ca460426792fb25921cec33a817701622094147809b083d02c60088809102617840014035806a) (ReplayFast.packedGroup 5 0x15fc09780ef00360e4c3c281d70ee500160058013000a0054a1f800d001100562f0800a8027000c0058005006601e2005c1d1000a002ca1f800301f207bc004c00900cd002e00180f903de0014005807900260fe41d88055015e091a009c079000600140e680f903de002c0dc8013048e07cc0ad40138f520014001820103ca00242858483090200a405683850271001600c80130bc2001400a40138012205c00a812f00261ea40058003043a02fc8188015025a04bc18887a9001605d40048003023a085c1fc81c5004a02ec05a92b5066204840dd8c6e802b002c00f9255001200540a3860c802b002c00180152536070ca3e8087048a007491990310022007c92a8147009a4674403401f80120614306800300f2002c1d78319262e0eb43e483e3008e061410b87a9002240c494d81c5269202da005c00b0033000c0f68056802b00240864013801a0052005c0150bc20024086800b00261a043448009000604bc096839b04e209cc00f8121004e029c1c08085123e00640b2860711a5009e0048816803f1a2c34086890cf2002495a81f5102d002e009800b0d161a24001802104021eb400680f88027004c00ac0030491004e0068013243e000c006842d0d161a2400483f301b609bc16740138d161a2400180210161002e004800b0bc211ba005c00500a20026005849f0011002e00480030016003400893e9023a07b4009801520620f5400f87a9042e0fe413686bd004b00340e1803a803f4fa400880090016005481883d5001a0fd200ac00303da0044006802107ea46741ea80f30499004e08e8011000600340d6810700c621e404689ff0042073411483fa80170054004800b0026000c00894250316170c2bd804d02d9005600980090f360932009d28700b205b2005c0030121002600180ff04060024001800d047e091a004c003013a0aa2001c0ff007e002ca948015000617742ec813b003e002481884af013e420422882608013005402080090d52000c01f93e9002a177400880130bc6002ca94801f025e1ea4116812d02d20c7409d87750bb2235408e800d048e42041278511012e01dc0db841f02fe2344310859d048201f49fc4009802a00340098011000600fc9f483d507f217742f1800b2a52007c09787a9045a04b419b834502d20c7409d87750bb2235408e806503e6053c123817f210211dc12781d3080a0afc03b82d3083e2344310869901ee17dc11a80251fce1fd442f8831001207e405c402582fe033435f401f807e4fa400180110026005400686b1003e0f541fc83f503e650fc4f48246803f002c00a85dd08f61ac401f800d003e013c4f481d9048d)) (q (ReplayFast.packedGroup 4 0x4b9c06a88950282438c7e5814d0996006200ec011042602ca00cc8d5000607243f880450062465a005c001000a000c073800b0e2e1c741d3825700f61e62005d35d000200141d4800b011e0c4a00ac001017e00140bd80030732085c00a80fd03c6039c0f4800b05120c9200ac003042e00140008017000a0f640008003250e028c1424013800a05ec008892901b2093404c400b96760012004c001000600140bd85c503fa056a000c0050012000c0008a7b001605e2007d19d025e003a000c00502f6002407e80030192000439d92ed02be0562000c0050bba000c0008173015645fc84d400b847e03fa004c00303da002400280030042002c00992b5082e24a4021839f002a44fc03685ad02b1004e0048013000a00840058459073e010c0ae81690f52000c00a85dd023a006401181710202091c3b981e10992132c0da8e3d18de084200cc0050bba022400180ab02ed00560088475056e0182009c0090042002c22c800502ba010c009839f07661ea4001914720624b9c20b936903ba1d541128487038607f4037801121ca20fc07d81db007a21bc235811d0126090401781b303be11e40359176802700144e59031082e01bc002801121ca0372005c37d032a04b40c289fc801301e40b48005000605ec1fa919d02f2047406c91d90afa) (q (ReplayFast.packedGroup 3 0xb940e6800b01290026003807902d200140bc8001000603e42be8009233a03648ec812f0516006c0e6800b8ed606e2004c3f5000f0014000801702f6004400180bf002a002c00e8013073e04b40b4800905aa007c1ce857f000e0fa43b4824d003205740dc9095050a19c416b8092803f001400a8001017e002c00e8013073e005c008800308ea4da497380a90386022c0dc401d8002002c00a8005002e43942b6809b0a8e01bc01c8978803300140bd8003101607ac141400b8022000405f8015003a07249f4800501fa005c0bd80030192002c1cf812d28720d14111807b02d2002420082d50372171c3c181c303d6) (ReplayFast.packedGroup 1 0x10dd0006000400680908003001c1fa8007000a002407e917d029229ec9f4817900f205ec0088001000603e42be919d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32075 : (runProg 6 (evenMask 217) (s32075,get4 s32075 0) p32075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h91 h96 h106 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32075 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,Z7510,(R u1 Z4 1)⟩,⟨Z899,(R Z4580 u106 106),Z899,Z899⟩,⟨(R u65 Z1689 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z6751,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z202 65),Z3675,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1098,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1914 117),(R Z5778 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6925,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3884,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),(R Z5313 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2081,Z6110,Z2081,Z2081⟩,⟨(R u57 Z2918 57),Z7123,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4377,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1444 u91 91),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2346 u110 110),Z6402,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u128 Z3083 128),Z7305,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7592,(R u65 Z30 65)⟩,⟨Z942,Z4668,Z942,Z942⟩,⟨(R Z1763 u106 106),Z5661,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2658,Z6783,Z2658,Z2658⟩⟩,⟨⟨(R Z275 u78 78),Z3732,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1123,(R Z5042 u79 79),Z1123,Z1123⟩,⟨Z1966,Z5833,Z1966,Z1966⟩,⟨(R u117 Z2781 117),Z6973,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z493,(R (R Z4140 u32 32) u96 96),Z493,Z493⟩,⟨Z1299,(R (R Z5351 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u46 Z2149 46),Z6182,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2940 121),Z7178,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z669 14),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1484,Z5564,Z1484,Z1484⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6486,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7405,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3534,Z7691,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z4708,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z5692,Z1817,Z1817⟩,⟨Z2692,Z6839,Z2692,Z2692⟩⟩,⟨⟨(R Z328 u79 79),Z3803,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1158,(R (R Z5120 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2010,Z5962,Z2010,Z2010⟩,⟨(R u53 Z2820 53),Z7038,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4274 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1329,Z5409,Z1329,Z1329⟩,⟨(R u111 Z2228 111),Z6250,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2956 57),Z7200,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4457 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1518,(R (R Z5604 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6570,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨(R u128 (R u111 Z3243 111) 128),Z7434,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3589,Z7810,(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R (R Z4965 u79 79) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z5736,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z6905,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3859,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,Z5231,Z1182,Z1182⟩,⟨Z2053,Z6038,Z2053,Z2053⟩,⟨(R Z2881 u64 64),Z7071,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z595,(R Z4326 u91 91),Z595,Z595⟩,⟨Z1364,(R Z5447 u91 91),Z1364,Z1364⟩,⟨Z2274,Z6316,Z2274,Z2274⟩,⟨(R u57 Z3013 57),Z7259,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4496,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1567,(R (R Z5622 u32 32) u96 96),Z1567,Z1567⟩,⟨(R u128 (R u111 Z2490 111) 128),Z6716,(R u128 (R u111 Z2490 111) 128),(R u128 (R u111 Z2490 111) 128)⟩,⟨(R u128 (R Z3313 u96 96) 128),Z7461,(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,Z7520,(R u1 Z15 1)⟩,⟨Z911,(R Z4588 u106 106),Z911,Z911⟩,⟨(R u65 Z1700 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6764,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z212 65),Z3689,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1108,(R Z5000 u79 79),Z1108,Z1108⟩,⟨Z1931,(R Z5783 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2750 117),Z6935,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4056 u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6126,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),Z7131,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4386,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1450,(R (R Z5515 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6425,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u128 Z3089 128),Z7333,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7634,(R u65 Z34 65)⟩,⟨Z966,Z4680,Z966,Z966⟩,⟨Z1787,(R Z5666 u106 106),Z1787,Z1787⟩,⟨Z2662,Z6787,Z2662,Z2662⟩⟩,⟨⟨(R Z280 u78 78),Z3756,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1127,(R Z5049 u79 79),Z1127,Z1127⟩,⟨Z1973,Z5841,Z1973,Z1973⟩,⟨(R u117 Z2785 117),Z6983,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z517,Z4198,Z517,Z517⟩,⟨Z1310,Z5366,Z1310,Z1310⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z7182,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z673 14),(R (R Z4441 u32 32) u96 96),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1495,(R (R Z5590 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6502,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7412,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,Z7712,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),Z4732,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5698,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,Z6869,Z2700,Z2700⟩⟩,⟨⟨(R Z333 u79 79),Z3827,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1164,(R (R Z5125 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u111 Z2018 111),Z5978,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2834 117),Z7047,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4290,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1335,(R Z5424 u91 91),Z1335,Z1335⟩,⟨Z2239,Z6260,Z2239,Z2239⟩,⟨(R u121 Z2977 121),Z7229,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4462 u32 32) u96 96),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1533,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1533,Z1533⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6594,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7439,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3596,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),(R Z4977 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R Z5757 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2731 53),Z6909,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3866,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R (R Z5238 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2060,Z6054,Z2060,Z2060⟩,⟨(R u128 Z2894 128),Z7076,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4338 u91 91),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1397,(R (R Z5466 u91 91) u106 106),Z1397,Z1397⟩,⟨(R Z2289 u106 106),Z6330,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3027 121),Z7272,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z859,Z4512,Z859,Z859⟩,⟨Z1571,(R (R Z5626 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2507,Z6725,Z2507,Z2507⟩,⟨Z3319,Z7469,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,Z7540,(R u65 Z21 65)⟩,⟨Z916,Z4624,Z916,Z916⟩,⟨Z1734,(R (R Z5647 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2611,Z6770,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z219 65),Z3710,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1115,(R (R Z5018 u79 79) u106 106),Z1115,Z1115⟩,⟨(R u46 Z1941 46),Z5794,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u53 Z2754 53),Z6939,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z459 14),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u121 Z1268 121),(R (R Z5343 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z6138,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z7150,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4414,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1472,(R (R Z5519 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u46 Z2356 46),Z6450,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u128 Z3095 128),Z7356,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3495,Z7644,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z4688,Z970,Z970⟩,⟨Z1799,Z5675,Z1799,Z1799⟩,⟨Z2667,Z6798,Z2667,Z2667⟩⟩,⟨⟨Z291,Z3776,Z291,Z291⟩,⟨Z1132,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1132,Z1132⟩,⟨Z1977,Z5854,Z1977,Z1977⟩,⟨(R u117 Z2789 117),Z6996,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4204 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1316,(R Z5379 u106 106),Z1316,Z1316⟩,⟨(R Z2212 u47 47),Z6210,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2948 57),Z7190,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z710,(R (R Z4446 u32 32) u96 96),Z710,Z710⟩,⟨Z1499,(R (R Z5594 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u111 Z2432 111),Z6515,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u128 Z3199 128),Z7418,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3570,Z7736,(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z4933 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z5719,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2710,Z6889,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z340 4),Z3833,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,Z5163,Z1172,Z1172⟩,⟨Z2026,Z5990,Z2026,Z2026⟩,⟨(R u117 Z2844 117),Z7057,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4308,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1339,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1339,Z1339⟩,⟨Z2248,Z6286,Z2248,Z2248⟩,⟨Z2999,Z7242,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4466 u32 32) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5613 u32 32) u96 96) u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2469 46),Z6622,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u128 Z3295 128),Z7447,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3633,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),(R Z5762 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z6915,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3875,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1212,(R (R Z5246 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2068,Z6070,Z2068,Z2068⟩,⟨(R u128 Z2900 128),Z7087,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z644,(R Z4356 u91 91),Z644,Z644⟩,⟨Z1418,(R Z5478 u91 91),Z1418,Z1418⟩,⟨Z2293,Z6358,Z2293,Z2293⟩,⟨(R u121 Z3039 121),Z7295,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z879,(R Z4556 u106 106),Z879,Z879⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5630 u32 32) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6737,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,Z7481,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3428,Z7579,(R u65 Z26 65)⟩,⟨Z935,Z4654,Z935,Z935⟩,⟨Z1744,(R (R Z5651 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2645,Z6779,Z2645,Z2645⟩⟩,⟨⟨(R u14 Z248 14),Z3726,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1119,(R Z5029 u79 79),Z1119,Z1119⟩,⟨Z1954,Z5809,Z1954,Z1954⟩,⟨(R u53 Z2758 53),Z6961,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4084 u79 79) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z5347 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,Z6162,Z2138,Z2138⟩,⟨(R u121 Z2936 121),Z7174,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z4428 u32 32) u96 96),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1476,(R Z5544 u106 106),Z1476,Z1476⟩,⟨(R u46 Z2360 46),Z6462,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3102,Z7399,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3503,Z7650,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z4696,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z5685,Z1813,Z1813⟩,⟨Z2671,Z6820,Z2671,Z2671⟩⟩,⟨⟨Z304,Z3794,Z304,Z304⟩,⟨Z1146,(R (R Z5116 u32 32) u96 96),Z1146,Z1146⟩,⟨(R Z2001 u47 47),Z5866,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2809 53),Z7010,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4262 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1322,Z5404,Z1322,Z1322⟩,⟨(R u111 Z2222 111),Z6236,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2952 57),Z7194,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z717,(R (R Z4452 u32 32) u96 96),Z717,Z717⟩,⟨(R u14 Z1508 14),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 Z2439 111),Z6542,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R Z3233 u64 64),Z7427,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3581,Z7754,(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4956 u79 79) u91 91) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z5726,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2716,Z6901,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z347 4),Z3840,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,(R Z5210 u91 91),Z1178,Z1178⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨(R u117 Z2848 117),Z7062,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1347,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1347,Z1347⟩,⟨Z2264,Z6306,Z2264,Z2264⟩,⟨(R u57 Z3003 57),Z7251,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4476 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R (R Z5618 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u128 (R u111 Z2486 111) 128),Z6654,(R u128 (R u111 Z2486 111) 128),(R u128 (R u111 Z2486 111) 128)⟩,⟨(R u128 Z3302 128),Z7454,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3644,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1077,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1077,Z1077⟩,⟨(R u117 Z1907 117),(R Z5774 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6921,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3880,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R Z5270 u106 106),Z1224,Z1224⟩,⟨Z2077,Z6082,Z2077,Z2077⟩,⟨(R u128 Z2905 128),Z7118,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4368 u91 91),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1436,(R Z5494 u91 91),Z1436,Z1436⟩,⟨(R Z2321 u47 47),Z6374,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3073 u64 64),Z7299,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z888,(R Z4566 u106 106),Z888,Z888⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5634 u32 32) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2576,Z6741,Z2576,Z2576⟩,⟨Z3355,Z7501,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z7512,(R u1 Z7 1)⟩,⟨Z901,(R Z4582 u106 106),Z901,Z901⟩,⟨(R u65 Z1692 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2600,Z6754,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z206 65),Z3682,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1104,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1104,Z1104⟩,⟨(R u117 Z1917 117),(R Z5779 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z6926,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1233 u96 96),(R (R (R Z5314 u32 32) u91 91) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2082,Z6114,Z2082,Z2082⟩,⟨(R u57 Z2920 57),Z7126,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4378,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5512 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u46 Z2349 46),Z6410,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u128 Z3084 128),Z7309,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,Z7600,(R u65 Z31 65)⟩,⟨Z943,Z4672,Z943,Z943⟩,⟨(R Z1764 u106 106),(R Z5663 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2659,Z6784,Z2659,Z2659⟩⟩,⟨⟨(R Z276 u78 78),Z3735,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1124,(R Z5044 u79 79),Z1124,Z1124⟩,⟨Z1969,Z5836,Z1969,Z1969⟩,⟨(R u117 Z2782 117),Z6976,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,⟨Z1300,Z5352,Z1300,Z1300⟩,⟨Z2151,Z6186,Z2151,Z2151⟩,⟨(R u121 Z2941 121),Z7179,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z4434 u32 32) u96 96),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1485,Z5585,Z1485,Z1485⟩,⟨(R u46 Z2365 46),Z6494,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7406,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3540,Z7692,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z4714,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z5693,Z1818,Z1818⟩,⟨Z2693,Z6840,Z2693,Z2693⟩⟩,⟨⟨(R Z329 u79 79),Z3806,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1160,(R (R Z5121 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u111 Z2011 111),Z5966,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2821 53),Z7042,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4276 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1330,Z5411,Z1330,Z1330⟩,⟨(R u111 Z2232 111),Z6254,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2973 121),Z7220,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z758,(R (R Z4458 u32 32) u96 96),Z758,Z758⟩,⟨(R u14 Z1519 14),(R (R Z5605 u32 32) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6577,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨(R u128 Z3244 128),Z7435,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3591,Z7821,(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R Z5754 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z6906,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3860,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1186,(R (R Z5235 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2056,Z6042,Z2056,Z2056⟩,⟨(R Z2883 u64 64),Z7072,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z599,(R Z4328 u91 91),Z599,Z599⟩,⟨Z1367,(R Z5448 u91 91),Z1367,Z1367⟩,⟨Z2275,Z6318,Z2275,Z2275⟩,⟨(R u57 Z3014 57),Z7260,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4504,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,(R (R Z5623 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u128 Z2497 128),Z6719,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7462,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3415,Z7522,(R u1 Z17 1)⟩,⟨Z913,Z4600,Z913,Z913⟩,⟨(R u65 Z1703 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6767,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z213 65),Z3690,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1110,(R (R Z5012 u79 79) u106 106),Z1110,Z1110⟩,⟨(R u46 Z1935 46),(R Z5786 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2751 117),Z6936,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4060 u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5340 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z6127,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z7132,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4390,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1469,(R (R Z5516 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u46 Z2353 46),Z6426,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u128 Z3090 128),Z7334,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z7635,Z35⟩,⟨(R Z967 u91 91),Z4682,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1788,(R Z5667 u106 106),Z1788,Z1788⟩,⟨Z2663,Z6788,Z2663,Z2663⟩⟩,⟨⟨Z281,Z3762,Z281,Z281⟩,⟨Z1128,(R Z5052 u79 79),Z1128,Z1128⟩,⟨(R Z1974 u110 110),Z5843,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2786 117),Z6986,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z518,(R (R Z4201 u32 32) u96 96),Z518,Z518⟩,⟨Z1311,(R Z5373 u106 106),Z1311,Z1311⟩,⟨Z2193,Z6200,Z2193,Z2193⟩,⟨(R u121 Z2945 121),Z7183,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z706,(R (R Z4442 u32 32) u96 96),Z706,Z706⟩,⟨Z1496,(R (R Z5591 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u111 Z2428 111),Z6510,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3158,Z7413,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3550,Z7733,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5699,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,Z6884,Z2701,Z2701⟩⟩,⟨⟨Z334,Z3828,Z334,Z334⟩,⟨Z1165,(R (R Z5126 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u111 Z2021 111),Z5982,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2835 117),Z7048,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4294,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1336,(R Z5429 u91 91),Z1336,Z1336⟩,⟨Z2242,Z6262,Z2242,Z2242⟩,⟨(R u121 Z2979 121),Z7236,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4463 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1535,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1535,Z1535⟩,⟨Z2454,Z6602,Z2454,Z2454⟩,⟨(R u128 Z3291 128),Z7442,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3613,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R Z4978 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R Z5758 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z6910,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1205,(R (R Z5239 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2062,Z6058,Z2062,Z2062⟩,⟨Z2895,Z7077,Z2895,Z2895⟩⟩,⟨⟨(R u14 Z607 14),(R Z4346 u91 91),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1398,(R (R Z5467 u91 91) u106 106),Z1398,Z1398⟩,⟨(R Z2290 u106 106),Z6342,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3028 121),Z7273,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z864,(R Z4516 u106 106),Z864,Z864⟩,⟨Z1572,(R (R Z5627 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6732,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3327,Z7472,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,Z7567,(R u65 Z22 65)⟩,⟨Z917,Z4644,Z917,Z917⟩,⟨Z1735,(R (R Z5648 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2613,Z6773,Z2613,Z2613⟩⟩,⟨⟨Z225,Z3719,Z225,Z225⟩,⟨Z1116,(R (R Z5019 u79 79) u106 106),Z1116,Z1116⟩,⟨(R u46 Z1942 46),Z5802,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2755 53),Z6940,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z464,(R (R (R Z4072 u32 32) u79 79) u96 96),Z464,Z464⟩,⟨(R u121 Z1270 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z6142,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),Z7158,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R (R Z4422 u32 32) u96 96),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1473,(R (R Z5520 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u46 (R u14 Z2357 14) 46),Z6454,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u128 Z3096 128),Z7357,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3498,Z7645,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z4690,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z5677,Z1802,Z1802⟩,⟨Z2668,Z6800,Z2668,Z2668⟩⟩,⟨⟨Z301,Z3778,Z301,Z301⟩,⟨Z1134,(R Z5100 u91 91),Z1134,Z1134⟩,⟨Z1984,Z5855,Z1984,Z1984⟩,⟨Z2805,Z7003,Z2805,Z2805⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4214 u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1317,(R Z5380 u106 106),Z1317,Z1317⟩,⟨(R u111 Z2216 111),Z6214,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2949 57),Z7191,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z711,(R (R Z4448 u32 32) u96 96),Z711,Z711⟩,⟨Z1500,(R (R Z5595 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u111 Z2433 111),Z6526,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3209 u110 110),Z7423,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3572,Z7739,(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z5720,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2713,Z6890,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1173,Z5170,Z1173,Z1173⟩,⟨Z2030,Z5994,Z2030,Z2030⟩,⟨(R u117 Z2845 117),Z7058,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4309,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1340,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1340,Z1340⟩,⟨Z2254,Z6294,Z2254,Z2254⟩,⟨(R u57 Z3000 57),Z7243,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4468 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5614 u32 32) u96 96) u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2472,Z6630,Z2472,Z2472⟩,⟨(R u128 Z3296 128),Z7448,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3637,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),(R Z5766 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z6917,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3876,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1215,Z5251,Z1215,Z1215⟩,⟨Z2070,Z6074,Z2070,Z2070⟩,⟨(R u128 Z2902 128),Z7089,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z645,(R Z4358 u91 91),Z645,Z645⟩,⟨(R Z1419 u32 32),(R Z5479 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2294 u106 106),Z6362,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3050 u91 91),Z7296,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z882,(R Z4560 u106 106),Z882,Z882⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5631 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6738,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,Z7490,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3430,Z7580,(R u65 Z27 65)⟩,⟨Z938,Z4656,Z938,Z938⟩,⟨(R Z1760 u106 106),(R (R Z5652 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2647,Z6780,Z2647,Z2647⟩⟩,⟨⟨Z251,Z3727,Z251,Z251⟩,⟨Z1120,(R Z5034 u79 79),Z1120,Z1120⟩,⟨Z1957,Z5812,Z1957,Z1957⟩,⟨(R u53 Z2760 53),Z6964,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4112 u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1282 u91 91),(R (R Z5348 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2140,Z6170,Z2140,Z2140⟩,⟨(R u121 Z2937 121),Z7175,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z666 14),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1478,(R Z5549 u106 106),Z1478,Z1478⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6466,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7400,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3505,Z7655,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4700,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z5687,Z1814,Z1814⟩,⟨Z2677,Z6823,Z2677,Z2677⟩⟩,⟨⟨Z306,Z3799,Z306,Z306⟩,⟨Z1151,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1151,Z1151⟩,⟨(R u111 Z2005 111),Z5899,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2810 53),Z7016,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4264 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1325,Z5405,Z1325,Z1325⟩,⟨Z2223,Z6238,Z2223,Z2223⟩,⟨(R u57 Z2953 57),Z7195,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z719,(R (R Z4454 u32 32) u96 96),Z719,Z719⟩,⟨Z1509,(R (R Z5599 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u111 Z2441 111),Z6546,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7428,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3583,Z7782,(R u4 Z157 4)⟩,⟨Z1023,(R (R Z4959 u79 79) u91 91),Z1023,Z1023⟩,⟨(R u68 Z1851 68),Z5727,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2717,Z6902,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z351 4),Z3841,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,(R Z5215 u91 91),Z1179,Z1179⟩,⟨Z2040,Z6010,Z2040,Z2040⟩,⟨Z2859,Z7066,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1349,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1349,Z1349⟩,⟨Z2266,Z6310,Z2266,Z2266⟩,⟨(R u57 Z3010 57),Z7252,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4480,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1564,(R (R Z5619 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u111 Z2487 111),Z6666,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R u128 Z3304 128),Z7455,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3647,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1087,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1087,Z1087⟩,⟨(R u117 Z1909 117),(R Z5775 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z6922,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u96 96),Z5296,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2078,Z6094,Z2078,Z2078⟩,⟨Z2908,Z7119,Z2908,Z2908⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4370 u32 32) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5500 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2332 111),Z6378,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R Z3074 u64 64),Z7300,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z891,(R Z4568 u106 106),Z891,Z891⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5635 u32 32) u96 96),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2581,Z6742,Z2581,Z2581⟩,⟨Z3357,Z7502,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3385,Z7514,(R u1 Z12 1)⟩,⟨Z903,(R Z4584 u106 106),Z903,Z903⟩,⟨(R u65 Z1694 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2601,Z6755,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z207 65),Z3684,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1105,(R (R Z4992 u79 79) u106 106),Z1105,Z1105⟩,⟨Z1919,(R Z5780 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2748 117),Z6933,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3886,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1234 u96 96),(R (R Z5317 u91 91) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2083,Z6122,Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z7128,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4382 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1446 u96 96),(R (R Z5513 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u46 Z2350 46),Z6414,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u128 Z3085 128),Z7311,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,Z7618,(R u65 Z32 65)⟩,⟨Z956,Z4674,Z956,Z956⟩,⟨Z1765,(R Z5664 u106 106),Z1765,Z1765⟩,⟨Z2660,Z6785,Z2660,Z2660⟩⟩,⟨⟨Z277,Z3737,Z277,Z277⟩,⟨Z1125,(R Z5045 u79 79),Z1125,Z1125⟩,⟨(R Z1971 u110 110),Z5838,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2783 117),Z6980,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z514,Z4174,Z514,Z514⟩,⟨Z1302,Z5356,Z1302,Z1302⟩,⟨(R u46 Z2154 46),Z6190,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2942 121),Z7180,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R (R Z4436 u32 32) u96 96),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1487,(R (R Z5587 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6498,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7409,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3545,Z7695,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),Z4720,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5694,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,Z6842,Z2694,Z2694⟩⟩,⟨⟨Z330,Z3823,Z330,Z330⟩,⟨Z1161,(R (R Z5123 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u111 Z2012 111),Z5970,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2822 53),Z7043,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4278,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1331,Z5412,Z1331,Z1331⟩,⟨(R u111 Z2233 111),Z6256,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2974 121),Z7227,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z759 14),(R (R Z4459 u32 32) u96 96),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u14 Z1520 14),(R (R Z5606 u32 32) u96 96),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6578,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨(R u128 (R u111 Z3245 111) 128),Z7437,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3593,Z7825,(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R Z4972 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R Z5755 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z6907,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3861,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1195,(R (R Z5236 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2058,Z6046,Z2058,Z2058⟩,⟨(R u128 Z2890 128),Z7073,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4330 u91 91) u106 106),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1394,(R Z5452 u91 91),Z1394,Z1394⟩,⟨Z2276,Z6322,Z2276,Z2276⟩,⟨(R u57 Z3015 57),Z7263,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4506,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1569,(R (R Z5624 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u128 Z2499 128),Z6721,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7466,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z7525,(R u1 Z18 1)⟩,⟨Z914,Z4608,Z914,Z914⟩,⟨Z1712,(R (R Z5644 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2609,Z6768,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z214 65),Z3691,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1113,(R (R Z5014 u79 79) u106 106),Z1113,Z1113⟩,⟨Z1937,(R Z5787 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z6937,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,(R (R Z4064 u79 79) u91 91),Z436,Z436⟩,⟨(R u57 Z1244 57),(R (R Z5341 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),Z6130,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z7135,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4398,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1470,(R (R Z5517 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u46 Z2354 46),Z6430,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u128 Z3091 128),Z7344,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3491,Z7641,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u91 91),Z4684,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1789,(R Z5669 u106 106),Z1789,Z1789⟩,⟨Z2665,Z6791,Z2665,Z2665⟩⟩,⟨⟨Z289,Z3763,Z289,Z289⟩,⟨Z1129,(R Z5055 u79 79),Z1129,Z1129⟩,⟨(R Z1975 u110 110),Z5845,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2787 117),Z6992,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4202 u32 32) u96 96),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1313,(R Z5374 u106 106),Z1313,Z1313⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨Z2946,Z7188,Z2946,Z2946⟩⟩,⟨⟨Z707,(R (R Z4443 u32 32) u96 96),Z707,Z707⟩,⟨Z1497,(R (R Z5592 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u111 Z2429 111),Z6513,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R Z3180 u64 64),Z7414,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3563,Z7734,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4919 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z5702,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2703,Z6885,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z335 4),Z3829,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1167,Z5131,Z1167,Z1167⟩,⟨Z2022,Z5985,Z2022,Z2022⟩,⟨(R u117 Z2836 117),Z7053,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4298,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1337,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1337,Z1337⟩,⟨Z2243,Z6270,Z2243,Z2243⟩,⟨(R u121 Z2981 121),Z7238,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4464 u32 32) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1544,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1544,Z1544⟩,⟨(R u46 Z2465 46),Z6606,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u128 Z3292 128),Z7444,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3620,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R Z5759 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6911,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1207 u32 32),(R (R Z5240 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2064,Z6062,Z2064,Z2064⟩,⟨(R u128 Z2896 128),Z7080,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4350 u91 91),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1409,(R (R Z5468 u91 91) u106 106),Z1409,Z1409⟩,⟨(R Z2291 u106 106),Z6350,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3036 121),Z7278,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z869,Z4520,Z869,Z869⟩,⟨Z1573,(R (R Z5628 u32 32) u96 96),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6733,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3331,Z7474,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3425,Z7568,(R u65 Z24 65)⟩,⟨Z922,Z4650,Z922,Z922⟩,⟨Z1736,(R (R Z5649 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2623,Z6774,Z2623,Z2623⟩⟩,⟨⟨Z228,Z3722,Z228,Z228⟩,⟨Z1117,(R (R Z5020 u79 79) u106 106),Z1117,Z1117⟩,⟨Z1947,Z5804,Z1947,Z1947⟩,⟨(R u53 Z2756 53),Z6941,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z469,(R Z4076 u79 79),Z469,Z469⟩,⟨(R u121 Z1271 121),(R (R Z5345 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u106 106),Z6146,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),Z7165,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4424 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1474,Z5525,Z1474,Z1474⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6456,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u128 Z3097 128),Z7364,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3500,Z7646,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z4692,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z5678,Z1803,Z1803⟩,⟨Z2669,Z6809,Z2669,Z2669⟩⟩,⟨⟨Z302,Z3780,Z302,Z302⟩,⟨Z1135,(R (R Z5102 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z1998 u47 47),Z5860,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2807 53),Z7004,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4252,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1319,Z5387,Z1319,Z1319⟩,⟨(R u111 Z2220 111),Z6226,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2950 57),Z7192,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z713,(R (R Z4449 u32 32) u96 96),Z713,Z713⟩,⟨(R u14 Z1506 14),(R (R Z5596 u32 32) u96 96),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 Z2435 111),Z6534,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3211,Z7424,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3575,Z7742,(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z4948 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5722,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2714,Z6892,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1176,(R (R Z5195 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2032,Z5998,Z2032,Z2032⟩,⟨(R u117 Z2846 117),Z7059,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4314 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1342,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1342,Z1342⟩,⟨Z2256,Z6298,Z2256,Z2256⟩,⟨(R u57 Z3001 57),Z7246,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4472,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1551 u78 78),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6634,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u128 Z3298 128),Z7451,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3641,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1070,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1070,Z1070⟩,⟨(R u117 Z1903 117),(R Z5772 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z6919,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,Z3877,Z387,Z387⟩,⟨Z1218,Z5263,Z1218,Z1218⟩,⟨Z2073,Z6077,Z2073,Z2073⟩,⟨(R u128 Z2903 128),Z7096,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4362 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1420 u32 32),(R Z5486 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2295,Z6366,Z2295,Z2295⟩,⟨Z3052,Z7297,Z3052,Z3052⟩⟩,⟨⟨Z885,(R Z4562 u106 106),Z885,Z885⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5632 u32 32) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6739,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,Z7496,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7586,(R u65 Z28 65)⟩,⟨Z940,Z4658,Z940,Z940⟩,⟨Z1761,Z5655,Z1761,Z1761⟩,⟨Z2648,Z6781,Z2648,Z2648⟩⟩,⟨⟨Z264,Z3729,Z264,Z264⟩,⟨Z1121,(R Z5040 u79 79),Z1121,Z1121⟩,⟨Z1962,Z5821,Z1962,Z1962⟩,⟨(R u53 Z2762 53),Z6965,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4116 u79 79),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1288,(R (R Z5349 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2145,Z6174,Z2145,Z2145⟩,⟨(R u121 Z2938 121),Z7176,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1479,Z5557,Z1479,Z1479⟩,⟨(R u46 Z2362 46),Z6470,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7401,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z7673,Z88⟩,⟨(R u4 Z984 4),Z4702,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z5688,Z1815,Z1815⟩,⟨Z2690,Z6830,Z2690,Z2690⟩⟩,⟨⟨Z317,Z3800,Z317,Z317⟩,⟨Z1156,(R (R Z5118 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2007,Z5954,Z2007,Z2007⟩,⟨(R u53 Z2817 53),Z7022,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4270,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1326,Z5407,Z1326,Z1326⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨(R u57 Z2954 57),Z7196,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z722,(R (R Z4455 u32 32) u96 96),Z722,Z722⟩,⟨(R u14 Z1510 14),(R (R Z5601 u32 32) u96 96),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u111 Z2444 111),Z6550,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7429,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3585,Z7803,(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),(R (R Z4961 u79 79) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z5730,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2718,Z6903,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z352 4),Z3854,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,(R Z5220 u91 91),Z1180,Z1180⟩,⟨Z2044,Z6022,Z2044,Z2044⟩,⟨Z2878,Z7068,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1358,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1358,Z1358⟩,⟨Z2267,Z6312,Z2267,Z2267⟩,⟨(R u57 Z3011 57),Z7257,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4484,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1565,(R (R Z5620 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u128 (R u111 Z2488 111) 128),Z6682,(R u128 (R u111 Z2488 111) 128),(R u128 (R u111 Z2488 111) 128)⟩,⟨(R u128 Z3307 128),Z7456,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3649,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1911 117),(R Z5776 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2743 117),Z6923,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3882,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1230 u96 96),Z5297,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2079,Z6102,Z2079,Z2079⟩,⟨(R u57 Z2914 57),Z7120,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4372 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5501 u91 91),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u111 Z2334 111),Z6382,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R Z3075 u64 64),Z7301,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z895,(R Z4572 u106 106),Z895,Z895⟩,⟨(R u1 Z1663 1),(R (R Z5636 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z6746,Z2582,Z2582⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3412,Z7516,(R u1 Z13 1)⟩,⟨Z908,(R Z4586 u106 106),Z908,Z908⟩,⟨(R u65 Z1698 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6758,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z208 65),Z3686,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1107,(R Z4995 u79 79),Z1107,Z1107⟩,⟨Z1924,(R Z5782 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2749 117),Z6934,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3915 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5322 u91 91),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z6125,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),Z7129,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4384 u106 106),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1447,(R (R Z5514 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u46 Z2351 46),Z6418,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3087,Z7323,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,Z7633,(R u65 Z33 65)⟩,⟨(R Z964 u91 91),Z4676,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1782,(R Z5665 u106 106),Z1782,Z1782⟩,⟨Z2661,Z6786,Z2661,Z2661⟩⟩,⟨⟨(R Z279 u78 78),Z3741,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1126,(R Z5048 u79 79),Z1126,Z1126⟩,⟨(R Z1972 u110 110),Z5839,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2784 117),Z6982,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z515,(R Z4194 u91 91),Z515,Z515⟩,⟨Z1305,Z5361,Z1305,Z1305⟩,⟨Z2160,Z6194,Z2160,Z2160⟩,⟨(R u121 Z2943 121),Z7181,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R Z4438 u32 32) u96 96),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1490,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1490,Z1490⟩,⟨(R u46 (R u14 Z2367 14) 46),Z6501,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7411,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,Z7700,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),Z4722,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5695,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2697,Z6846,Z2697,Z2697⟩⟩,⟨⟨(R Z332 u79 79),Z3826,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1163,(R (R Z5124 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u111 Z2014 111),Z5974,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2833 117),Z7044,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4282,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1334,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1334,Z1334⟩,⟨(R u111 Z2234 111),Z6258,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2976 121),Z7228,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z760 14),(R (R Z4461 u32 32) u96 96),(R u14 Z760 14),(R u14 Z760 14)⟩,⟨Z1531,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1531,Z1531⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6581,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R u128 Z3246 128),Z7438,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3594,Z7835,(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),(R Z4975 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z5756 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),Z6908,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3864,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1198,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1198,Z1198⟩,⟨Z2059,Z6050,Z2059,Z2059⟩,⟨(R u128 Z2893 128),Z7075,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4332 u91 91) u106 106),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1396,(R (R Z5465 u91 91) u106 106),Z1396,Z1396⟩,⟨Z2278,Z6326,Z2278,Z2278⟩,⟨(R u121 Z3026 121),Z7266,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4508,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1570,(R (R Z5625 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u128 Z2500 128),Z6722,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨(R u128 (R Z3316 u96 96) 128),Z7468,(R u128 (R Z3316 u96 96) 128),(R u128 (R Z3316 u96 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z7529,(R u65 Z20 65)⟩,⟨Z915,Z4613,Z915,Z915⟩,⟨Z1729,(R (R Z5646 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2610,Z6769,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z218 65),Z3696,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1114,(R (R Z5015 u79 79) u106 106),Z1114,Z1114⟩,⟨(R u46 Z1939 46),(R Z5788 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2753,Z6938,Z2753,Z2753⟩⟩,⟨⟨Z440,(R Z4068 u79 79),Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6134,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z7146,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4406,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1471,(R (R Z5518 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6442,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨Z3093,Z7353,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3493,Z7643,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),Z4686,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1790,(R Z5670 u106 106),Z1790,Z1790⟩,⟨Z2666,Z6794,Z2666,Z2666⟩⟩,⟨⟨Z290,Z3775,Z290,Z290⟩,⟨Z1130,(R (R Z5075 u32 32) u96 96),Z1130,Z1130⟩,⟨(R Z1976 u110 110),Z5852,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2788 117),Z6995,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4203 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1315,(R Z5376 u106 106),Z1315,Z1315⟩,⟨(R Z2210 u47 47),Z6206,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2947 57),Z7189,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z708,(R (R Z4444 u32 32) u96 96),Z708,Z708⟩,⟨Z1498,(R (R Z5593 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u111 Z2430 111),Z6514,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u128 Z3197 128),Z7417,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3566,Z7735,(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5705,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,Z6886,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1169,Z5136,Z1169,Z1169⟩,⟨(R u111 Z2023 111),Z5986,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2843 117),Z7056,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4306,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1338,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1338,Z1338⟩,⟨Z2245,Z6274,Z2245,Z2245⟩,⟨(R Z2998 u106 106),Z7239,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4465 u32 32) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5612 u32 32) u96 96) u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2467 46),Z6610,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u128 Z3293 128),Z7446,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),(R Z5761 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z6912,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),(R (R Z5245 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2066,Z6066,Z2066,Z2066⟩,⟨(R u128 Z2899 128),Z7084,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z615,(R Z4354 u91 91),Z615,Z615⟩,⟨(R Z1415 u32 32),(R (R Z5471 u91 91) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2292 u106 106),Z6354,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3037 121),Z7294,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z873,Z4548,Z873,Z873⟩,⟨Z1594,(R (R Z5629 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6736,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,Z7477,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z7576,(R u65 Z25 65)⟩,⟨Z926,Z4652,Z926,Z926⟩,⟨Z1738,(R (R Z5650 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2635,Z6777,Z2635,Z2635⟩⟩,⟨⟨(R u14 Z243 14),Z3725,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1118,(R Z5026 u79 79),Z1118,Z1118⟩,⟨Z1951,Z5805,Z1951,Z1951⟩,⟨(R u53 Z2757 53),Z6944,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4080 u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z5346 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2137 46),Z6150,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2934 121),Z7173,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4426 u32 32) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1475,Z5534,Z1475,Z1475⟩,⟨(R u46 Z2359 46),Z6458,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3098,Z7365,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3501,Z7647,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z4694,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z5680,Z1808,Z1808⟩,⟨Z2670,Z6819,Z2670,Z2670⟩⟩,⟨⟨Z303,Z3789,Z303,Z303⟩,⟨Z1137,(R (R Z5115 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2000,Z5865,Z2000,Z2000⟩,⟨(R u53 Z2808 53),Z7007,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,(R Z4254 u91 91),Z546,Z546⟩,⟨Z1320,Z5399,Z1320,Z1320⟩,⟨(R u111 Z2221 111),Z6234,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2951 57),Z7193,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z716,(R (R Z4450 u32 32) u96 96),Z716,Z716⟩,⟨Z1507,(R (R Z5597 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u111 Z2438 111),Z6538,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7425,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3577,Z7743,(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z5725,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,Z6895,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z346 4),Z3839,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1177,Z1177⟩,⟨Z2033,Z6002,Z2033,Z2033⟩,⟨(R u117 Z2847 117),Z7061,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4316 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1346,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1346,Z1346⟩,⟨Z2258,Z6302,Z2258,Z2258⟩,⟨(R u57 Z3002 57),Z7248,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4474 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5616 u32 32) u96 96) u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2485 111),Z6646,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R u128 Z3301 128),Z7453,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3642,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1905 117),(R Z5773 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z6920,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,Z5266,Z1221,Z1221⟩,⟨Z2076,Z6078,Z2076,Z2076⟩,⟨Z2904,Z7108,Z2904,Z2904⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4364 u91 91),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1435,(R Z5493 u91 91),Z1435,Z1435⟩,⟨Z2313,Z6370,Z2313,Z2313⟩,⟨Z3072,Z7298,Z3072,Z3072⟩⟩,⟨⟨Z887,(R Z4564 u106 106),Z887,Z887⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5633 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,⟨Z3353,Z7499,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3462,Z7588,(R u65 Z29 65)⟩,⟨Z941,Z4662,Z941,Z941⟩,⟨(R Z1762 u106 106),Z5657,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,Z6782,Z2649,Z2649⟩⟩,⟨⟨Z270,Z3730,Z270,Z270⟩,⟨Z1122,(R Z5041 u79 79),Z1122,Z1122⟩,⟨Z1963,Z5830,Z1963,Z1963⟩,⟨(R u117 Z2780 117),Z6972,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4138 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1290,(R (R Z5350 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u46 Z2147 46),Z6178,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2939 121),Z7177,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1481,Z5559,Z1481,Z1481⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6474,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7402,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3527,Z7688,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4704,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z5691,Z1816,Z1816⟩,⟨Z2691,Z6831,Z2691,Z2691⟩⟩,⟨⟨Z323,Z3801,Z323,Z323⟩,⟨Z1157,(R (R Z5119 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u111 Z2008 111),Z5958,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2819 53),Z7037,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4272,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1328,Z5408,Z1328,Z1328⟩,⟨(R u111 Z2226 111),Z6246,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2955 57),Z7197,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4456 u32 32) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u14 Z1517 14),(R (R Z5603 u32 32) u96 96),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u111 Z2448 111),Z6562,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R Z3237 u47 47),Z7432,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3586,Z7806,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R (R Z4964 u79 79) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),Z5732,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),Z6904,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3858,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,(R (R Z5222 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2052,Z6034,Z2052,Z2052⟩,⟨(R Z2880 u64 64),Z7070,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4322 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1363,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1363,Z1363⟩,⟨Z2268,Z6314,Z2268,Z2268⟩,⟨(R u57 Z3012 57),Z7258,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4486,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,(R (R Z5621 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u111 Z2489 111),Z6713,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7459,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3651,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1093,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1093,Z1093⟩,⟨(R u117 Z1913 117),(R Z5777 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z6924,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3883,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1231,Z5312,Z1231,Z1231⟩,⟨Z2080,Z6106,Z2080,Z2080⟩,⟨(R u57 Z2916 57),Z7122,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4374,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5508 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u111 Z2336 111),Z6394,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3076,Z7302,Z3076,Z3076⟩⟩,⟨⟨Z897,(R Z4574 u106 106),Z897,Z897⟩,⟨(R u1 Z1668 1),(R (R Z5637 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2585,Z6749,Z2585,Z2585⟩,⟨Z3373,Z7504,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32075 ok32075)
