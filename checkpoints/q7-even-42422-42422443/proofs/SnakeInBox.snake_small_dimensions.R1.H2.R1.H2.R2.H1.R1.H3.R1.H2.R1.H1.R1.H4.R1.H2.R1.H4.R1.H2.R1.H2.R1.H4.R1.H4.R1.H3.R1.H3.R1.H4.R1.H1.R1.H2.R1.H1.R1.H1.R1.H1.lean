import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s42072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 211114689232960) (lf 990893079735795768) (lf 90117)) (node (lf 810740302977712260) (lf 105562176487470) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13624729795) (lf 138546787041324) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 125358956118106) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1646737) (lf 3326247) (lf 1130524466708447312) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 139647037456438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5167996995) (lf 17046683694) (lf 5167996995) (lf 5167996995)) (node (lf 16712016101) (lf 1022407284896333838) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812127763) (lf 3473751) (lf 8191201127926667378710) (lf 1812127763)) (node (lf 93696104730989123407855654) (lf 117656804573268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609439662223) (lf 126450682986550) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906709713) (lf 1022425977131155478) (lf 15906709713) (lf 15906709713))) (node (node (lf 14832378005) (lf 3359103) (lf 8117450189224807006246) (lf 14832378005)) (node (lf 16980091061) (lf 112160789856300) (lf 16980091061) (lf 16980091061)) (node (lf 135804250415255) (lf 125357211287616) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1130511269615927332) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335431) (lf 3227913) (lf 936852083230507068) (lf 1335431)) (node (lf 126455112851590) (lf 138547391594542) (lf 126455112851590) (lf 126455112851590)) (node (lf 8412634141899923931268) (lf 13825065004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 139654889193596) (lf 1876195) (lf 1876195))) (node (node (lf 11476787339) (lf 3473717) (lf 7010402336126691033100) (lf 11476787339)) (node (lf 1466419) (lf 1135009369605242938) (lf 1466419) (lf 1466419)) (node (lf 51132458688581) (lf 9371783757939645825076) (lf 51132458688581) (lf 51132458688581)) (node (lf 811083) (lf 1130517865209397262) (lf 811083) (lf 811083))) (node (node (lf 10268876947) (lf 3342687) (lf 6936768493214165762080) (lf 10268876947)) (node (lf 136902151184565) (lf 14362402902) (lf 136902151184565) (lf 136902151184565)) (node (lf 14027448521) (lf 1144052852273938486) (lf 14027448521) (lf 14027448521)) (node (lf 1007667) (lf 101161713991706) (lf 1007667) (lf 1007667))) (node (node (lf 122606352326807) (lf 98966650806324) (lf 7969849224932702535736) (lf 122606352326807)) (node (lf 140200551866527) (lf 1294390) (lf 140200551866527) (lf 140200551866527)) (node (lf 12691900403601495359512) (lf 125358016593996) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775456473) (lf 1130506871703568422) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1351813) (lf 3195157) (lf 1022425979815510078) (lf 1351813)) (node (lf 15637749927) (lf 12080685108) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 1144040757645852716) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 1130491476795719692) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9961593105863934074886) (lf 3350935) (lf 7010591488410552565774) (lf 9961593105863934074886)) (node (lf 33538661720085) (lf 1026926277083037760) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510062301381) (lf 119858847760436) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 846758100450377748) (lf 2056363) (lf 2056363))) (node (node (lf 963857191877664902) (lf 3260777) (lf 7010510435711887654948) (lf 963857191877664902)) (node (lf 94905178124558541550665754) (lf 15436128358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133264076883) (lf 119859250413626) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056371) (lf 1022413883174158368) (lf 2056371) (lf 2056371))) (node (node (lf 158331889188880) (lf 98965106622508) (lf 7305793463174249873470) (lf 158331889188880)) (node (lf 35738222010417) (lf 1026932875830526028) (lf 35738222010417) (lf 35738222010417)) (node (lf 104576584825608357357961242) (lf 126457662455886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007707) (lf 846773493613166640) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598033) (lf 3244321) (lf 1022438074846249028) (lf 598033)) (node (lf 24741897609229) (lf 113258757996598) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973352521) (lf 12482723886) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 1022431474018287628) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 3457357) (lf 6936723450620822208532) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 1035940073541779532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535523139655) (lf 864793387331960886) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 124804636295190) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 3539315) (lf 7010555472807673069606) (lf 14563877015)) (node (lf 33539064504365) (lf 1135032459483644004) (lf 33539064504365) (lf 33539064504365)) (node (lf 48934106587159) (lf 9298077853035035983936) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 1022435873407041568) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013838499) (lf 1105964) (lf 8191345275000580702288) (lf 12013838499)) (node (lf 106115557171377) (lf 1035953269224816740) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832853197) (lf 17046683732) (lf 14832853197) (lf 14832853197)) (node (lf 9335178535360133824700) (lf 1130525564072607792) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 1022439173552586808) (lf 155659)) (node (lf 1026919682362613892) (lf 8926167086) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1613893) (lf 1026922976333217836) (lf 1613893) (lf 1613893)) (node (lf 140202699514015) (lf 139652607492186) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 7379454317793767374980) (lf 3457325) (lf 990910671921840216) (lf 7379454317793767374980)) (node (lf 1450033) (lf 927843786880041018) (lf 1450033) (lf 1450033)) (node (lf 6107521035) (lf 1144052852273938478) (lf 6107521035) (lf 6107521035)) (node (lf 136904835899561) (lf 1130500273023090702) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161191059) (lf 3227993) (lf 747687700647411738) (lf 14161191059)) (node (lf 35737953558581) (lf 1089620) (lf 35737953558581) (lf 35737953558581)) (node (lf 8781650092566125297806) (lf 14630469686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130857723298000) (lf 1022435872735952918) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12684796045) (lf 3473791) (lf 7010609521500759752752) (lf 12684796045)) (node (lf 35738356244527) (lf 112160789856302) (lf 35738356244527) (lf 35738356244527)) (node (lf 135804116066455) (lf 139650862661696) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 1130517866685792292) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597579) (lf 3178765) (lf 1022435875286089788) (lf 1597579)) (node (lf 3288670247) (lf 98964972421172) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 139646433132588) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9372081021903331885156) (lf 1876069) (lf 1876069))) (node (node (lf 42334217674763) (lf 3473719) (lf 8191093036038052151308) (lf 42334217674763)) (node (lf 3691405347) (lf 918839886025949248) (lf 3691405347) (lf 3691405347)) (node (lf 44535388872717) (lf 9298023803242437673012) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 1130524462279262222) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 3424613) (lf 7969822190140798730272) (lf 1237015)) (node (lf 136902151184537) (lf 1144031962157006934) (lf 136902151184537) (lf 136902151184537)) (node (lf 941365585509941392) (lf 8043645209526441345082) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 111830139851395718072385586) (lf 124807723647002) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014031999119) (lf 10604306516) (lf 8117540271112959230008) (lf 105014031999119)) (node (lf 1144019871287689374) (lf 981886983952089146) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 136354006221000) (lf 139651667968076) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905641238713) (lf 1022425978204897318) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 319495) (lf 3162391) (lf 1022435875420307518) (lf 319495)) (node (lf 12416589993) (lf 1026919680147488820) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 12080021550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 1130500272888872972) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927820697673220230) (lf 3195205) (lf 8191201123528620867598) (lf 927820697673220230)) (node (lf 93091568025196665124454420) (lf 1116998269764829248) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510062301325) (lf 126455917625396) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501029) (lf 1130507970007253012) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797335) (lf 3391851) (lf 6936804524210208047140) (lf 2214797335)) (node (lf 105016045559987) (lf 16912449541) (lf 105016045559987) (lf 105016045559987)) (node (lf 51132995624981) (lf 136351925076026) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056518695862450) (lf 1130504672277626912) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1297071879269580816) (lf 105562042269740) (lf 8117459209618201296958) (lf 1297071879269580816)) (node (lf 4362575921) (lf 13825720398) (lf 4362575921) (lf 4362575921)) (node (lf 122610379350219) (lf 8486529207877977800782) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056411) (lf 1130507971886301232) (lf 2056411) (lf 2056411)))) (node (node (node (lf 79791760605869320014184452) (lf 3359011) (lf 1044959921273897028) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 1089590) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 12885426222) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738601) (lf 1022438071088152588) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14026940559) (lf 3211601) (lf 7010609506107596963860) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 1144026464464650316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 61029271347279) (lf 1144016568389681206) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523735119) (lf 1022408384944848918) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416458905) (lf 3424633) (lf 8117396146029278461990) (lf 12416458905)) (node (lf 68723839311925) (lf 1117019160485757030) (lf 68723839311925) (lf 68723839311925)) (node (lf 48934106488855) (lf 8043708263219759530048) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 1130524463487221792) (lf 16980549813) (lf 16980549813))) (node (node (lf 8338730055520019054755) (lf 126452897726508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194305118384) (lf 102258474074156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826911) (lf 1144040757645852756) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1130506872911527992) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 1022421581634715708) (lf 548883)) (node (lf 56628540203047) (lf 119855693643822) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 105558753935404) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144036915530023070) (lf 136354743648356) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 2885787659) (lf 3440943) (lf 1044953867785887832) (lf 2885787659)) (node (lf 35737416605737) (lf 12483338298) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758980235) (lf 1035926877187260468) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 1022420479036063758) (lf 893027) (lf 893027))) (node (node (lf 1220629) (lf 3359067) (lf 999902477677985818) (lf 1220629)) (node (lf 35737953542169) (lf 125353386082388) (lf 35737953542169) (lf 35737953542169)) (node (lf 44535523155985) (lf 16643981366) (lf 44535523155985) (lf 44535523155985)) (node (lf 130857454665904) (lf 1022439171270885398) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 103364831641740) (lf 3277185) (lf 7010609525898806263864) (lf 103364831641740)) (node (lf 69823350956079) (lf 136350046027822) (lf 69823350956079) (lf 69823350956079)) (node (lf 9076770979996205891734) (lf 9371981922920320254016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147497) (lf 1130525563267301412) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 999902478013808700) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 864790093427638324) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 1144034160575987756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 138001326563388) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 7969822179145682452492) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 105562042433600) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 113261777895476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941675) (lf 1022399588717477908) (lf 1941675) (lf 1941675))) (node (node (lf 10256777044238889312262) (lf 3359079) (lf 8117414157129253093408) (lf 10256777044238889312262)) (node (lf 1116994424494424216) (lf 1035947770123173978) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 5704933395) (lf 9371810782835944980538) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 138003205521434) (lf 2007251) (lf 2007251))) (node (node (lf 855771900802154638) (lf 126454441484390) (lf 8117423179721670639676) (lf 855771900802154638)) (node (lf 35738356260897) (lf 918839887703670848) (lf 35738356260897) (lf 35738356260897)) (node (lf 1117012018962432152) (lf 9372062994310682837068) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933496) (lf 1022435873809694758) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1368199) (lf 3293463) (lf 1022439173955239998) (lf 1368199)) (node (lf 3154485291) (lf 1135006071204577332) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 105557411676206) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 846753702403866636) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731791) (lf 3342661) (lf 8117459183229922230286) (lf 2214731791)) (node (lf 103915996995749) (lf 1144019867529101376) (lf 103915996995749) (lf 103915996995749)) (node (lf 130306960629901) (lf 8486529193584326639668) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389500973) (lf 1130512368053829652) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410069) (lf 3539307) (lf 7231970443788607258660) (lf 3825410069)) (node (lf 1126004373065261234) (lf 17046683653) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 48933972254741) (lf 9298185936127558189114) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131093) (lf 1022421579755667488) (lf 8121131093) (lf 8121131093))) (node (node (lf 106113677910169) (lf 113258623778860) (lf 8191291221909447508030) (lf 106113677910169)) (node (lf 4362543137) (lf 138549069316180) (lf 4362543137) (lf 4362543137)) (node (lf 1126020867820241098) (lf 1026938369496236116) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8389501021) (lf 1130512369932877872) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1384583) (lf 3227941) (lf 1130522267014070342) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 125353386082358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270277) (lf 13825065006) (lf 14564270277) (lf 14564270277)) (node (lf 13282196222757233557544) (lf 1044959917515800588) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11879587985) (lf 3342673) (lf 6936714444521079078934) (lf 11879587985)) (node (lf 34638441930791) (lf 963883579015348302) (lf 34638441930791) (lf 34638441930791)) (node (lf 100949364644899552838074382) (lf 1135012667535654966) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2089199) (lf 1022418280549646358) (lf 2089199) (lf 2089199))) (node (node (lf 50031738707987) (lf 3219847) (lf 7305757421183091310630) (lf 50031738707987)) (node (lf 12953559227) (lf 1144040758250029158) (lf 12953559227) (lf 12953559227)) (node (lf 103367511432038389123694614) (lf 12885590080) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 1022408385884373028) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528357437477) (lf 139646903238700) (lf 55528357437477) (lf 55528357437477)) (node (lf 869298094524989600) (lf 837768490630152236) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 69825364418639) (lf 9298140915524447191126) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555360443678910) (lf 1022424879901212728) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1130511271226540092) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 125353386082350) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681115941660810297348) (lf 1144019866924613676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 138553901154406) (lf 827491) (lf 827491))) (node (node (lf 5033385995) (lf 3260721) (lf 1130525567025397852) (lf 5033385995)) (node (lf 11215908654132547092496) (lf 1026922978682372154) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14698504387) (lf 837768492375031860) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 1130511268139532302) (lf 909411) (lf 909411))) (node (node (lf 10182981044251920580612) (lf 3490139) (lf 7010501426313609642016) (lf 10182981044251920580612)) (node (lf 94300641405253634983526424) (lf 138547391594580) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1513254010252492816) (lf 1117018059967332406) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 958515) (lf 137999446966298) (lf 958515) (lf 958515))) (node (node (lf 120958896734348) (lf 136348368306183) (lf 8191201146618365050936) (lf 120958896734348)) (node (lf 69823216672815) (lf 1135006072748081204) (lf 69823216672815) (lf 69823216672815)) (node (lf 66526426882133) (lf 963882476215369804) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032761) (lf 1022418281623388198) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 303109) (lf 3260687) (lf 1130531062436134972) (lf 303109)) (node (lf 7046897705) (lf 98961684070407) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768159698950) (lf 16912449580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497435301) (lf 1022398488668962828) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1171471) (lf 3440955) (lf 8560145011103226118156) (lf 1171471)) (node (lf 1482805) (lf 12885426181) (lf 1482805) (lf 1482805)) (node (lf 121510062301387) (lf 12080283700) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 1022408384810631188) (lf 1958059) (lf 1958059))) (node (node (lf 118208171532435) (lf 3539303) (lf 8191210140623480274976) (lf 118208171532435)) (node (lf 34638710399003) (lf 15301910628) (lf 34638710399003) (lf 34638710399003)) (node (lf 14430134419) (lf 113262180548666) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 1022407286104293408) (lf 2023635) (lf 2023635))) (node (node (lf 8191210140627843072142) (lf 139648581034110) (lf 8191291220809935880252) (lf 8191210140627843072142)) (node (lf 4362592313) (lf 1135012669817847872) (lf 4362592313) (lf 4362592313)) (node (lf 52233044189211) (lf 9298122896727891165262) (lf 52233044189211) (lf 52233044189211)) (node (lf 1121530463204868280) (lf 1022439172344627238) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 204805) (lf 3244315) (lf 1022431477776384068) (lf 204805)) (node (lf 12550758563) (lf 102263641554998) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 126450682740782) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 1022424876948422668) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3260743) (lf 7010483405318030360596) (lf 3288473613)) (node (lf 103916265447573) (lf 13691297868) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898132620) (lf 9298194940028278063156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 1022438071625023508) (lf 1941709) (lf 1941709))) (node (node (lf 5973155865) (lf 3391859) (lf 7231979450987862016036) (lf 5973155865)) (node (lf 1548349) (lf 1035953267547095140) (lf 1548349) (lf 1548349)) (node (lf 102762974726248130400632852) (lf 9372080998813587701818) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566517) (lf 1022425977802244128) (lf 8389566517) (lf 8389566517))) (node (node (lf 2617548835) (lf 119855827861548) (lf 8117459212916736180292) (lf 2617548835)) (node (lf 106115691421857) (lf 15436333158) (lf 106115691421857) (lf 106115691421857)) (node (lf 68725718605909) (lf 15301640276) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054703836) (lf 1130522265537675312) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384581) (lf 3211559) (lf 1044959921408114758) (lf 1384581)) (node (lf 26941189316623) (lf 136348502523958) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638143177) (lf 15301640238) (lf 15638143177) (lf 15638143177)) (node (lf 15638257865) (lf 1130485979371716622) (lf 15638257865) (lf 15638257865))) (node (node (lf 1543675923) (lf 3490133) (lf 7674674279463350894614) (lf 1543675923)) (node (lf 34638307680279) (lf 13825531982) (lf 34638307680279) (lf 34638307680279)) (node (lf 131405666967751) (lf 1144026463994478646) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 1130506870629826582) (lf 17114718415) (lf 17114718415))) (node (node (lf 1270064576834265106) (lf 3441021) (lf 7305766428382346068006) (lf 1270064576834265106)) (node (lf 16980091067) (lf 1144050653854679160) (lf 16980091067) (lf 16980091067)) (node (lf 122610110881991) (lf 8043744292016778559552) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 1130506871569350692) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414891845003001860) (lf 8925921326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97322144410151951708749891) (lf 1035926877187244076) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612375) (lf 138552827412566) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523849849) (lf 1022431476971077688) (lf 8523849849) (lf 8523849849)))))) (node (node (node (node (node (lf 90119) (lf 211114555015232) (lf 1022438074040942648) (lf 90119)) (node (lf 1026913085091496068) (lf 112159112134702) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14161600707) (lf 139646432886828) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 126458467762266) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1384601) (lf 3375405) (lf 1022439175163199568) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 864793391962521658) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107537483) (lf 1144039658134208558) (lf 6107537483) (lf 6107537483)) (node (lf 15638241481) (lf 1022408384407977998) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570256915) (lf 3490135) (lf 7674701301061115166742) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 119855693643860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8781650092566125297862) (lf 14362001462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709681) (lf 1130512368188047382) (lf 15906709681) (lf 15906709681))) (node (node (lf 12684894349) (lf 3383707) (lf 8191345251910836518950) (lf 12684894349)) (node (lf 1135012671898730676) (lf 119857371365420) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 118211661586583) (lf 126456722931776) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 1022425978070679588) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597575) (lf 3260681) (lf 1022431477239513148) (lf 1597575)) (node (lf 126455045701766) (lf 138547525812270) (lf 126455045701766) (lf 126455045701766)) (node (lf 1026930679425286276) (lf 1135020364117164076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 9150621013826612281444) (lf 1892579) (lf 1892579))) (node (node (lf 13624270987) (lf 3522869) (lf 7231790286609372577804) (lf 13624270987)) (node (lf 3691421747) (lf 1135009369739460666) (lf 3691421747) (lf 3691421747)) (node (lf 42336231399437) (lf 864790090139303988) (lf 42336231399437) (lf 42336231399437)) (node (lf 811051) (lf 1022435872199081998) (lf 811051) (lf 811051))) (node (node (lf 12147925139) (lf 3514795) (lf 8191147090228696973344) (lf 12147925139)) (node (lf 136901614280873) (lf 1035945571099918422) (lf 136901614280873) (lf 136901614280873)) (node (lf 14027448465) (lf 7527136375461634375738) (lf 14027448465) (lf 14027448465)) (node (lf 811091) (lf 103360737280026) (lf 811091) (lf 811091))) (node (node (lf 105014166282383) (lf 10604290102) (lf 8117423177522647384120) (lf 105014166282383)) (node (lf 105565935583390) (lf 125354929586230) (lf 105565935583390) (lf 105565935583390)) (node (lf 12691900403601361141784) (lf 126457528238156) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 136905775456441) (lf 1022421580158320678) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1613957) (lf 3277077) (lf 1022431477373730878) (lf 1613957)) (node (lf 11879653541) (lf 12080021511) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 1135043453861691436) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1022407284762116108) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 113810124972175) (lf 3547567) (lf 7969822180245194080270) (lf 113810124972175)) (node (lf 93089501971846011145191444) (lf 1026926277217255488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306155323589) (lf 9298140896832749518900) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 1022420479438716948) (lf 1663147) (lf 1663147))) (node (node (lf 963857191810515078) (lf 3309929) (lf 7231871364596804927524) (lf 963857191810515078)) (node (lf 94905178124558541550600218) (lf 15436144742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48933972369477) (lf 9298140900131284402234) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 1130500274231050272) (lf 1859795) (lf 1859795))) (node (node (lf 158333969637400) (lf 8925921324) (lf 7969876249829001691198) (lf 158333969637400)) (node (lf 35738222010401) (lf 1035940075085283404) (lf 35738222010401) (lf 35738222010401)) (node (lf 104576584825608357357895706) (lf 136353267253326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007675) (lf 1022420481317765168) (lf 1007675) (lf 1007675)))) (node (node (node (lf 335897) (lf 3277089) (lf 1130524465903140932) (lf 335897)) (node (lf 33538393350181) (lf 8926167094) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047094345) (lf 1135009369000722478) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1130517865075179532) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731956877) (lf 3490125) (lf 7010510426915794632724) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 1135019265209892940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232238784583) (lf 963872580610506806) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 1022405086409916438) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 3252619) (lf 7010591501604692099110) (lf 10805780629)) (node (lf 68723570860085) (lf 1144039658604183652) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232775721031) (lf 9371864829330008408128) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 1130522264463933472) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476983971) (lf 125353251864620) (lf 8560289170271767347292) (lf 11476983971)) (node (lf 106115557105825) (lf 1135032461027147876) (lf 106115557105825) (lf 106115557105825)) (node (lf 16980353243) (lf 1117018059967332436) (lf 16980353243) (lf 16980353243)) (node (lf 2089087) (lf 1044959919931719728) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286731) (lf 3260675) (lf 1130525564609478712) (lf 286731)) (node (lf 1368103) (lf 9060384814) (lf 1368103) (lf 1368103)) (node (lf 55530505150531) (lf 1135009369000722476) (lf 55530505150531) (lf 55530505150531)) (node (lf 1144036915530088654) (lf 8486529214475047567450) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1138699) (lf 3522861) (lf 1022438076188426328) (lf 1138699)) (node (lf 26941189365801) (lf 102263507550266) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893214411) (lf 98961684086836) (lf 13893214411) (lf 13893214411)) (node (lf 16712016073) (lf 1022418280012775438) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013723795) (lf 3277145) (lf 972878680487821338) (lf 12013723795)) (node (lf 31339772813353) (lf 688135) (lf 31339772813353) (lf 31339772813353)) (node (lf 8781650092566125265038) (lf 1035947767908483126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130857723297968) (lf 1130522263792844822) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14832279693) (lf 3506559) (lf 7969840213335401267248) (lf 14832279693)) (node (lf 69823350956091) (lf 10603888686) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076798002144061571270) (lf 9298185939426093072448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 1022435873675477028) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1130522266342981692) (lf 1335443)) (node (lf 3825541159) (lf 98965106638900) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 14362001452) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 9372063008604333998182) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42334217707533) (lf 3522871) (lf 6936723446222775697420) (lf 42334217707533)) (node (lf 3691405331) (lf 918839886160166976) (lf 3691405331) (lf 3691405331)) (node (lf 51132727140365) (lf 9371810779537410097204) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941731) (lf 1022439170734014478) (lf 1941731) (lf 1941731))) (node (node (lf 10256632912558071889926) (lf 3457381) (lf 8117396142730743578656) (lf 10256632912558071889926)) (node (lf 864792845361676440) (lf 14630838362) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728595) (lf 105565599039546) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 124807857881114) (lf 2023669) (lf 2023669))) (node (node (lf 122606218043535) (lf 1294471) (lf 7231979464182001549372) (lf 122606218043535)) (node (lf 139650863194270) (lf 12483543098) (lf 139650863194270) (lf 139650863194270)) (node (lf 119311374549144) (lf 9298185946023162839116) (lf 119311374549144) (lf 119311374549144)) (node (lf 136905641107641) (lf 1130512369261789222) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 581639) (lf 3211543) (lf 1130522266477199422) (lf 581639)) (node (lf 15637815465) (lf 1035926879268028468) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 1026919677798285358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 828739303894351884) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927828394321764486) (lf 3227973) (lf 8191210130727875624974) (lf 927828394321764486)) (node (lf 103916265447603) (lf 1135012668140126272) (lf 103916265447603) (lf 103916265447603)) (node (lf 130306155323533) (lf 136351522422836) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 1022424877485293588) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 3441003) (lf 7010591500505180471332) (lf 3825410071)) (node (lf 105016045559979) (lf 16912523388) (lf 105016045559979) (lf 105016045559979)) (node (lf 46734814781461) (lf 138550948364346) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 846764697520144416) (lf 2007157) (lf 2007157))) (node (node (lf 10805829785) (lf 105562176487468) (lf 8191246185913173721150) (lf 10805829785)) (node (lf 4362575905) (lf 119857371365460) (lf 4362575905) (lf 4362575905)) (node (lf 9224371956933029675210) (lf 9372081009808703979598) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056379) (lf 1022424879364341808) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1106053) (lf 3424547) (lf 1022431477910601798) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 442375) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270279) (lf 1135012667535654958) (lf 14564270279) (lf 14564270279)) (node (lf 13282128667113555558440) (lf 1130524462145044492) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10805715085) (lf 3244369) (lf 8191210134026410508308) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 1144026463994478599) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232238784527) (lf 105558753935414) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 1130494776001740822) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 3449251) (lf 8560118003799113007142) (lf 14563942553)) (node (lf 68723839311917) (lf 1135033558861054054) (lf 68723839311917) (lf 68723839311917)) (node (lf 52232641372183) (lf 113262583201856) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 1022439171941974048) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 136348368306220) (lf 1351717) (lf 1351717)) (node (lf 869299194305118368) (lf 376876) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 52232909938767) (lf 1144050653250650196) (lf 52232909938767) (lf 52232909938767)) (node (lf 140204310257855) (lf 855785090914435128) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 1130507972691607612) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1089582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 12885426220) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144036915261587614) (lf 138553766936676) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 5033271307) (lf 3457327) (lf 1044959922616074328) (lf 5033271307)) (node (lf 35737416605713) (lf 12482723847) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198019) (lf 1135006070465806388) (lf 13893198019) (lf 13893198019)) (node (lf 1007725) (lf 1130506870092955662) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122323) (lf 3391835) (lf 972881979022753818) (lf 46732801122323)) (node (lf 66524816023605) (lf 126452763508820) (lf 66524816023605) (lf 66524816023605)) (node (lf 1513254010252525640) (lf 16912449590) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 129757943038128) (lf 1130525562327777302) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 120957017686156) (lf 3309953) (lf 7231970454783723536440) (lf 120957017686156)) (node (lf 34638576148527) (lf 98966650388532) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076798002144061472918) (lf 9372081002112122585152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440295481) (lf 1044959919126413348) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1089541) (lf 3162383) (lf 1022439173821022268) (lf 1089541)) (node (lf 7046766629) (lf 864790093561856052) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 15301640236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 124809334710364) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13758472331) (lf 3309881) (lf 8191201122429109239820) (lf 13758472331)) (node (lf 12550824099) (lf 105562176651328) (lf 12550824099) (lf 12550824099)) (node (lf 100344827939107644646129676) (lf 9298086853637220974644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958115) (lf 1022405086275698708) (lf 1958115) (lf 1958115))) (node (node (lf 87421443301523) (lf 3408231) (lf 8191201133424225517600) (lf 87421443301523)) (node (lf 1116998273120665752) (lf 1135026961925505114) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 6107619411) (lf 112162668904506) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 124809334456346) (lf 2007219) (lf 2007219))) (node (node (lf 999887088878010510) (lf 136350046150776) (lf 8560145037491505184828) (lf 999887088878010510)) (node (lf 4362592317) (lf 105563720155200) (lf 4362592317) (lf 4362592317)) (node (lf 136354006106264) (lf 9372081008709192351820) (lf 136354006106264) (lf 136354006106264)) (node (lf 1121531563521802424) (lf 1130522264866586662) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1630343) (lf 3326231) (lf 1044959920871243838) (lf 1630343)) (node (lf 3020251171) (lf 1144013270325116980) (lf 3020251171) (lf 3020251171)) (node (lf 4899528773) (lf 112155286749230) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288167) (lf 1022420478901846028) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473615) (lf 3162439) (lf 8560181040999756775438) (lf 3288473615)) (node (lf 103915996995733) (lf 112159112200268) (lf 103915996995733) (lf 103915996995733)) (node (lf 8707854109071898132676) (lf 9298185932829023305780) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 1022431474555158548) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 3285391) (lf 7674692301558441803812) (lf 5972893717)) (node (lf 1126004373065261226) (lf 17046741118) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 51132995510293) (lf 9371972912422530613306) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131061) (lf 1130507970812559392) (lf 8121131061) (lf 8121131061))) (node (node (lf 12953329817) (lf 8926167084) (lf 8117540274411494113342) (lf 12953329817)) (node (lf 4362477601) (lf 14362591318) (lf 4362477601) (lf 4362477601)) (node (lf 1126021967331868874) (lf 1035945568885194836) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389500989) (lf 1022431476434206768) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1646727) (lf 3260709) (lf 1022438074980466758) (lf 1646727)) (node (lf 90673421238059478307602444) (lf 126452763508790) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012101) (lf 688174) (lf 15638012101) (lf 15638012101)) (node (lf 15638257893) (lf 1022398488803180558) (lf 15638257893) (lf 15638257893))) (node (node (lf 14027071633) (lf 3375445) (lf 7010510428015306260502) (lf 14027071633)) (node (lf 34638441930775) (lf 981897977524863054) (lf 34638441930775) (lf 34638441930775)) (node (lf 114912858300615) (lf 1144019866924613686) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958095) (lf 1130504671606538262) (lf 1958095) (lf 1958095))) (node (node (lf 50031738707979) (lf 3375485) (lf 8191201136722760400934) (lf 50031738707979)) (node (lf 139101174472891) (lf 1135043454465704056) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610110882003) (lf 1026926274868314176) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 1022418281489170468) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894341157) (lf 139647037456428) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 864790088797028396) (lf 1597507) (lf 1597507)) (node (lf 1576312102422495310) (lf 125358687682646) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 1148555360443547838) (lf 1130511270958104632) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 891816086956720188) (lf 1597573)) (node (lf 92370185240710) (lf 126452897726510) (lf 92370185240710) (lf 92370185240710)) (node (lf 125907840311491) (lf 112155823800364) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 139653412798566) (lf 843875) (lf 843875))) (node (node (lf 9597722763) (lf 3309873) (lf 1044959922884509788) (lf 9597722763)) (node (lf 12953460905) (lf 1035930177802911802) (lf 12953460905) (lf 12953460905)) (node (lf 14698504331) (lf 102266661453876) (lf 14698504331) (lf 14698504331)) (node (lf 1007727) (lf 1022425976594284558) (lf 1007727) (lf 1007727))) (node (node (lf 83418980840614172431630340) (lf 3539291) (lf 8117306070738196004896) (lf 83418980840614172431630340)) (node (lf 94300641436780481776779288) (lf 139646903238740) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1513254010118275088) (lf 1117019159478976566) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1007735) (lf 124805575901210) (lf 1007735) (lf 1007735))) (node (node (lf 990895282853150860) (lf 10604290094) (lf 7231979461982978293816) (lf 990895282853150860)) (node (lf 106115691405471) (lf 102265185058870) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526426865737) (lf 13690896460) (lf 66526426865737) (lf 66526426865737)) (node (lf 8120901689) (lf 1130504672680280102) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 565253) (lf 3293455) (lf 882809987213590590) (lf 565253)) (node (lf 11342766245) (lf 98965106884660) (lf 11342766245) (lf 11342766245)) (node (lf 113812943986883) (lf 17046683692) (lf 113812943986883) (lf 113812943986883)) (node (lf 134705543946405) (lf 1022399588180606988) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9961448974183116652550) (lf 3473723) (lf 6124994650483552600078) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 12885991488) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912724082829) (lf 1026919677798547508) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 1022413882368851988) (lf 1859787) (lf 1859787))) (node (node (lf 711652314142883974) (lf 3178857) (lf 8191345248612301635616) (lf 711652314142883974)) (node (lf 33539064487963) (lf 15301640199) (lf 33539064487963) (lf 33539064487963)) (node (lf 14698569923) (lf 12482936890) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 1130493677161185312) (lf 2023603) (lf 2023603))) (node (node (lf 999903581552427150) (lf 8925855788) (lf 8117540273311982485564) (lf 999903581552427150)) (node (lf 35738356162593) (lf 927853684028194892) (lf 35738356162593) (lf 35738356162593)) (node (lf 52232909905947) (lf 119860592590926) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056315) (lf 1044959919260631078) (lf 2056315) (lf 2056315)))) (node (node (node (lf 335877) (lf 3277083) (lf 1130517868833275972) (lf 335877)) (node (lf 12550758539) (lf 105562042269750) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 138546787041326) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 1130511268005314572) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957261) (lf 3293511) (lf 8117288049742616723476) (lf 5435957261)) (node (lf 101716973625493) (lf 13690830855) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854107422429315212) (lf 9371981916323250487348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 1022439171136667668) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268893333) (lf 3424627) (lf 8191210142822503530532) (lf 10268893333)) (node (lf 35738222026805) (lf 1035953267681312868) (lf 35738222026805) (lf 35738222026805)) (node (lf 102762974726246480931749908) (lf 918839882737614912) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564565) (lf 1130512368859136032) (lf 7852564565) (lf 7852564565))) (node (node (lf 87650737709102135901454371) (lf 360453) (lf 8191345268403510935620) (lf 87650737709102135901454371)) (node (lf 106115691389105) (lf 16644292728) (lf 106115691389105) (lf 106115691389105)) (node (lf 68725718605901) (lf 15435874388) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054703804) (lf 1022438073504071728) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646725) (lf 3227943) (lf 1022435876628267088) (lf 1646725)) (node (lf 34637904994319) (lf 138547391594550) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769540) (lf 15435874350) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257833) (lf 124804099424270) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812111379) (lf 3359063) (lf 7969822184643240591382) (lf 1812111379)) (node (lf 30239992635415) (lf 1035941173053407310) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912858267791) (lf 13825065014) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040927441) (lf 1022421579084578838) (lf 16040927441) (lf 16040927441))) (node (node (lf 1270064576834265098) (lf 3473789) (lf 7674701309857208188966) (lf 1270064576834265098)) (node (lf 12953559221) (lf 1144052852743716988) (lf 12953559221) (lf 12953559221)) (node (lf 135804653084887) (lf 117660629778496) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800631) (lf 1022421580024102948) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905424130211) (lf 102263507337262) (lf 125905424130211) (lf 125905424130211)) (node (lf 13356277955) (lf 1144013269854748716) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099679) (lf 139652339056726) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523849793) (lf 1130517868027969592) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 155655) (lf 3162371) (lf 990893081346408504) (lf 155655)) (node (lf 8412526037914533249156) (lf 112159246352430) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161633475) (lf 864793387331960876) (lf 14161633475) (lf 14161633475)) (node (lf 122609976598687) (lf 136354072559706) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1646745) (lf 3391789) (lf 1130525566220091472) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 864793392096739386) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107553867) (lf 1135033558256893998) (lf 6107553867) (lf 6107553867)) (node (lf 15638241449) (lf 1130494775464869902) (lf 15638241449) (lf 15638241449))) (node (node (lf 10134659219) (lf 3178841) (lf 8117423158830949711894) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 119855827861588) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191291231262545068174) (lf 1035945568885194806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906513073) (lf 1022431474689376278) (lf 15906513073) (lf 15906513073))) (node (node (lf 14832377997) (lf 3408255) (lf 6936804530807277813808) (lf 14832377997)) (node (lf 1564735) (lf 1294380) (lf 1564735) (lf 1564735)) (node (lf 122609976533143) (lf 136352327729216) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 1130512369127571492) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1130517868296405052) (lf 1204363)) (node (lf 1384489) (lf 139646903238702) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 117653516222508) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 9298194966416557129828) (lf 1859779) (lf 1859779))) (node (node (lf 909820592747806859) (lf 3408183) (lf 6936714439023520940044) (lf 909820592747806859)) (node (lf 3959857203) (lf 1144016568860000314) (lf 3959857203) (lf 3959857203)) (node (lf 51132458688525) (lf 8043645206227906461748) (lf 51132458688525) (lf 51132458688525)) (node (lf 614443) (lf 1130522263255973902) (lf 614443) (lf 614443))) (node (node (lf 12147957909) (lf 3375461) (lf 6936804522011184791584) (lf 12147957909)) (node (lf 136901614280857) (lf 1117010363385823237) (lf 136901614280857) (lf 136901614280857)) (node (lf 14027432137) (lf 7600923351756606799930) (lf 14027432137) (lf 14027432137)) (node (lf 811059) (lf 124807186710554) (lf 811059) (lf 811059))) (node (node (lf 122606352326799) (lf 10604306486) (lf 8560145035292481929272) (lf 122606352326799)) (node (lf 139650863194298) (lf 918836589168787514) (lf 139650863194298) (lf 139650863194298)) (node (lf 136903762043081) (lf 136353133035596) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775325369) (lf 1130507971215212582) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 122887) (lf 3293461) (lf 1130517868430622782) (lf 122887)) (node (lf 12416524453) (lf 12080701492) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 1144050653250650156) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 1022408384273760268) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 711647915559436422) (lf 3490115) (lf 7674692289463813898254) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 1035933476337795136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724033677) (lf 9371927873127721943092) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 1130506870495608852) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1253401) (lf 3342697) (lf 8560036937906308562980) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 16644087928) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48933972369429) (lf 125356808634426) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 828750299010629664) (lf 1859763) (lf 1859763))) (node (node (lf 158333969637392) (lf 102263507337260) (lf 8117450202418946539582) (lf 158333969637392)) (node (lf 4362575929) (lf 1135019266887614540) (lf 4362575929) (lf 4362575929)) (node (lf 104576584816600607743361050) (lf 138552290541646) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072827) (lf 1130506872374657072) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598041) (lf 3293473) (lf 1022439174357893188) (lf 598041)) (node (lf 26941055082509) (lf 117656804573238) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 1144016568389681198) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498697) (lf 1022435872064864268) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715087) (lf 3408207) (lf 7969822183543728963604) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 1135019265344110668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 61028331806791) (lf 12482723894) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927759) (lf 1130491477466808342) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 3375481) (lf 7231952430489609371686) (lf 12416393365)) (node (lf 68723570860077) (lf 1144039658738401380) (lf 68723570860077) (lf 68723570860077)) (node (lf 65427317923927) (lf 927847081992372288) (lf 65427317923927) (lf 65427317923927)) (node (lf 16712114357) (lf 990879885596262432) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013854883) (lf 125353386082348) (lf 12013854883) (lf 12013854883)) (node (lf 106115288670369) (lf 1144039660281905252) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980353229) (lf 1144039658134208596) (lf 16980353229) (lf 16980353229)) (node (lf 8523604031) (lf 846777891659677752) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 548875) (lf 3293443) (lf 1044959920468590648) (lf 548875)) (node (lf 30239724216359) (lf 117656670355502) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042021443) (lf 1144016568389681196) (lf 55531042021443) (lf 55531042021443)) (node (lf 1004422578034032798) (lf 9372081016405773746266) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1006739467) (lf 3359023) (lf 1130524467245318232) (lf 1006739467)) (node (lf 35737416622125) (lf 963872583899070522) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980291) (lf 981883680853508148) (lf 13758980291) (lf 13758980291)) (node (lf 16712016041) (lf 1130504671069667342) (lf 16712016041) (lf 16712016041))) (node (node (lf 14161207443) (lf 3293529) (lf 855787287454646298) (lf 14161207443)) (node (lf 66524279136309) (lf 1106004) (lf 66524279136309) (lf 66524279136309)) (node (lf 8781650092016033906830) (lf 15301640246) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1071986469257216176) (lf 1022438071759241238) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14832607381) (lf 3539327) (lf 8117414165925346115632) (lf 14832607381)) (node (lf 35738356211759) (lf 119857371365422) (lf 35738356211759) (lf 35738356211759)) (node (lf 8191327264458147414166) (lf 9371972915721065496640) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 1022438072698765348) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3244301) (lf 990895278759051324) (lf 1597587)) (node (lf 7046766631) (lf 837768495663366196) (lf 7046766631) (lf 7046766631)) (node (lf 56630687899719) (lf 14630469676) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280644) (lf 9372081023002843512934) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887652990688889487364) (lf 3211577) (lf 7010510422517748121612) (lf 9887652990688889487364)) (node (lf 12550840499) (lf 927847085280706624) (lf 12550840499) (lf 12550840499)) (node (lf 51132458639373) (lf 112162266251316) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056429) (lf 1130525561790906382) (lf 2056429) (lf 2056429))) (node (node (lf 10256777027746147745798) (lf 3506533) (lf 8191183119025716002848) (lf 10256777027746147745798)) (node (lf 1116998273120764072) (lf 1026940570734198874) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 5839167571) (lf 8412580091001303466042) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 124808529051674) (lf 2056437) (lf 2056437))) (node (node (lf 122608365592727) (lf 125354929856612) (lf 7674701321951836094524) (lf 122608365592727)) (node (lf 139650796044446) (lf 1116994972773449786) (lf 139650796044446) (lf 139650796044446)) (node (lf 136354006220952) (lf 9298194953222417596492) (lf 136354006220952) (lf 136354006220952)) (node (lf 136904835801273) (lf 1022431475763118118) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1171591) (lf 3227927) (lf 990896378270679102) (lf 1171591)) (node (lf 15637881001) (lf 1035926879402246196) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 1144013269854748718) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 1022418279878557708) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3260741) (lf 7305793436785970806798) (lf 1187857)) (node (lf 101716973740197) (lf 1135012668274344000) (lf 101716973740197) (lf 101716973740197)) (node (lf 121509793800333) (lf 138550545711156) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 1130511268542185492) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893719) (lf 3457387) (lf 7305739405685070168100) (lf 5972893719)) (node (lf 105015911276715) (lf 16912449543) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133264076869) (lf 139650460008506) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389599349) (lf 1022420480244023328) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805829777) (lf 112159112134700) (lf 7969930293024530235454) (lf 10805829777)) (node (lf 35737953509409) (lf 1294420) (lf 35737953509409) (lf 35737953509409)) (node (lf 1126021967399051474) (lf 981902372551442516) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2072701) (lf 1130511270421233712) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1187975) (lf 3178789) (lf 1130517868967493702) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 1105974) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 1144019866924613678) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 1022439170599796748) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456909) (lf 3260753) (lf 7010483406417541988374) (lf 11879456909)) (node (lf 34638441930803) (lf 1144026464598868044) (lf 34638441930803) (lf 34638441930803)) (node (lf 43435743043599) (lf 963875879145439286) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 1022413882503069718) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139161) (lf 3539321) (lf 7010609516003201613862) (lf 14564139161)) (node (lf 68723570810925) (lf 1135033558995271782) (lf 68723570810925) (lf 68723570810925)) (node (lf 103367511432038939215151174) (lf 963875879145603136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1130525562998865952) (lf 2023543) (lf 2023543))) (node (node (lf 29140078338083) (lf 138547391594540) (lf 29140078338083) (lf 29140078338083)) (node (lf 869299194305052832) (lf 138546786975788) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 69825364451415) (lf 1144052852273938516) (lf 69825364451415) (lf 69825364451415)) (node (lf 140203773386943) (lf 1022421581366280248) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 882808887701962812) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1105966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 1026926274868150316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371950412022486253726) (lf 139653278580836) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1812062219) (lf 3522863) (lf 999920070199853148) (lf 1812062219)) (node (lf 11215841098488869093392) (lf 12483354682) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698537163) (lf 1144013269854765108) (lf 14698537163) (lf 14698537163)) (node (lf 893003) (lf 1130507969604599822) (lf 893003) (lf 893003))) (node (node (lf 46732801155093) (lf 3440987) (lf 990896377800671258) (lf 46732801155093)) (node (lf 66524279119897) (lf 126452897726548) (lf 66524279119897) (lf 66524279119897)) (node (lf 12396576851988690042896) (lf 17046683702) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 1044959918186889238) (lf 958563) (lf 958563))) (node (node (lf 120958896832660) (lf 112159112134663) (lf 7969840217733447778360) (lf 120958896832660)) (node (lf 69823216705591) (lf 981883685417205812) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076798001593970114710) (lf 113263388508236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131065) (lf 1022413883576811558) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 106501) (lf 3211535) (lf 1044938474623098940) (lf 106501)) (node (lf 3825606697) (lf 918833288956182580) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 15435874348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644005) (lf 1022395190134030348) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13758505101) (lf 3359035) (lf 8117423153333391573004) (lf 13758505101)) (node (lf 12550824083) (lf 963875882433953856) (lf 12550824083) (lf 12550824083)) (node (lf 100344827939109294114897932) (lf 9371873829932193398836) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056431) (lf 1130491477332590612) (lf 2056431) (lf 2056431))) (node (node (lf 118207768879251) (lf 3424615) (lf 7969849211738563002400) (lf 118207768879251)) (node (lf 9150449853405299277976) (lf 1144034161180262490) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14698602707) (lf 9298077849736501100602) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 124809468690458) (lf 2056439) (lf 2056439))) (node (node (lf 999903581619609750) (lf 138549069406332) (lf 8117459208518689669180) (lf 999903581619609750)) (node (lf 35738356228145) (lf 981890282486972480) (lf 35738356228145) (lf 35738356228145)) (node (lf 1794139) (lf 13825114190) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 1022438072832983078) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 139271) (lf 3162395) (lf 1022425980218163268) (lf 139271)) (node (lf 3959791659) (lf 1144013270459334708) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 5637586990) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 1022421578413490188) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957263) (lf 3211591) (lf 8117504219226196017166) (lf 5435957263)) (node (lf 99517816152213) (lf 112159246417996) (lf 99517816152213) (lf 99517816152213)) (node (lf 8117504253868195217548) (lf 9371972909123995729972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941733) (lf 1130517865612050452) (lf 1941733) (lf 1941733))) (node (node (lf 3825475609) (lf 3482023) (lf 8117414159328276348964) (lf 3825475609)) (node (lf 1126003273486450858) (lf 17046683655) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 102762974726248130400632900) (lf 9298194943326812946490) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566565) (lf 1022424878290599968) (lf 8389566565) (lf 8389566565))) (node (node (lf 12953329809) (lf 117656670355500) (lf 8191327250706466537534) (lf 12953329809)) (node (lf 106115691421881) (lf 14631026778) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810525) (lf 14630469716) (lf 1810525) (lf 1810525)) (node (lf 8389369917) (lf 972874283179769904) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1187973) (lf 3309861) (lf 1022439174492110918) (lf 1187973)) (node (lf 26941189349391) (lf 126452897726518) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564335817) (lf 14362001454) (lf 14564335817) (lf 14564335817)) (node (lf 136904835916005) (lf 1130484879860072462) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027202705) (lf 3424597) (lf 7674593214670058078230) (lf 14027202705)) (node (lf 65425170178103) (lf 13825064965) (lf 65425170178103) (lf 65425170178103)) (node (lf 122609573945547) (lf 13690830902) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718439) (lf 846759199962005526) (lf 17114718439) (lf 17114718439))) (node (node (lf 1270046982567772170) (lf 3391869) (lf 8560136018197622521894) (lf 1270046982567772170)) (node (lf 12685107381) (lf 1135043454599921784) (lf 12685107381) (lf 12685107381)) (node (lf 119311441748167) (lf 1035933474257272896) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 846766896543399972) (lf 8121147447) (lf 8121147447))) (node (node (lf 88253503491431971867082756) (lf 98964972404782) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 12080021548) (lf 4765294659) (lf 4765294659)) (node (lf 1576329145188270158) (lf 126458199326806) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 1148555359906676926) (lf 1022425979412856888) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1022425979681292348) (lf 1138823)) (node (lf 1035920284480454790) (lf 136348368306222) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907840344261) (lf 13690830892) (lf 125907840344261) (lf 125907840344261)) (node (lf 811075) (lf 138555109113976) (lf 811075) (lf 811075))) (node (node (lf 11476770955) (lf 3375413) (lf 1044959923018727518) (lf 11476770955)) (node (lf 12953460881) (lf 1035930177937129530) (lf 12953460881) (lf 12953460881)) (node (lf 8043708269824413548682) (lf 8412553066105004310580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909387) (lf 1130512367651176462) (lf 909387) (lf 909387))) (node (node (lf 10182981059645083369476) (lf 3244383) (lf 7010510433512864399392) (lf 10182981059645083369476)) (node (lf 94300641436780481642561560) (lf 139647037456468) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14027448525) (lf 1135033558256894006) (lf 14027448525) (lf 14027448525)) (node (lf 974947) (lf 124805710135322) (lf 974947) (lf 974947))) (node (node (lf 88521357582479) (lf 10604306478) (lf 7305766438277950718008) (lf 88521357582479)) (node (lf 140200686117051) (lf 112160789856310) (lf 140200686117051) (lf 140200686117051)) (node (lf 12691760790363645214744) (lf 117661435084876) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 66527500640313) (lf 846767996055027750) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1155205) (lf 3326223) (lf 1022424880303865918) (lf 1155205)) (node (lf 11879653543) (lf 963869285364187188) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 1144039658134208556) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 124803965206540) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9961593089371192508422) (lf 3506491) (lf 6936714440123032567822) (lf 9961593089371192508422)) (node (lf 33538930286613) (lf 12885426183) (lf 33538930286613) (lf 33538930286613)) (node (lf 112713566560397) (lf 1135006070466052148) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 828743701940862996) (lf 1859755) (lf 1859755))) (node (node (lf 7895918115861830975622) (lf 3211625) (lf 6789149506826970382372) (lf 7895918115861830975622)) (node (lf 32439015923739) (lf 15301927012) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698569875) (lf 1116994970223018042) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 1022408385615937568) (lf 2056419) (lf 2056419))) (node (node (lf 1318945) (lf 9060073516) (lf 8191327249606954909756) (lf 1318945)) (node (lf 4362592305) (lf 112160789921868) (lf 4362592305) (lf 4362592305)) (node (lf 50033349713947) (lf 9298140911126400680014) (lf 50033349713947) (lf 50033349713947)) (node (lf 1024123) (lf 1022418282294476848) (lf 1024123) (lf 1024123)))) (node (node (node (lf 204817) (lf 3178785) (lf 1022435875822960708) (lf 204817)) (node (lf 102266058326154) (lf 105562176487478) (lf 102266058326154) (lf 102266058326154)) (node (lf 5973286981) (lf 139646432886830) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 1022425976460066828) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 3342663) (lf 6936714443421567451156) (lf 3288604689)) (node (lf 134702591025317) (lf 13691314252) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898083468) (lf 9372062981116543303732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 1130525562193559572) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805780631) (lf 3473779) (lf 8117450188125295378468) (lf 10805780631)) (node (lf 35738222026797) (lf 1117018060839911524) (lf 35738222026797) (lf 35738222026797)) (node (lf 102762974726248130400518164) (lf 112163071557696) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564533) (lf 1022431475360464928) (lf 7852564533) (lf 7852564533))) (node (node (lf 11208532131) (lf 1089580) (lf 8117504250012521594950) (lf 11208532131)) (node (lf 106115691389089) (lf 16912728188) (lf 106115691389089) (lf 106115691389089)) (node (lf 68725718556749) (lf 16643981396) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548161054572732) (lf 1130524464560963632) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253521) (lf 3260711) (lf 1130522267685158992) (lf 1253521)) (node (lf 61026184060943) (lf 138547525812278) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 16643981358) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1022405085873045518) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422724115) (lf 3408215) (lf 8117396137233185439766) (lf 3422724115)) (node (lf 34638307581975) (lf 1135020364855738446) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609573945487) (lf 119852807913526) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040927409) (lf 1130507970141470742) (lf 16040927409) (lf 16040927409))) (node (node (lf 10805747853) (lf 3506557) (lf 7969849215037097885734) (lf 10805747853)) (node (lf 139101174472885) (lf 1144052852877934716) (lf 139101174472885) (lf 139101174472885)) (node (lf 122610110881943) (lf 119859653066816) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 1130507971080994852) (lf 7986798679) (lf 7986798679))) (node (node (lf 125906229436579) (lf 102263641554990) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 102258474139692) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 8486529212276024311894) (lf 140202699612367) (lf 140202699612367)) (node (lf 8523817025) (lf 972878681226281016) (lf 8523817025) (lf 8523817025)))))) (node (node (node (node (node (lf 548871) (lf 3195139) (lf 1130524465097834552) (lf 548871)) (node (lf 1026919682161262724) (lf 113258757996590) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8338874188302428700867) (lf 12482723884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699579551) (lf 138553095848026) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1646761) (lf 3440941) (lf 1044959922079203408) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 918836587491065914) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107521091) (lf 1144050653250650158) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899593) (lf 1022413881966198798) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013707411) (lf 3211609) (lf 8191345243114743496726) (lf 12013707411)) (node (lf 1515577) (lf 688133) (lf 1515577) (lf 1515577)) (node (lf 8781587041621250719886) (lf 1135024762163740726) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15638077617) (lf 1130517865746268182) (lf 15638077617) (lf 15638077617))) (node (node (lf 14832607393) (lf 3441023) (lf 7010591507102250238000) (lf 14832607393)) (node (lf 35738356244535) (lf 138549069316140) (lf 35738356244535) (lf 35738356244535)) (node (lf 135804653068439) (lf 138551351017536) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 1022431475628900388) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1335435) (lf 3326217) (lf 972880880249536572) (lf 1335435)) (node (lf 2751782949) (lf 139647037456430) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 688172) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 9371981942711529554020) (lf 1859747) (lf 1859747))) (node (node (lf 1155085) (lf 3424567) (lf 7010501415318493364236) (lf 1155085)) (node (lf 3959873587) (lf 1144016568994218042) (lf 3959873587) (lf 3959873587)) (node (lf 51132727140421) (lf 105565196386356) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176133264657432618) (lf 1022438071222370318) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 810731505810817156) (lf 3391845) (lf 7010591498306157215776) (lf 810731505810817156)) (node (lf 136902151184553) (lf 1135024762902249558) (lf 136902151184553) (lf 136902151184553)) (node (lf 14027432081) (lf 864793388674187322) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 124807320944666) (lf 679987) (lf 679987))) (node (node (lf 122608365609119) (lf 113260301967438) (lf 8117450199120411656248) (lf 122608365609119)) (node (lf 1144019871287689374) (lf 102265185271866) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 136903762043033) (lf 138552156323916) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 1022424878693253158) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 188423) (lf 3326229) (lf 972881979761164350) (lf 188423)) (node (lf 15637749925) (lf 1026919680013271092) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 1144052852273938476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 65427989127207) (lf 1022413881831981068) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7600770206283894702214) (lf 3178821) (lf 8117414147233648443406) (lf 7600770206283894702214)) (node (lf 93091568025198314593337364) (lf 1035933476472012864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306960662733) (lf 125356405981236) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 1022421578950361108) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 3359083) (lf 8191147092427720228900) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 16644104312) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51132995625029) (lf 126456320278586) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 1022418281220735008) (lf 1728691) (lf 1728691))) (node (node (lf 1297071879269580816) (lf 102263641554988) (lf 7969885257028256448574) (lf 1297071879269580816)) (node (lf 35738221944865) (lf 1144026466142371916) (lf 35738221944865) (lf 35738221944865)) (node (lf 122610379350227) (lf 139651802185806) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089211) (lf 1022421580829409328) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598057) (lf 3326241) (lf 1130525565414785092) (lf 598057)) (node (lf 33538393350157) (lf 442373) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 105558753935406) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 1130522263121756172) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456911) (lf 3178833) (lf 8117396136133673811988) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 1144026463994478597) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535523106831) (lf 1135009369000722486) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 1022407285433204758) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877013) (lf 3408249) (lf 7674674288259443916838) (lf 14563877013)) (node (lf 35738221977645) (lf 1117019160351539302) (lf 35738221977645) (lf 35738221977645)) (node (lf 52232775720983) (lf 7896134310629814681664) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549861) (lf 1022438072430329888) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013887651) (lf 126452763508780) (lf 12013887651) (lf 12013887651)) (node (lf 7121298999747529801888) (lf 3624255532) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 138553297944780) (lf 1135033558256894036) (lf 138553297944780) (lf 138553297944780)) (node (lf 69826975227999) (lf 1022420481854636088) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 286739) (lf 3326211) (lf 855787289937690684) (lf 286739)) (node (lf 30239724199971) (lf 117656804573230) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734412161093) (lf 918839882200645676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144036915530088606) (lf 126459138850916) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1812045835) (lf 3408175) (lf 1022439175700070488) (lf 1812045835)) (node (lf 26941189365777) (lf 12482723845) (lf 26941189365777) (lf 26941189365777)) (node (lf 14698520779) (lf 12080037940) (lf 14698520779) (lf 14698520779)) (node (lf 9150634525732254580904) (lf 846754801915494414) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 945853788350218387) (lf 3342681) (lf 990895278289027098) (lf 945853788350218387)) (node (lf 66524816023607) (lf 125353251864660) (lf 66524816023607) (lf 66524816023607)) (node (lf 1712209) (lf 15435874358) (lf 1712209) (lf 1712209)) (node (lf 130857723101360) (lf 1130524462816133142) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14832607373) (lf 3178881) (lf 8191201142220318539824) (lf 14832607373)) (node (lf 69823350956087) (lf 1294382) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798002144061571222) (lf 9298194946625347829824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 1022439172210409508) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597603) (lf 3260685) (lf 1022438074309378108) (lf 1597603)) (node (lf 3288670245) (lf 837768495797583924) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 1135026961187029036) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 9372081032898448162936) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797105876965343236) (lf 3227961) (lf 8191147079233580695564) (lf 9887797105876965343236)) (node (lf 12148170915) (lf 927847085414924352) (lf 12148170915) (lf 12148170915)) (node (lf 100344827939109294114947140) (lf 9371864822732938641460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941707) (lf 1044959917650018318) (lf 1941707) (lf 1941707))) (node (node (lf 84023517546404981246148614) (lf 3539301) (lf 7010609512704666730528) (lf 84023517546404981246148614)) (node (lf 1116998273120764056) (lf 1026940570868416602) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6107603027) (lf 9298023806540972556346) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 124809065988122) (lf 2007267) (lf 2007267))) (node (node (lf 122608365592719) (lf 125354929872996) (lf 7969849227131725791292) (lf 122608365592719)) (node (lf 1581121) (lf 1144016570537721914) (lf 1581121) (lf 1581121)) (node (lf 1117012018962432152) (lf 9371981929517390020684) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933528) (lf 1130517866820010022) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1237127) (lf 3277079) (lf 999903577525436478) (lf 1237127)) (node (lf 1400875) (lf 1116991672560844852) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 102258474139694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 1130504670935449612) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1140973581) (lf 3293509) (lf 8560172033800502018062) (lf 1140973581)) (node (lf 101716973740181) (lf 1144019867394883648) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886822541) (lf 139650057355316) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 1022425976996937748) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797333) (lf 3506539) (lf 7010609514903689986084) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 16912539772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133264076821) (lf 8486529196882861523002) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131109) (lf 1130506871300915232) (lf 8121131109) (lf 8121131109))) (node (node (lf 12953329823) (lf 112159246352428) (lf 8117504245614475083838) (lf 12953329823)) (node (lf 4362543153) (lf 125354929586260) (lf 4362543153) (lf 4362543153)) (node (lf 1126021967399051466) (lf 14362001492) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 8389566525) (lf 1022425978875985968) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1253511) (lf 3195173) (lf 1022435875957178438) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 125353251864630) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 13690830894) (lf 14027399365) (lf 14027399365)) (node (lf 13282196222757367775272) (lf 1130525561656688652) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14026940557) (lf 3293521) (lf 8117288050842128351254) (lf 14026940557)) (node (lf 31339772796951) (lf 113258758045774) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232104501263) (lf 12885426230) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958119) (lf 1130500273559961622) (lf 1958119) (lf 1958119))) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7231970444888118886438) (lf 7969822190145161576596)) (node (lf 106115557187765) (lf 1144040758115811430) (lf 106115557187765) (lf 106115557187765)) (node (lf 103367511432038939215151126) (lf 981890277923520576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 1044959918857977888) (lf 8523817079) (lf 8523817079))) (node (node (lf 29140078370853) (lf 138547525812268) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194036617376) (lf 139646432821292) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69825364451407) (lf 119861129461846) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443678942) (lf 1130507972423172152) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1022424880169648188) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 125353251864622) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1135012667535654956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 136354877866086) (lf 1859683) (lf 1859683))) (node (node (lf 5033287691) (lf 3211569) (lf 1022439175968505948) (lf 5033287691)) (node (lf 11215908654132681310224) (lf 1026922978548154426) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 13893197963) (lf 7084387492795500675124) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 1022424877082640398) (lf 892971) (lf 892971))) (node (node (lf 10182836929063844724740) (lf 3473755) (lf 6936714450018637217824) (lf 10182836929063844724740)) (node (lf 94298575369917379513745432) (lf 136348368306260) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1513254010252525584) (lf 1035953265466703926) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 958547) (lf 124805307432986) (lf 958547) (lf 958547))) (node (node (lf 120958896832652) (lf 126452897726469) (lf 8117414170323392626744) (lf 120958896832652)) (node (lf 69823216705583) (lf 12080889908) (lf 69823216705583) (lf 69823216705583)) (node (lf 1777753) (lf 9371873843126332932172) (lf 1777753) (lf 1777753)) (node (lf 8121032793) (lf 1130500274633703462) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 172037) (lf 3244303) (lf 1044959920737026108) (lf 172037)) (node (lf 7046832169) (lf 98964972666932) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768226848774) (lf 16643981356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474179749) (lf 1130481581190922252) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918813498284261508) (lf 3391803) (lf 8191210129628363997196) (lf 918813498284261508)) (node (lf 837768498751226002) (lf 981890280943468608) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912724082885) (lf 981883680853753908) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 1022407285298987028) (lf 1958091) (lf 1958091))) (node (node (lf 118208171548823) (lf 3457383) (lf 8117423164328507850784) (lf 118208171548823)) (node (lf 1531963) (lf 15301640197) (lf 1531963) (lf 1531963)) (node (lf 14430134467) (lf 9371864826031473524794) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 127558583386138) (lf 2023651) (lf 2023651))) (node (node (lf 999903581619609742) (lf 139648581017726) (lf 8191246184813662093372) (lf 999903581619609742)) (node (lf 35738356228129) (lf 12886196288) (lf 35738356228129) (lf 35738356228129)) (node (lf 52233044189267) (lf 117661569302606) (lf 52233044189267) (lf 52233044189267)) (node (lf 1121531562716496056) (lf 1130524463889874982) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 204807) (lf 3195163) (lf 1130512371275055172) (lf 204807)) (node (lf 3959808043) (lf 102263507337270) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 442414) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 1130507969470382092) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3227975) (lf 8191345238716696985614) (lf 2214731789)) (node (lf 103916265447589) (lf 13690830853) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707800064226900869260) (lf 9150620987438333214772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2072813) (lf 1022435872601735188) (lf 2072813) (lf 2072813))) (node (node (lf 5972959257) (lf 3359091) (lf 8191201135623248773156) (lf 5972959257)) (node (lf 1126004372998078634) (lf 17046757502) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 102762089264516544363790356) (lf 9298276008120105762874) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566549) (lf 1130511269347491872) (lf 8389566549) (lf 8389566549))) (node (node (lf 864779649745617040) (lf 119855693643820) (lf 8191345265104976052286) (lf 864779649745617040)) (node (lf 106115691421873) (lf 15302115428) (lf 106115691421873) (lf 106115691421873)) (node (lf 51133398294605) (lf 1026940568519524436) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852565098911132447113276) (lf 1022435874480783408) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1253509) (lf 3162407) (lf 1130525565549002822) (lf 1253509)) (node (lf 34637904994343) (lf 136348368306230) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638077641) (lf 14630469678) (lf 15638077641) (lf 15638077641)) (node (lf 16712016103) (lf 1022399588314824718) (lf 16712016103) (lf 16712016103))) (node (node (lf 1204243) (lf 3473749) (lf 8117315072439892623382) (lf 1204243)) (node (lf 31339772698647) (lf 13825064967) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609573945543) (lf 1035940071326974006) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911055) (lf 1022420479572934678) (lf 16040911055) (lf 16040911055))) (node (node (lf 1270064574753816586) (lf 3416479) (lf 7231979452087373643814) (lf 1270064574753816586)) (node (lf 139100906021045) (lf 1144050653720461432) (lf 139100906021045) (lf 139100906021045)) (node (lf 119311441748119) (lf 1116998268757901376) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 1022420480512458788) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274378863047984037892) (lf 98965106622510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5570650179) (lf 1026919677798285356) (lf 5570650179) (lf 5570650179)) (node (lf 122610245099727) (lf 136353804124246) (lf 122610245099727) (lf 122610245099727)) (node (lf 9408965512754617893054) (lf 1130512370469748792) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1130512370738184252) (lf 1204359)) (node (lf 1035920284480454790) (lf 136348502523950) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 918844288368394372) (lf 1144026463994478636) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 139654620758136) (lf 811043) (lf 811043))) (node (node (lf 13624254603) (lf 3424565) (lf 6936615359831718608908) (lf 13624254603)) (node (lf 105564995911824) (lf 1116994971095728186) (lf 105564995911824) (lf 105564995911824)) (node (lf 1679437) (lf 9297996781644673400884) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 1022431474152505358) (lf 909355) (lf 909355))) (node (node (lf 10182981059645284720644) (lf 3318163) (lf 6789194540624220913696) (lf 10182981059645284720644)) (node (lf 106115288703129) (lf 981902375571374166) (lf 106115288703129) (lf 106115288703129)) (node (lf 114912858316945) (lf 1144050653250650166) (lf 114912858316945) (lf 114912858316945)) (node (lf 974899) (lf 124806381305882) (lf 974899) (lf 974899))) (node (node (lf 105014166282391) (lf 98966650789940) (lf 7674701319752812838968) (lf 105014166282391)) (node (lf 140200686117023) (lf 113260301500470) (lf 140200686117023) (lf 140200686117023)) (node (lf 103972048106303450790821912) (lf 119860458373196) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 113643491687329514818043960) (lf 1022420480646676518) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1220741) (lf 3178773) (lf 1130511271360757822) (lf 1220741)) (node (lf 12416524455) (lf 12080021509) (lf 12416524455) (lf 12416524455)) (node (lf 118211393151171) (lf 1135033558256893996) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 1022405085738827788) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81605370723237347941498886) (lf 3522875) (lf 7010510423617259749390) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 12886007872) (lf 31339638464533) (lf 31339638464533)) (node (lf 121509793849485) (lf 117659824472116) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 1022418280415428628) (lf 2056395) (lf 2056395))) (node (node (lf 963853893275631750) (lf 3228009) (lf 6936723459416915230756) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 15435874309) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 981902380672499858) (lf 117660227125306) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056403) (lf 1130494776672829472) (lf 2056403) (lf 2056403))) (node (node (lf 1297071879269580816) (lf 98964972404780) (lf 8191345264005464424508) (lf 1297071879269580816)) (node (lf 4362592289) (lf 13691502668) (lf 4362592289) (lf 4362592289)) (node (lf 104576584825608357357961290) (lf 125358150811726) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1040507) (lf 1130504673351368752) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335889) (lf 3211553) (lf 1130522266879852612) (lf 335889)) (node (lf 33538124898341) (lf 112159112134710) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047028805) (lf 864793387331960878) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 1130512367516958732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 3375437) (lf 7010501419716539875348) (lf 5436088337)) (node (lf 134702591025301) (lf 1026932874152804428) (lf 134702591025301) (lf 134702591025301)) (node (lf 1695823) (lf 9372080995515052818484) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 1044959918052671508) (lf 16980484301) (lf 16980484301))) (node (node (lf 12416393367) (lf 3506547) (lf 8191345250811324891172) (lf 12416393367)) (node (lf 68723839311931) (lf 1135032459349426276) (lf 68723839311931) (lf 68723839311931)) (node (lf 1761367) (lf 9150503900445091135552) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1130517866417356832) (lf 7852433461) (lf 7852433461))) (node (node (lf 11476967587) (lf 360455) (lf 8191345269503022563398) (lf 11476967587)) (node (lf 106115691323553) (lf 17046945918) (lf 106115691323553) (lf 106115691323553)) (node (lf 139103053766861) (lf 16912449620) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548160517701820) (lf 1022439173015715888) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1384593) (lf 3309863) (lf 1022438075651555408) (lf 1384593)) (node (lf 34637770711055) (lf 139646903238710) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 16912449582) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 1130491476929937422) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5570207763) (lf 3424599) (lf 8117414151631694954518) (lf 5570207763)) (node (lf 65425170161703) (lf 1144027564110495822) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609439695047) (lf 688182) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040730801) (lf 1022424877619511318) (lf 16040730801) (lf 16040730801))) (node (node (lf 12684894357) (lf 3539325) (lf 8117423167627042734118) (lf 12684894357)) (node (lf 16980123837) (lf 10603577388) (lf 16980123837) (lf 16980123837)) (node (lf 119311441649815) (lf 9298140903429819285568) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 1022424878559035428) (lf 7986798647) (lf 7986798647))) (node (node (lf 125906229469349) (lf 105562042269742) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161584323) (lf 442412) (lf 14161584323) (lf 14161584323)) (node (lf 122610245034143) (lf 9372081014206750490710) (lf 122610245034143) (lf 122610245034143)) (node (lf 8389599297) (lf 1022435875017654328) (lf 8389599297) (lf 8389599297)))))))
set_option maxRecDepth 524288 in
private def p42072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8470987c725fa38541d781bd0e5a1cd43d886770d161a343d983590d6a4c1438783ef070a0d0c489c3850f921eec3e58d451c1e2ce459e8e010dc61ddc04485230a4e36fc6d085ef090a1b3c2ed87e9130a25dc489825718f10d0e2cb87c90f761f2c2d38d451c1e2cdc7008df31bb21b8c3bb85ed0a5a1d5c2ec87e924420d0c4c082a524aa260c983c8f30ab14c161ac87c90f761f2c98185a71a8a383c7008c791be637643bb83970a5a34343ab85d9054e4882981c29d26032ce459e8088a5eb286450b92dea5d32a6454b92dea45f4b8470987c725d20934345867725ea48bc97252f984224bc2917c6b507aa0f8438792ff245e1f2c03680e925f23f2474a822118f209e47d252ff8f8e385297ed2e11c264bee3e392e4a5f335141ca8d0ca5eb1f2c97a52f7874a3d4a978c7c70f960e9497852f5864a0ca41c152f184423e92917d22f16720224978804d14323f247d282791d294b969728e14a5e74b9c04487fb15854bc63e3832925ce1f2c9138a99072e2862977c5a3104701a4411890aa5d74bac41052ed88c2055c2d1851b12124bae4b188eaa5d34b8470987c70e6a1ad4396870b0e121ebc1f0824901ea11d40b692e525cd21c64b18870a5cf2d8c5b28088a5cb1fec6c052e18e6a1ad43e5872d0d024b8438587b107c20e0a971c0e9011124661fd844a8d3f05b404443438ef217b429985c11232248c45e898b06861a7c3f44db98bde36e2970c73d0e6a1d9434087b105ae18fa96fc29d0536022296ec7c70f121bd43f852db81e2075a957d2af0fe123fe4b588fea5b305b412492d781ea022245fc8c3117d4b5645492d392aa24da936c6a724da22ea935c7c3072a49aa141c28d050512d630c892511be18c413484b4a5a3111432b52cfa42e25ca966c7c3070e49aa939c61b24e54b2e35d87430ba14b26217864aa58f1b5c3ed52c584920cd2961c51d0a0d4b0624584d2a52f11cc04449139226252494b52bf8f96479c1aa91e905660ad494652bd838205d442e885592de215295dc8632573208c03451e78f961b0c12c825b23cd4ade43092b592c622ba459c91f11654ace32a868e9037206c44152b18db21c22957c73b069d25364a686a6a55b1bc43f7528b8f961d1c15982b52516174a4bac7cb0b9a1d1c1ab4811902225d2488c98312214aae3e5825b06a94aa636b86f30e114a9e1bc87cb0dbe17943ef520b8f96482a950c6f10fe916b63e592a08b5316a404285aca4c31f2c1d087f6911b498444652a581860a7a951c24b053d4a861d087f48b271f2c942458d8b261ce42c6529f892e124c018464f8c36193a94ec78b0fdd4a6e120823b0c7d4a66311862704394a5e2df87230d4d251e40d89470d4d4a563538281129225dc44752938fae4a4635389731306251a40bc81712314a3e4bb8912a51b126c945c4990061485690a8912a51349dc4c352878c4a189c01852858a6a17ec2e9528392f623864aa88e0a29708e4119914aa50314bc2eb85be912b18843b386db0c7d205630d86a7129220444478933130a0a1c32784ef0fd113b630d88b71176204440a888f12662534143864f09da1a9a40cc819112949c63df825124e149fe36686a690271efc3f489871026229c4c28811116e095c153925f067e49f61e08300a4f7193493cc89124ef25ac49a527584ae0a02197c32f0d4d49ce217864e920324dc4aa8900a4e30e44146925f8fd2497c140526f8d4e245c936c955129949ae153833ea4d3095c1538346a4cf14b42b644b18b7e12c4488898311bd499623885b2a4c72444930c98312e5224e4aa8892a4bf224c4aa8988a4bb0414093525b80a2086a458c31b00d222c4411c953104549661fd844885d7010c04f84bd016d0b86170873305d5495e028823d043549560a780fb022e070c929c84124a325c442f417b8a6a17320bcc17b001205e2927c0d7037d041e08481070e914936156834e8af715cc2bd8748a49700fc0b28088a4931954236923aa48f0774101524580a610042458446a3cb4794921844d089613dc1fd84d2a487119c23484d2a3cb13fc8f2523b80a248ea920c051047e022291fc48f0d8948f64b88896a477087c017844aa473014c2368088a46f0ccc195876505d148d61ea82d7065548ce0be818305d121be4b8886ea45b01449165231847601440ee821ea45f014411f922d843e0064044522b80a208f411048d392de234a2e1c7bd2456170c1a089110e32206c4b987d6a4571ef445a88bd1036205c4b989190b82170c38b86950fad48a63e286db0ece1f6a913c32706520222912c4770111488e3ab87bf0ef214b4910d21f0fae25cc40d88b512ae0cfc3518728a43f1a4434b921d8e520cfc90dc95b12d622e290cc07d0b55485e4c188b4a42b20444c2453b8a76174a909c43f006147ce30c875d0d9a47ca908c2ad05d1483e488852f0826206c4798554a41b188431e520b86a20d4c39986b10fc148260f5828904d9481e144826ea40b1f2424785d0a4070c84172520188e21eba8ffc41b006147f63e485350bee12542e551fb8f9214d42fb84950ba547e64c291f792ee22da8fac2a5067d47ce0f98630a3e320cc4b788e6865f25dc4a4432d865e020c19651ef8f8214bc2ec85bea3db0fec2338763084547ae4c18980a3d317443a38354a3cf174429dc53b0a7a00c28f2c401089d) (ReplayFast.packedGroup 6 0x30066058c3f1802311c3bd82a70dc61fa418192e9930e48b64b588a69f231f243e3873f0e6a4be42c8860b1f223f847378265187133c64f282d70cee1a345388cf1245a4ba297cc73f0e6a17a42c78db899e30b5c35a870f01e601b44f286770d1a33c2974c7c7011249049748b7ca45f1d744adc96b12b61ca2916c06f02d233c281fc96312113b2642e8e2d92de20ca6ffc1c11be324246e5c96310c136f67168f6c9b731f243e38db91c1a372c2f58dfe9b7336f46dc8df09b7b17b42f88dbc9c5b0f4c7f04cf18f8e1f2c1d292f11f923d4c1e98cf085af2794346834314e21cd4396922f0f660b5c03e8329053d33c66c78c6b042233c2697ce2d1a5e0e546784e2d87160e3c6734c9f8eee1b8c2c88c9f0b1d35563bb86e30a12141c64fc5e908521fa4944864a85af1a3433b87350e5a1ecc71687cb05ae0f6c96f922b15462db45118a7d12270e5c48942d78d1a19dc39a872d0f6638b438387cb193e48ac97482d71aaa34bc6318ce707224be216bd22b25d2022407380f101da033416b922d1b1e33c41cb92f885af1f1c3e583a5057218a41c592f1209641147a98e571d2a012423083cb02ae00d4046901305ae0b647be8ec9044e01a440f897110562104057811f093e104c213903ea5d31f1c3e583a516da288c5668a7d0722244a64fc7070cc218643dd873f0e6a1afc35a87cb193e022491c804f009a2a8c5b68a23159a29442c885070dc61ddc1c8825706b60a945938afd067e4b24654d2d31175327e31487cb019a03c40738383041232a46978c0b193e07cc1b38f7899531f2c1c192ff182e32a41b092e8a5ff1f2c1c18c3906ba3d3c812902b1ef23a4c0ab8461007207c497ec04525f701a4410896325eb21840e04e2d8f8e2df497a92df0f8e1f2c6ac8c891b260e247168b7d25f2348297ac7c7191238b43e58d59065248ac6c98d21074a0e2448952e983e63de2917c7c7245e3882480c77d0ada240432548e991d24b964b8882aa5c3401c1e88f68a45f1f249178e06a4bf039c044522f93ca1c1c33b868d14e21afc35a8e1925c2169c6fc85ed0eee1b8c3e58d4b05121eec61c8c7f04aa0e5c917925ea5c32d3c04480e725c217a42f785091b894b865a792df1b0e31fc61c87770dc649c4917c2111a2548b696f8c6aa073169c80cd2df07493b160b58c9d81e2022262dc39718b527961a18a710e6a1ad4396870b0e121ec4970824901ea27945a58b4f0111279639687350f621f1c3e589e50082406419083e107b63b146968c9d145a27140f98f7ca0332aec3fd8b529d8b010402190391ef218ac80c4c9d8f96327469689fb0732295a696c36506c626fa64ec7c70f9627c41b28aa493cb03d439687350f62092497087c70e7a1ad43e580892482008402986591a5a327419083e107b630546c58ec513c93f165408aa70726289a762c7cb152a0d944f04d8b953a2dc45268a7513d207cc1b18395229d34b63e38cd38ff62d5a64ec6b50e7a1cd4920865904920224604cac713971f1c56887cb150a28041cb83a514ba244e1088fa4868729c439e87350d6a1f2c3968343245e244c340870b0e1218f43d8863f049203d40218089248200840298659182a302464e8a85158e27941b289ca993b1ad439e87350cb2014c3e387cb193a27943fd8b70993b0dac1af89c698131ad439e87350cb2014c3e58b6d15462b3460489e4982b0924190820098130d744f749e5a0723e84324901e922729c435a89e51226092454cc68d0e1529c639a86b50e5a1a2c3848a1988ea1eba489c9e5245e0d0c7e289131b161f1c3e58a1925f64ba414e92f507b64b9c1cb90129433286414e8a7092273f144f2922f06861ad43e5870f0e1619dc3d68e13122629c41908a991812327254cc36319a529c669683651829286650c8ac11586022250cc3211432489c54b8363148d286654c83631491244e3e392e5122648b47d08ec516b629c41088a189d8b40ac913924b00863b1480c8551161d244e3e392e501e6244c1f652f381e602227e2ce13075e4bea4f2d22f06861f1c39a872d0f621a3434589e51fd24bcc1e783d11f8a4c147a752f3a45e1cb439a87b10d1a1a2c97992fd1b172d7c5b092df1b154bf63e3930325c94bce1a1922f0e5a1cd43d8868d0d161ad438792fd16be2d846c592f3011127961a1922f0e5a1cd43d8868d0d164c2497f89e506c6384a984c7c707920f2c1e28fbf1e924c1607892e70ff62d7c5b08088a5ff1ad43e58d2d15322a5c97492ff011127963a086b50e5a334c172803f13ca2d846c5808925be4bfe38792f381e60fc24f2c365182a00fc4f2808925be07541f84cd399a60d945fb522fa5c21a0491752e18e6a1cb43d7816d0f6148be1a187c71c2648bc19492e4a45f1cd439687b302ce1d0439682e5198e01dc04187cb041248bc1b18c0986da3022917c7410e5a0b947f48ec51ef20afc66343438f921f1c39a872d25c2384c91787b306864bcc2d3816b260a4bfc7008df31bb217b42ec8f6d1ed2182c28e85e6a60b1cd439687b30f6219dc345868d0f8e1ad43878e150ff64c146c052f38e5a1cd491787b10cee1a2c34687b325c2384c3e386b525fa1c3c98492e70ff64c1456092f2a6130a7497d52fd8e5a1cd43d886770d161a343e3870725ca4c0407983ef1227244c70a4981808e212c0964343a45e)) (q (ReplayFast.packedGroup 6 0x170a4e5c7c71dde014451e8cd313953bbe39a872d0f6618a4044924b02d2057c75a8f631dde108c21384c11ed2153c1fd8ee51ec61cfc39a85911eb615a46e74eef9d6a3d8c7ab85510f8e3c3a74ec7350e5a0bbc3d987550cee1a347a14b1f81ba0722580c03b158f15446de8119153b241c526c971108128f65b887fb158d286e3e487c70e7e1cd43e583210652489c91c9241009e007c2c88127147a2a745b88b31162a2c8c53a8a1b149a0a9c1c985d906c6488a51ec73f009e1cd42c887c716022ca4532877714792c060268b011fb23a947d9907104f210bc5034b01809a2c047e88e9d20ae3b447d5855104f2282a580c04d009e15a42178eef1cf23bac13c8a06947b1f243e387bb0f962c045948a8d141e2c7c51e85d90a5e0e5c153836324413d0e3e487c70f761cfc39a87cb1dba013c02880531686164450a8a6d04223ecc7758fab1e2715a45904edd8112489c1928edd05ae3c3c3fd85d91c113b767878f131b12360c6958d7d194e33bc3bb852f1db93c4e3fd83bf079638246a68e1b199e345429782a50efe4882787cde11d131fec6b845438e6a1cb4538834313ca025c17787b30e0e1d5433b86290f921f1c3dd87cb0f1e03340798527084e179c678908d20c63f747b483d31d12150c2098da31aba36a46998777064232b467a8edd854a0d8c1ca92209d13055c7448dbc9d5338242ed8da89d1324244b189909cdf182c7374e75905648f414c4e6f996641da735c363180d39265fd8363181936f622e85a29b734b9440f499190c20722177c7070cee1a343e487ad05de01b406680ef01e603a429385e719e24b847ee90071d5239ac11a8045011a264411085c29b274264678cce71b25264614b889b123e20ec05d42ef8f5a1c1c33b868d05dd170e7ee8ea904f23eda177c7550d921f2417785290bce18a421385c30112058467889911b271f24697cdd50bba367a678cce71323418c110899119ea104c67f4ce78bb617646cd49919f6e3c3c17b90068b871afc35a804d00a601bc28685ab0c0a26aa177c7c90f8e1eec3e5851d05de2cac50a8b5716862be454a8a6d072e1bac3bb848504ae084440a442d81f204b2177c7c90f8e1e3c04481450b4e05ac0b081670c161134659900b1fc23db47898edd20ee10b46de899107de0fc41c282ee885b380c6dd842f1bdd0bbe1ac8037008e037411a8cb30f8e1eec3e58cd905de36d46db8dc11a721764911842d054e22c2177c037090a0bbc6e78d3f1bea176429787770b864884152925485df011c217842b1a8e376c45885d905de488a66ccdc71bf610bc70d4cb38f8e32cc661ccc31b8e17ac6fd4cc38bda17bc6db4cb38f921f1c644ce0918b736ec2f88dee985f1f243e38c019b1235f42f68d7a93231f248058fe11eda3c4c76e9077046a0374023803705ae4264260906708a622c417b82f325e10b5e6be85d91ae1025e4f286770d1a19841a18a710d6a0b5c3878c01012e2642611ce071b4e175c6ef4991985e263e3e387cb074922660b0813a812f0ebc39a872d0f662d3c3148c7f012e03a404481450b4e05ac0b388990f921f1c49ace211c0e17b46fc48998f92226428e84fd084e179c76e90672132154c6ef489981d21f243e380c90a52182c045809b093e3f847b68edd1cde037401b827d815e06fc13ad2511055025e39a872d0f6630bc3e387c9169e08841d786290f1e025c44c89350112033407780f30a46149c13a82791f7e3f84308860b035a15e4777842705ee09f213ac0490f921f1c3c78e7f1d1a3ab471b8155045618443058035035a15e473c84271d3a0bdc13a8e98926b01243e487c70f1e05142d3816b02c2059c49a8e7f1d1a3a2473c8ead1cea037411582f70c1613dc01b8d1d1a0e3a7421688b0926b1f243e382791f7e3d0c7f08eef01a2182c27b82f70a3a109c13e48998e6a1cb43d987c70f9617a444c8db90a4602240b5816103660eb244cc7c90b4e02240778527084e179c49a82791fba3f3444c8e48926b38dc7548e99113312b46d3427d80923efc7a18fcd1fa208ac0aa803b04eb114c45840978e6a1cb43d987c718463e6c7cb8e85046a09f413a8e210f92381c3dd878f1c32034c02286190eee1934499893512ee25ac4a489870fd217bc401898f132225bc4a98833113202f414c809724fd30be39a872d0f66308c7e48c2f07de05ac0798089009a014474a8fa504f2288a617c7350e5a1ecc6118fef1f920f3c6c34c238f8e1f2c1c28c23185e02240b583ef18b530be1c280f307de3222600cc2f180132263e387cb18b734bc6c98d59070e3482617c7c70f9630bc62d8d590732318a62dc39507263222617c7c70f96339c62d8d2098471f1c3e58b7d15460e5453e4c0193ca1eb435a82d70e1e19dc3468661068629c46788321065218a41048c010f962a8c4f78f7914a1300631482090c321f1c3dd873f0e6a022407785231efa11346118c01025230bc6618cdf193e3362617cc3f193e311a611c7c90f8e32cc6618c2f188e17bc6114cc39ef24bfa659c7c90f8e337c66185ef19653df639f87351f2204a460085e90b1636e2600c3070f8e1eec3e58c0125fe3de466f8cd90eee4be27bcc36103e63de41ea8f7ca5ff1f2c6a552f9992609543e387bb1a260c0c45288ab12ee230c45b898d067e0d8466f86e30fd1324e15282a71925) (q (ReplayFast.packedGroup 6 0x47c405e4c0980fa1f1c3e5901896531464975806895ab1a343d68ffb01be28bc04480ed01ce393c7468045011a02f4419896f10ba239c0e080650a312ad63e58c69151b35ac6c48d831a560e5c6aa4a2f80fa0a7a325c21d0686279404b82ef0a861ad438786770d1a19843148a710e6a1cb43c783af053a4b7c91381450f66165c2d3816102ce277c3258ffb01be0724431895311da146428b845b093e109c7f949df8c521d04396820910830dec172464b8e821cb4173864b1e0e3b547c480f9006e20ae15f8231063a22b44b88841022d192e06f864b105624c628c891991da254c43181c69057115422d8f8512323e02325c6290c321f243e3864b08aa116c41582bf197e333c6608cc90a661b8c2f6890090573b3476883fb0845192e11880390a3223ac4b188af10420c7403481f313bd09f6494896b12f1087613e821c89c3057c044427d89be0d0c4f2809705de150c35a870f0cee18a453887c90f8e1cd435f872d053a4b7c91387b30b4e11343058cb3126242142738ead019200a404d842309ae179c6c9421d89be29c44f286b505de1c3c1a180970a8609f4270864b0cee496482d872d0e6a1a3430a8f5f089a157c224802f00521f1c3e5878f105608747d7804920721ecc83e815708ba1684482896f1092406409b81651e0e10b476a482b9ebe157c3c79045077e20ac75080d1145e41f42bc857f037128be0ab845d038e37c42d044e194e2137c4f286770686025c177854304fa112401486b50e1e1384415c0e70191138604b864b14e20d0c30c89e5012e0bbc35a870f0a8609f434684df0cee113427080df0abe19843e487c70f961e3c41585790b0a2a343fd8b551a9a38245178f0b1e6205240b881c10b8604b2517c0df08c2055c5174a8d8f8e1eec39f87350f9636246c18d2b193e24261cb8c6890571cb439a868d0c2a1f1c3e581b3036e04dc80c464b8f8e2edc2d1c7fb17bd13862d184e08c2b3b1448987b28b471cfc39a872d0bd213ac30a87b30b1e244c0af85a28c2b3b142d385a3a4be39fa270c7350e5a13843d98ec50af23db2270c55f0f1e1eb44898f631eda11842c28ee5008e05342d0890512de212409681011e3109f626f834313ca025c17785430d6a1c3c36486770d1a186453887c90f8e1cd4396878f0c96012c13e87b3122613842d1845509ce138c4848f631cfe3db407386150112492c0d581451d6a20ac7724a3d920a283e4b7884892131cd439687b30b46138c27384df0eaa1f243e3890901ce182c75649098e6a1cb43d987c90f8e1eec3e58edc8b47244c025878f20fa3d7c22b81570b460224925815f1daa3c1c415c5690b4224144b788490859168e0ab84570c52033407680e71cc63a8401a808d0382217c430897112c620ac48480af0b46127c209842720b5138653889e50d1a1ad4177870f0686025c2a187350e5a1864364864b04fa1ecc489873f0f1e157c2c8815f0112033407680e709c241f47af845702ae1684484896310c213961778a7113ca1a3435a870f0686025c2a1891303823d7a270c62908aa139c7528e7f1c6e055c2d0890912c623ac28d849f0952109c74c427d8cee1a343e487c70f761f2c3d68ec5147a169c04480cd01da039c507827d09ce139427084e31cfe0f446958f0f18d235f48f7825724dd09f63e48f5f1cc63a841e88155006a023416b90810bce127c13e4a3d89be1f1c66c87fb1af610bc6c1464b8686279404b82ef0a861ad438786770d1a198430c8a710f921f1c51e87ad1d8a3fdc7ad83d11b0636246be8f0f0dca1ddc2f7848523de192c9698916947b0bbc836834313ca025c2a186b50e1e1a343148a710e7e1cd4396878f0f6641c423089131eb6037c0ab8a3d0abe16442d0815f121202244b180ed11d6397c28d84a9093e109c82b4a3d89be24c2517cdff0b4124c63e487c71cdd244e0b48c9c8a871ad438787550d9219dc33086190f8e1eec39f87350d7e013c02680530a0e150c1ac89130f5a0f842c88a2f147a1b94546842f20da41c43be92c91262260c49289730c5a1f5c20485d5094e15342698ad492b325dc4ac8728951b2ca43fd8ab4945f1f1c5468afe92271afc02686b500a6141c028804f0f8e29b44898ef31e0e39e47818eeb05e2139c77e8a2f15fd2a363fd8aae92271afc02686b500a6141c3e387cb12262bfc5448395151a0bdc5178fee951b1f1c57f80511f4a28be3fd83d7155d244e4898051009a283c17b8faf09ce3a12507cffb09ce3a32489c05300a23fdc17b8faa8a871afc02686b500a6141c028804f0d1a18a42a18913204a3fa47498fa1203e3be417b89c789ce2982489c0210e821f2c396820305c62a322a1c6770f8e1f2c3d685431226271c55387fb1509271e028835f1811244e39f804f00a61cd42c886bf009a1ad4283902520563a4c80f8ef909ce15a457845438e7e013c02987350b2200843e387cb06420f6c60a8d8b1226150c507902b203e15a477c45438f8e1f2c55389c714b228bc4fe839906da404a177c343012e2794538854305dd2a3650789c706da28ba507c36306ca2702489c0510f8e1f2c5948a8d14ca244c5074bf3943630141b18bf294370d941b68c96939707042e1cdcb10990bbe39a872d05de1ecc38387550cee1a3431487c91d3a272c19492272482013401184231436147450a85e719e2) (ReplayFast.packedGroup 6 0x1c3c6dc86c4929301ac03c8019043601040218a7f144a2d8c5b783a5154a0e3430c86e70efe08448bb914106be095c31592cd195219321a5cc2f0f061eec509806b0de201e400c821b1cce010c10e8075007e01045568a410eca0ab4174834b053e1b14385847d0cc22d0459c86c90c321ef4373877f04221934499897712921a9c12889dc955b00fc0208aad145130be01f804114a62ab63b28c2e80372d2c727801a95371f8c03b82b900f20cac0358019043600fc02083a50ff627fc5418a5b158a0e5c108916321c60afc8a0401b80d601e400c821b1cce010c10e807700ea025c00d86bf0f06397a35fc077057201e4195806b0032086c53f8acf144a2d8c5b7838d05460c2430c86e70efe084435f83010cc222ac32688c31271006e03580790032086c733807705720cac5a58043043a025c00d88a714fe0e945678a2516de0e3464f4a578422458a453c7bd0f064ab43dd8385074618244538ac113fe2a0c52d8ac5155a1b241b182571b161b9c3bf821109d9229e509836900ee01e43ac87bd00ea00fc01e807b114e372c52b48a792e6229c4c18a73153622d412b92cc94af1ef43eb86c92601229e4bc897312d6260c45388b51b16295c3bf8211131d362e12b91f4803701e45a58043043a01d404b829f1be21e0c95686f10f76006c387449d942e27e460489ba803700fc01e80150036362c1a581930d8a172427a84b9093937c66f88b629ccf19dc3c2864a9cc7393c5a54e5fa55a1eec0d381d69cb739041058e5785120a02727c7fb1575390633b8e378dde1c2a6f8c6c90eb21ef401f803d159e28944f8836904a20a340f9826d1116230c4bf87d71b9717540c94db9897214a26c9cd93054a2a426c9ca911426095c19f4d8b807e00f40c84d558aea1d222a1c03f0082150a604c1f31811349610883091f3133c615282c499b30adc3a44cb38f86095c1c9833e993f08441849162993b4b544c74c97807e01045464c51807e0104617c2ad06ea0ba2604c6cd0c321d741b382a3061218bc581c2c515ab24ac4aa88a0956b09541ae92cc951b0c841bd82e094e309b44f2c92912d6221a4efc64d19520cfa177c28d05dd263e15183090601246635c870e91cf224c45d48afa4361ca2142c6e70efe084493d8284909307cc7bb4833844e3eea415cdb900d11eee37887f08e6b07cc89f46bf8082010c89e916b0c564592325c6ef0cb10d0e30392ac85df0944140421d8c421d8c340863c812f025c5a5821d012e1fec3e38b52843b025c01e804313ca19841a186bf043a136c2ea82ef1695150e19082e685df2774364803f00821d04396854305ce0c8455d421d8cee2b645a586cb0cc218643e487c70f761f2c3aa821d05dd150e3aa86190f7629041b681f30fae09f431744e592aa24aa177ca8b13a62b4c58d8b1316060d9412a86e30906176c949421d8eaa1b2401f803d0082010c30c87bb0e821cb420985dd0c5a396c7668f81125225ac4bc87d706b209a416082e9137d025e4f2868d068629c439a86b50e5a1e3c04b82ef0e1e150c30a84e5043a0ebc14e92df244e05143d98f4902c2059c7728eb513be00dc07c882b1e750876177872d0e6a29c44f2868d0d6a1c3c1a180970a8618542728f5f043a18a43c788490c963d245178089019a03b4073898f1c8239fc15c8045011a02f441b883312c625bc45788e70a32019c032831c8c9719dc34687c70f961eb4325808902be3b941d289191ea5263e3e58bf307063d3a48cc7c70f9648ac79f82fd19e631441cb8ce090931cb439a868d0c2a3d7c33b87c70ff621241dc8f490f5a192c044815f1dca48ac79f82fd1a29212639687350d1a18543e387cb25ed192e06680ed01ce325c7208e7f11ce0234022891889cb08741a189e5012e0bbc2a186b50e1e1864538864b09ca2b5442483d1176e05541e8868d0f8e2a344c78d88951b19dc33087c70f761afc35a87cb1d4203440e3885d12de20cc0228a8d0181263e3e580e70112169c6178d2b210a06bc63483972089212653883430c32279404b82ef0d6a1c3c2a1821d0c96139456a815507a2165c33b868d0cc21f243e380df1092039c04485a7185e35ec6c48d7d1b0614cc371890108aa24c2424ca71068618644f2809705de1ad43878543043a192c2728ad507a219dc33087c70f761afc55a44e58c960874396873514e2279434686b505de1c3c1a180970a8619dc31487b31812212406680ed01ce139464b88e711da25bc4a9883310c6263c7338ea5008a023405e498f82ae0722272c6b505de1c3c53883430c5227943468677012e150c10e864b0e6a1cb43d9884901ce03b4066907d1cc63a840ab8045011a139442e891992de20cc05e48498112057c0a2924b18121e3c48c907d1daa3c1c07c8c9d01a23a844c790450386011c3e5885d10ca25bc48f8849132604b409588010ace15a41ca908520da14046924c9d82be3c1c0238145131e41140e3885d12de2124096812b0abe15a417e906d24763eba48cc089028a037c48c8c978a32145c230845508b6127c838905f07f61082604c3bf18123056073829e9043258c410806898131f1c3e58c09011205141d2904b1d2a411423080d50a3223c40e088c110cd30263e387cb00fa305460490192089305603e87c70f96406474a4c0981da03340228c092096395c230808d0a32)))) (q (q (ReplayFast.packedGroup 6 0x32602680c88cbf188c32f413d809e04f209fc04f027d050e02781428283013c0a040cb809a032a062c04d0189031e02680c6816f00f405b4127807e049a09dc04f027518fe310863e8c871884321465d8c46197232dc6230cb5196631186588caf188c32b420180820802104c041041108160208204840f010410344218086108220fc043083d109602184248847010c21144278086109a1a7c7cb069d0d463e5835086a71f2c1a943558f960d52320c6210c81191631086448fc31f143f047df8f8a1f7a3edc7c50fb51f663e287d89a4b1ef46924b638f7a2d8a4d1c0411345087636a821c9cf31f249654e6f80a24a62733c04323d9201640280129cbf031405080a381461b12201c44b0c4a100c3a44e4f8e92043c6e54e0d8d7a096c12c87491be314dc29c80309b971af46e54b0182a62c026e5c6bb014a4a1a6dccdb9224a0f3c8904db987a20f4c8c24c09861230240f9914d0c9244f2279c4f3080310042244d938e5e1cdc3d74d258f821f0c6a14c9f8ec6188431f87b1048a277a642c7630d021eba617c6cd03e609b25b1c7c10f7e3832567c7870de6188c33b92d094a7294c029858c958f186430d8e24958b37142f88df8955b478c8af862b23b518f63b192010c792a6e3c3858f0e621eca546c6eb0dc63212529c7870b1a163c20184488f7337142f78e068f6f1edc39587b8946314e44fa4a2d82c2057c3d949f58b4e16424efc7af0f6205b419549bf8de6122c28449a380e20084102499ba196474427391ca932b1bcc28e870e92571bcc291870e916f1bcc34585210e1101ae19082e08037006c01f8041151a01aa45ac397072629fa458c9c313760e4c4e245438c361b9c3bf89be8437279c4e189bb138a186c373877f0422095c4ef406b9482010c10e8b391696025c00d85431336277449b806b003201e4458821b142627d44ff81f3008224ac8a048b1812e2d2c00d8543133627745098097126e22c4548839714fd22c612881f30c322d2c36887590036268c1d787bd007e00f4019804100861e3c85390df22b22a441528d8b116a260c4928883113a25cc45b862f04da0b143eb86b7046e117c14781510baa12b445884db132927d61c983991549266e04b8b4b0036150c4d1899a937f084432649a39a5a28b41b689c49337150c4ee899b1481267e0a888b09337010c10e8b3903e60e143de8a911b260a9445a898313622c2240dc81b1169150e4cd8765055a150a4cdc06b00f2006410d89ff008200f4021821d133624dc534899f13460db44fa8a5314960e64108914104d242b24d1c03f008226ec4f889bf13ce0e6410891410582438a4cfc06b00f2006410d803d0082010c4d18a310ef6267c4fa8a4714961bac12883990c3208448bb9141215a18ac132864d24f20a024cfc06b00f2006410d803f007a01044cf8a1716b20e64108914122da42b48718265057e45841f09162933f07cc4cf8399142528c60208a2514a62d8c5b781f31461268e4dd89f113ce0e64108837122d9267e0208371229d266e1cd89a3133627741b6899e9337010c10e8b3900f20064035821b13fe277452081f313352a0e30c8925113a18bc1628661060e1ec24d8c7550d9218643de8925113a25cc31882c90aa61f5a4cdc39b0082266c4d88a3184220dc489f49a38736268a4ffc6231ccd25262bf85aa926f1e0c3dd48b78c322494441862f04da1984144870a914f452487882f7227d2226162826d0d7f22841a5c9551111006e5a587bd0086087401f8041012e006c39786230e8a0d2c45386bf158227fc5418ac5116e28c4364875505d20b9c52d8359060e0e4c15382110efe1f5c180922d12f11afe39b86230d7e1eec3fd89488d7f01e439b807700ea01ec1d283a3255a069c0d6930100d601e494c8623007e00cc02080430d7e284c534892b84222d02453c34b00361cdc3118b4b0086087404b892b1536252495687bb114e069c1d1492b8eb21cdc3de8ac113fe2a0c3648363116e1f5c4b98983116a362c1c283970f762b3a45bc6bb007a010c2ea84db15521774558449d890a47ba1a5c06b00f2006c94c862300ea00f4020834b13fe2b1452d829f139208447ca8e4504ca3dc21a5c01b0e6e2d2c021821d012e0d2c3fd8c2f0f760e8445b892b093a372c4fa492b86b20dac6dc89be893b1fec61783a1155a01ac03c9299125612741ba8a469257005c03b806b027601e494c8623007e00cc0208043155a127435f821106ea292a35fc78f1d723e9c7b88f3d1dd23c74315814907a204045638fbb1f321eb47d8449d8c463e7c6dc821114950d2e00d8b4b012e1fec39b872f00ee0ae403c832b0f621984021821d093a1cbc39b8077057201e41958043043a188c35f87bb074222dc3d8866100d64a6430b834b14de34945ac48b780ee01d40eb434b8d920da43ac87bd007e00f40c985d50fae25ec4aa892b0c5e07cc4ee401b9696010c10e803f00d600640208079012e006c1a587e3193e1fec56089ff150628c430c86eb04ae0e5c10d8a5b074a399c3bd82a7158a08448bb91410c561934499893712ee255445b88a924d60c041ac830705c1327e64f8a311b970dd46dcc03f00821d949084c9f8ff60d2e55d834b00d601e400c821b1cce010c10e89490f064ab437887bb074618240d38075007e00f400a801900f201ec0c9829f04ba) (q (ReplayFast.packedGroup 6 0x1d5c7bc525186a20d4c39d86b90fe1493636591e2a493120c25952478f061d843d7523d87461fc27fbc5971fed48ee37b878d088a195a91ac1f30eba18ba910c2a312b5487e38f87e8a4370d8c4aa52038ed21f6a900c783070a1fc2833c39d06e6418e83190670fb547d63b087b2a3db1dc44ad51e98ed20df43ed51e583e60b122e0c52f0b81478e2098630a3b70dd485644f1890a1bb427851d19c1a0d528e5c78d0e91407e37b901ea2ef1dac906516b8d4216fa871c7590da2438a8b2c7830fe5458e04d8030a2c31e0c8a0515f8d9e1f5a2b7c5990add45363678f7ca2831d9419087b2a27b056c09d512584220a02890d2d50601438e1b687d6a1bf186c3bf895aa15b0ab41a84a1b8dda286a853c25b06a5426695d81bea11b021c04185b2a10b0a841a750818c361dfc7d7507d8eca480a1a0c2a7068141de0b08140a0e3228c394506d847e0882833c6a90d6225a2831c72b0e661fc435c834ea0bf08448b6505b82d20cca82bc2ad05c9412e0ae813aa08b293440e503980fa16ca815c48f0bc21742812c2ad0e91407e2228502a0330dbc74650138e92402e1ff841ea00f1e2437a87ee9ff71d7c4ad48eb918623aa7fbc6610f5d3fce0f082009fdf0dc495f4fe987f6111a7eec7890cfa3f743d74fe18e9e14cc2cc8faa9fbb1bd43c4846b08f2195a7ecc24124b53f4620a88d100d13f3636d87670fb13f26235846d0f5d3efe4b885068c7b1a1c31e441d8dba10749064fb7930a4a3c7854fb386b21f5a7d7c81712953da636d8f689f57104c7754fa582be04ea7d0c16d0b653e6e1ba83549f2f09241954f918a6616648f7856d11fe24527c4c1f31305226e40f889b052d3e163318ed58d963b52775c5d71dd625027c0c985251e25027bed2630fad3de636887d69edb201c41a4f698ece48327b1c37f0fbd3d7e3c187ee9eb718b42aa8f5791f224b27a9c37f24513d3e36f85df0fb13d261b992289e8703a40654f3f8dbe1f6a79dc6f91d493cc62f286df0fbd3c6636f8f0f8bca1f62785c5330bb63c1e24185be9e071adc3f74efd8486082277cc7610f613bce2978eef890a16fa775c5551dcb23d448a4299903e226c14c4edd8a6a172a76ac4130c59397e36487d69b171e0c541c6f90fdd28c607380ca943709444a245058d6e14124fac3fb0895264e402880e9283120c4a049838eba2a0a10dc8b104352056376881489db1bb427644b58d9a12d2258c7c10961204e1cb881292ef1ef49104971809a397a480c61b120114ee3e4853a8d271a4c90f463d8c4218f2142c61b050925be06f92ec92d71df496449698f8e4aba4b1c6eb24e1258602991e492bf118428c495d8f9647a209ac1351461255e1b58a1a92ab1f0c6c5442d808e10b21a1c7c70685244e124891292a71e1c4fa495182be0caa4a6c39324d125063e09280927f091491a462d8c3218b208bc037022d07de01c81f683f300e40fc41f5807207d220bc03b082d105601d8414883300ec20c40b1806a02c2056c035015902be01a80ae825f011c097412d808e04b2098c047026104ae023812a823700dc08d40bb808a02ea05fc045017d02f602280bc8183011406042158092085210bc049042d084e0248212823f00dc08f42198092086208ec0370239046601b81188867012c2194435809610d2218c04b086110e60258438886f012c21b464d8c361932442c9771109249e4bb892690d7260c43548259306209247dc98311f5202e4a9880a919b254c466487d92a621f2439c95310e520be4a9882e9247254c4a0483992a620e2476c95311d923664a988d89013258c40448d792c624fa465c963119521ee4b1887a909b258c42648c392c6235a455c8c31155228e46188a29117230c44543f992460fe2481c923120523e649188f891c7248c471494592aa25320edc96b03b524a64b58968913f25ac44f48f592d623d2490c96b12512306460892091a32304468494391822512487c8c1121d23c646088f091bb230446e491f923e250a44dc91f113521fe48f887e90eb247c43a494f923e264a403c971100d23264b888c890af25c442b480592de201243bc96f10ed1ca64b087289297257c39448c592ba1ca2435c9570e511a9e4a886a690d3253c353482792961a9a1fcc8c507f1076e43581da904b21a40ed4069904e01a240fc82500d1207640f8068901f20740344013901e004a405c80b002520364068012901320240094807900e004a768c98d0fd10cfe3e1833e868f1f0c1a343418f860d021a2c7c306891f5e3de87d68fd31efc3f445bf8f8216fa2e0c7c10b8117163e085c48c5f186431746318c3218c2200c053080113ce02984f29133013c44c49378f8e24da3ddc7c70f75192e311864a937f14744df49958db2265204bc7c5012d3b363e392a09d6b1f149634ead8f8e4ab2752c7c725393a8611d925a9d3b188494d4e99807e497274ac05324b13a4e3e4928482f71f240bd4e8d8f964932742c23b248d39fe1209248843f014410f422380a2088a225c0530895113e029844e8893014c224444780a6111a226c05308991fce3e387f28fe31f1c3f847f58f8e1fd23f7c7c70fdd1fde3e387f68443014411042038082080a2e7c7c90b9d17363e485cc86af1f2c1ab45d38f92174a2e5c7c90b9517463e485d08fbb1f143ee41e98c4e07a2203c625080d) (ReplayFast.packedGroup 6 0x3ae43248ecea89b15a478a4927924e24ca7f3d44d1f860f347f3544d87860f1c7de52e181a24b82a25cd2b28930e541c58ceea88f0af47b98fe705823afaa22c0d11d3d510e75981531ec151064698432a87f051ca1ec0f9025550ee1788316a84f11d42d95423a84641a422d90869067509c4198f92a8730b045f9543782ae053c76b543581c650ce04d80c4a863035ca17c08f01594bc6310862725e150b60b385b2a85703840698e9ea8530b0465d4c8b85ee322a15ec2bd1d860aec75b42bd857a0afc7bb5427846608b47b85425807600e47bf542388c6117c82c542181ae037c730541f85b64f827f1d41f1fc608a47dd541f846e08b47ca53f188d64fc2a0ececf0ad23ac2a0dc0fb16010cd60428087066950662dc8f0ca82f04b451e859ca82b035c04780ad04eb09d40e05413a69e2172a08c4a70a9a366aa07c30f191d4f86310862727c1503690b889ca8173fe47f884a91c9950263158f54a80f0524096540582da0cd2a01c04b008e3c026e9c6210c46374c3318dd0a8031cdc3a186230c4a16442c784f708914ffe2a98cbaa7fb4ff43cb87991ffd4ff6806879b21254fee0618508a7f31884313824704093d6e36584131eb54fde7aa85511ec1031e27e80c6a7eb18843128422a7e7247c40f53f18c4618942bc844a993b1dfc1c68543042232729f7c2f71dc54fb67c98edf057e40329f5cf730c563fc29f4c2111f454f9e0778528a7cb1a2c3844a198e6e1cbc23b8a189f931cdc3978fc8a7c717c45e453e1848a081262dc7e31986316a9efcf471e720afc75953dda7ba3d1c1e78f40a7bb0f441e98fbca7b741d484785691e214f6611e821ea7af093419553d58e5e1f629e9c7670fc14f462f68d3ea56711b49594823904616729e7c8d912154f36236868ea79705842bf813ea79305842bf846b0b5d4ace12092b2a78f0fec21148cd919a242a9e2c5830b121d229e1c85f149a045a9e0c23f043d3a660ad8e98a77f0774100465d847a092c32e53bd856609641a74fd98cbe3f6432b53bb8c8a091c906539b8f064e6a9dcc0f301ea0fb28abd0b322ae09948c753b781da03d426b53b58bc24afa9d9c7050dfe1b129d8c04f009a06ea9d7d28b275a0d5a945c74725154eb6361825904b614ea9c1c41327054eae245851d203d4ea624785caa74f00ac10253a593fe39049d1823d27154e8e37786770e11480e1bb9202a29b3c2c2ed914ca74307cc3434713a5be1c4638986a90e2125ae30d896aa73f1d8475a539d8e8e171c8f38356a7370e743f8539985461e04435539782be0502945c5d309364a2a9cac4450f1a162a9c9c5930d860d5a9c8c4090c594e3e2478e92a71b090c14f538b81ea0a7a678c31319e14e26257850f0e114e1e33986ef0e1141c63788ea494a71e5c2aa493f928a2312343d2eb054641c233ac7870f5e19d434387b3049a18846c587f314a60f545168951127e0b2c8098644a70b139448b53838c5a12bc9c0c8e312594dfe1238208a6fb11cc213537b854621aa9bcc6750f694dde0948302a6eb095419f53738e760b8a9b8c0f303ad4dbe158812305c94db60b385aaa6d714d481553698d1a006c0445367984e30b42ec8c38821b042c08693658f4e1e843a45363857e07d29b0c15f0f561e949afc13f26bb04340858748a6b710c441ec8dd107913760ce80c489ab1aa435b84d689a3137435784d4897f134425f86c4a6b30acc12c8354a6af045c18b88b310894d5622983f502324cc420a53538c9208529a8c15f047e0cc29a7ca0f025518ce01a80db101d130e31984c308414d36988881ca69705a407292968e031c0437d86c4a6930f2c0e4534785b6049a9a2c6d50d1d4d0e3b58644a6832374429450b82220afc2a882e719751416282850aa67f1bd43fb533d87120e346745323a64621b299dc41511a220c299cc47708ea021c042833306561d943d753378256003c1095335a6620462999c6a90d6e1362998c8d1108d4cbe0b585b0a65b1164410532b8ed21f82265c4bb09961b12994d2d311894c9e071932581360322991c87704294b4607192d0a64318dc211531f81f2046298ec1e1040918d631a8204a6370f3c18e531981f6046298bc4f70b0a111a050c0a101914c56216931390964c465268118a61f16e442c530d90ea2112985c2f703b2085a984c3fb13ea19d421152f9811a4be2982d2e510694c0e3fc8d86a4e3045c938812ca5ff01f429440bf811a02fa97cc0bd25f220d242cc10102ee04b44268858a5f34b9405752f7811e02b40bb88551051031e04d80e3018d4a0624a85ff0ba5484e6f892810b1604e490952f184860812976c24504054bae151830905894b860a48517020220dc426812ca52f010c94b52d58c6e109a968c09b016d4b2e6ed85d91c054b2629f8748a58f301c1b58d4aa57717b47004d078eea1dcc68352af854e25da956c1010255145e04a80bc8a27144c0308516a54305a40eb48ef923e23ba94ed06f1f621924849529b8a9e046294cc875103d19c640f891f0ce14a4e0af8332a50b230442952819be2163a4fac46713e92fce0ec81f497e33b7c1608f9292af2fcc4ab835f06d22fc293fc15d028149ee07280caa4f3045c938ca4d109549a637587e8a4c71da41bb82ad0fb61ac41aa525f8546437a92ec30d058d457e3ab915ea4b30e741b892509ef3))) (q (ReplayFast.packedGroup 6 0x4d5a9b0c62326c13e463b98f909c1b1f2c706440380a6100a258c4830961204e3758812aaaf1b74aab553f88c254fa20ac4650829526e3e5949aa9630404a585477812a51da9e8d3d11a8155be2e392beaadb11bc2944eeb8a5e3baa7d5c75b1f55495601b9254aacf0a9cab355658dea5592aa4c4572a91047e0a8811ea5e7013c979469782a21a5aa74c0d529d102c606c80b0a8f30354a3c547b81aa51eaa39c45f28e550ee0a6943aa873089ca1c556b82925052a2ac0e728a94d2e126934aa6a708b49a9536384624d8a984c47326114c0e3fe930283b7187c0ed48258c3e20921fcc61d07f1257e070895eaa9f0584aa754d1848e5342aa2c4fd2a8955062369540840b091c10244c388ee130a27cc46d09f154761c0951c8c6b091c31a5489848a5222a66c24d299951f6239947ca9970904a654bf3844e2fca9a3c165268d25ae372896aa70f1b549c3531788d24c5a05fc0cf017d55a61218202826b1e1c09a442d828e10b21a1c78b068525363e1894c8143039c05053c788ce4f1a99fc47127e93fa63c4933e8d5b119c7f444f388d213ca04bc6ad012d3a860ee8ea09d2b119c74a4e8580823a12ab3c255072a0cfaab2c7891fb154c6158953099e31d4c678555daaba35c254ec1531539327e3408c9eaac71e0c756441d8d061072ab0c48f0bc2173aaafc7ff1ae155763ff8ddcaab752f432b5559984e1b346ec86d11bbe1b4c6cd85e51f99555e339938709824832aaac37f1d69554e3fd8de08d3f092434f555184860802aa7c581027d55364ac88a5060153ce20f94f30845552e23484f70899534623994d0a79f158caa493cf0b3955262b184e30861551e04380810406009c05b554583563d0a8bbc20122ee080aaa1c7630c7d028e07380c90142028a2c6c6050b19550632a8448a5ab11cc96a42058c6e081294dc0fb02a64a6aa9fc4eb0a29105611c81591041001e01d88cb1042001c20a411f857e047aa9ed2e529e954ee70487f91c0d54e61e981c8aa6f0f440e4553590ea2192a99c7870b2953e607794f8a44b1314a5e46518496489227cc65109f21122a98c2af0061144e4788512aa5f03d4294545387f6514aa96c4fd2a5703a429455298de6122c36c86c4aa4f503416355258d9e120c2ed84aea5e705749795523919a1052a90c78b0f7540963e59024aa3f0abc158929eaa3b1794995551b8db226fca8cc0e712e1545e23f84aeaa2b1cc439c87b2aa27189431187430e6e162ca88c46908911c6e38e871b0d4d543e5e486071b6d54365d586091a714f4e36d93d2aa171ac43f05509855a0dbc83e55078cee1edaa82c4e50c61540e29a85f90b955406217866312013b762fd8edca9ff18043f9531381f24c4aa50c45b07ea138ca50531f828e4c7aa7ed2b929f7242c2d04dd18c563742a7cc4c5016d52ae04180870b550c6618c94ab025553de9f9866ca907111ca41844aa9eb023406780aea9e71b7431f54b389c652caa78c5b90be553be01d845b257153b600f801702ce11d404454eb88d60222a74c09528f1539e3d287ab020d09d613a80ae818f06ac06354e588d213ec22354e391ba01a2a70c46f098a107aa6fc7970b41537643181c0a9b7023ca5b54d588ea5352a6cc025016d535e0b585b2881f023403092e5149a02bc2078118a9ab05ac0799498a9a74d0421a547182d651c2a68c6370d1d533e3d694c4919b23342ce54cd82da1eb419851f1a3e21462a65c655043d4f0e9e181c0a99321740e454c789a6308aa62c4790b65530e2398422a98311b4225541382da1eb423c85aea623504c0df4907803e005c23792f28b3f167c9888906a97f045c526885f037d52f61fd8467083d52ee2628528a97311c42d554b781b612a405754b5811e02ba418c83111e2146aa52c14f29493cee3c586031e7552ce22a8430a96305244e5812ca95f093404454ad89fa032aa55c8b310a150f623c84750e214c4e0a3931328794be606784a909d64be2a54c08d019e02f295bc6810daa1c2a18dc1bf256e0c6aa53c46b088d529607c9252a9470fd4a50c56b086126e61239238936f26e44db8088a93f1be43fa549d88ea16c2996c04b2659526e3b282ad0af5526600b801f01110b7600a801d01110b3616e82cd0e91525e0088009095a4cec0575495895a02baa49c0472131524623a80f30a51523e4ac89330c9d52363c387850895522e02583f51fa152261668204a90f093434754859b4238042ed8e1285bf049c16782df0e91520e37b8658a633053c98c5481813a027c362547f88ea05842be85aaa8fb18dc210547b89d602f2990c47326414efe11d93bea8f3139c05e547784f202eaa3ac07f010e02dc014841ea69b00dc9a6547387ea19242195471807a03ac044546f9192235279dc6f90fed34be1ad838912a9339e3018f3a9847339c6978c2299cf339c611546d81f6154c9aa543b8ad204b225dc0ef0976027c05b469781f60afc08b40b184ca02c2139c22b287509ae135869704e551ae0b0857d027951a60a48101139604aaa33c0fb02a6153c54ec119153a167290cc0812431519611381d903f1518e12682450c7d51860a3945f81f24c52a2ecfaf0b89516e29494598db2136a929c1c124a60462a2bc4670a023fa2912c0f52449515610f80270191514e23794518982107aa27c09501753b3e0d789709d73) (q (ReplayFast.packedGroup 6 0x58f63c585f90fe558ee2fe8a82ac6f181c3f9562b999a488468955bb99364884672551d8b3230aa861c6df2a393f5686186f11faa1ffc3e395bb2c5558d62119631805e0972b15c5e116962d3c6a591e71cf248fab14c3752769430e7ea87ff0bc2587c8618bdd1e9e3f343959637070a1eeaaddcf4f22171cc481550fb89b6149421150c39faa587c3ff86d92a3a2f727eac7ff0db20ebc3a8878f2c623f54b1587c10a5e430c196940f21f617943ef8fcd06b20de46a28c071a7e339464d861903e61dcc34350fb8f1e16a46a58df917ba344c2cc83a123420e3463f50c3aa3a56ec6a54fd58f1e1ffcb1885a90db20ebc3a887c31faa58d42f28fcd0fb21cac3dd8ead070a58a42979637035e06b40d3832d281e58e42cc87731ffa430c87d912922160344a3482a72b92256c5fa8beb117234bab1cccbf1be655d46155637972e2f5caba8b84ac6b1f0c3c785a9075e1d447038ccd1bf214bc189835b0b320cb46898ffd070e488445c895518fd3f563c787ff2c6216a436c87512a3a381c6fc852f0b32344c1878fd4ac6719843254fd59a2631fc1d78c39051a57247ea959b1ff958c636c83432a422f741c2951d0bca2e5c3ef8fcd06f22f5c5c29575175558be39787daac531b64703951d2c5158b61b38c38ac57381c6a085e506f21f7ab14ce070bca3f34b13ccc1185a55d470056258bf23a92accc60107425662b11c6a312b158863c5860724c1543e2f48def093a543ab0fc6012ac1517636c851d28b9587668195eb19f5586ea878bc90c062f4aa87c6092a1d56eeb058bdca49314bc20995bb2491566eacd959cac331474b0bc48b09ad58562098d44ac0f1b3c6d0527981f2051c93c55ad8b32581a1a0c7c30eea0e1c15395ad06810bee17d895a8887110c7ec537b8eea4deab09c471084d260640381471301581624185d70a5e186436584132c0a209a7f4c6091fd158462bd85a8ab6f14bcadb560f80860104322560d8bd216fab05c3a123b5503e189940e9f5714bc7d54fa1885e523a19ac3351f41582669985d71a81581e217856cac0b23d42aa560382ca049ab00c97b0826238425755ff8c361b942428944a3db186c8f65209a41218faafec0531be24f1408755fba97a4832afcc6bb0e91576e15387572bb557de23294fcabeb1e1c3b282ad1c1a3e6a946c2af251957cea988748abe31d5c3de95ef8a5a56d2351c6a30e4a0cfaaf6c4950b9d576e29695daabd717ac24e45c18bb21702af4c76327753e6e1568f9aabcf104ca8b55e588ba53f2af1c7850cad573620995ccabc31ccc39d87b4abbf1bb44a255dd88fa173aaedc78112ed576618482c690fb21f443155d780a2014c32f4213842621f44275535aa6a07e2957c775255d23a642b81748a2b23a428a55d5817a574e76481c084eb023c06b8274a4f349e409553c381f6053c9e155b58c3656d2ae8c40908fa029c26d480d90fe203266cc02d005e3362ae7d2770a853d5e7ab8630ab9b156c92481112b97029c0c855c98f860a9c55a8781115d10763b5841c86830e1c1a05381a7024922ae3c55511f2252aae2c6d306b61d440f9841319e22b5431855c38c361b944a255c18a6a1d22adfc6e5128d49262eb9248883700bc20d93baab7b09541ad826d0d7e33c2ad8c7512b61134621184d0ab77156c0538111033156b6ad688b90b8a1a844ad55b98826464aadbd5ad2b5556d63be895aab67248441355b18c361dc4abe55af8dea1e2432c55ad8f86245448d895b117e1a8c1a355ab8bae5642ad4c2a70eea3ebaad3c0b5016603122b7c7730add517624584d8a47f1b6491f500582220634163900511393c863e08f2128b956967f5954ca4431dd491055a3a97a1902ac9c61b2b2528be0418a2eab4303b405b559f8da62512acec249053d566e03f807d06654eb69d6928b06a907f63b581fcab330d5c35c86c30fee565e39c85d2897b12f426786c4ab2b186c3bf959384225532ac8c52f09061712ac7c86b1249563635486b709a50ff61fe8424ab170924199550baa160d520fec6dd241a07f431f557fa77655fc20f558987fa107aac1c3ab06a1190e31f864308ce0fec36e841ea9ef118ca7b4cddab0633741848d1eab0f059c093444380a6110c01855858d6e174a7dfc6b90d7a1b0c7df5005a00a4004435558386260c3c64a41b9809e01340dc4405880a14fa4bac9750d86173aac0d3bf0ca618faabfd3bb010e11cc100863eaafb1f042978958a3ff0ccc17345718f02186c217948f12960bf4481857083fb07f48ff53bb8c8a4eec100557b84ae0a9cabcc21111530c04140889311514dce3959372827b041409e528d8e8e0ac494685d281330a9c12b8985013247dc1a355778dae1eec39587daaaeb0d6c0f98103281a33c2ab9c367051a0944617519186120e348c853758f061fc272dc21122420fde3318542841f396c4ff417786c255ca081c2a506c24dd204cc989130e2514916895b01320c0408185bd07ee083c405885b02ed18be3ae88bb1172139444f862f0f320b12ab9c2a504aa0cfc45d88b90696227c3ae81f3185e0b14144830707d120563df8814a91f186ca4754938292524a9b4c68b26d1484e3029212a3a31f2c8e8552388ba548a207c14f081d167e0a9859ea917114ca45431982960c6216fc16505bd494e0a79252aae311a42d5535782a2) (ReplayFast.packedGroup 6 0x1fc43f986f90c19170e2e18130aab717849d4520d8daa4832a2ac61b2b7d503e12b8c80a50b0dc41a851a78bda2f4a8cac7510a5a16643b9902712b53e462178f90a25308f4a2a4fa184221b9c7d04fd5a6fa109c237870c9e071d9c31f45f3a50a17ca2e7c4950b9d0ff636b87d881530ff40548fd51e0644a41bc85e307021ff47e68d4d187636a466795c51c29173e2ff85ce82f717ec0bd51299e06592a892cb5716a600c2781c3fd1e060de41ba940f224a44a43ff90071872344c6668d0718fe38641518251051a0e343739578a2533c0c05483fd06f24652781d1a701520ebc1fe83830bc6556c89480a90b9a173c39c8f02a25302a43008bab015218045c2878f0b520ebc1fe8383281e0cb47ea87511f9a55d429685991ffa44a4ae48c8f2b8a3432abacd03070e58e2aadc3830bc6464a8d3c3fd0702469c1fe83810ea24494b1f87c32ab61ffc8038d131bf238641538ab50a5a437c45c555b815246563009194a57b0b443a45295a3ee1a8c1975125815241c62fc9070a1630944146912487fb42c41fe50058bc61f74398873325290ff6b2583fd2c5a4014b0591958ffe2f728c9d5030d6e58921fec3fd2c95462e1568f9b2b061b0c2c943fda34e1e3c1fe85a9075e1ffc63f8d131bf20a3418785992316566c8ca43fda00a02a49ac8fd5075e1e3c29a878b0bf2174c35786c30d6e12641aa8f9b24c21ccc196940f2afe0ff4b219192a52b178c1aa86c30ba1469e3ff8c38a00b1ff4802512999ea367429695c8a1cb010401f82e8a00b3f548028da91a9a592c61d92290dae38543ed95c50ed2333a802d005216302a4844c6d70bc61f7a802c7ff01521d443c792c71a9630e437896250b5237e42968599204e57246895001a42e040a09ec15b027902a63fe80a89d7b11143c686f71fb11a1e2228fd8815302a43a88ebd0d0e592c36b8c3b06f21b4c9018ccf245238540f991e3125e222cab98c808d0f3af4802900121121a1c800837901511a1e91485d70f823f543a886f10dae59943ed872b0fde4e242f48cc718660d9c3435089a002401475e80a91faa0ebc3c78cc106261bc41968c2d06ce0de436b92292cca56e470050058152498c800c7ff1d7a02a470387ff1a2630e463f86d309061f041c6828d04a23c8470c92dd07422f727f0c6ef06813d163c691d09e43186c373821125293af60548fd51d7a1ffc1bc8da69d7b3f546d480a90ffe369cabb83a1177d02a63fe80a89c9719843398ed51a8933c6339923a8f23104c66345458bda3f821a0c6732ab64832054cfd50ea242240548da91c1235343e0852f06820e046678c3b0da6571470a87670db632041528d2f051a22e4ade91ed03d6596470d43419c1214bc3e08fd51b521d449148e1508261b2c36b87db0ed2333c15283411a5e32021a0c619117622e4272895b0f2218b2054d0892b520d046a08fd52c120ebc3c786f10702326c189832d01521b5c6998fcd2cca351420991a681531d441ac878f075e0cb42978c9b062633941518775200a301c7ea8d330906061c0c78f2117560d0c2d48d3f0b3244a485890e501ae053c054811325790d06ad490890f860ebc3a8878f0dae0e04196940f0a8a14bc1a08fcd0fb21cac75687bb0bd20e1467885d727122504800965a99e33f546568da12aea30721a0c5450a5e3f541c0940f0f1e0ebc19687c306b21d442ea8187031a063c678848306820a94725876d0f161e2475e83871e8a22e44aa810317d53d163c785a90ea247b44ad8df50b323ff275ec78f0b520a943e1875117fe340c68785992b6a44a445c83bf0205392e3e18ead0f7617a41c285bf122a246c45f86a3020648845ff43418ea23f542978cf1281e1e3c1d7832d0f86323c5fa8775054e0d0455a88b912b63af47258f4501564f0a678d40f0f1e0ebc19687c3195a33d460e82a50eea0e1c1a08ab52c4622e445292210606392c7a2814904e9151636b8381281e1f0c1ac87511a1233043ba8387054e589c6168767156a22e444f892919e20b1c0f5863f0cc219cc3cf8e030a8a437aad4d0891faa1d4491496610e5656a4b048d411a6635149c4c6cb0826120c37886d71d5a17a44a0891709ca23849c48ed4ab531da4395940f0f1e0ebc19687c324523f543a886f10dae3ab42f496652cce14bc343835b195a331c64789410c3256a2343c52f281e1e3c1d7832d0ea23f948c986871282104cb2dc9151a1a48846634687a81e3f543a88cad19ea3684151937b0eea1a1c44e89650c56596c16356679b3e3304700835b2b7159969be842708de1c229c4c6612711598e45e88171281598675a9089ac963f542f38c230ea21e3c3ff8d131c0e352c2978bdd18720d0c2d48df90b324224ae45643977e104c5eb52c7ac864b1a327c2110c9d59762f78ef2acb319cc31f56238f8647dcb1153e3a7c62f4ab29c6eb2ca53f567ea92a72cb13f56b2c8fd52cba1ff46a68ccf0bca3f3470a8c3b2aea1b340f983bd2b79485690a8eeeacbf47b445c565da1865962b2dc5510f3d59667ea964aacaf0e446305655aafa2612b29c6e918e159466608ccf0bde32c2b16d6512c5a3332b28c36906d62fd2b27cbdf17aa17bc5e4564d8f723882b25c3af26061ffc7105649a64e06cab23c38b07123202b22c61b090a56faa8dd51b1329590e1af964186ba30e2b1fc7ff1a95))))) (q (q (q (ReplayFast.packedGroup 6 0x30ec3778fb306ca150430c900f1c2a0dec36a8673199e1c2c18683e11fd515263fc8e1b0c3630ec2a0c7750f863ecc3a8878f04aa0d9419f88b9117e227c4ad897f1ef215042a38549226a0dec92e8ccea26b46bc8d590e91a0f11c4a16471f8676170615487c30ea24b74b1e85c1226a344c6fc8d070a5a256438f51358f8644d43ba963d25ba1eec76687390bfa18045c2878f0b5217043e1825506ca0cfc45d88b9152637d46db86e52b3e40ac6ce5135ac7a4b742e087511a1e340c3b8852d0b32256447e8ecd0bd217f42b6842f19f5444e3b5834095271d44b43451384ae56a2154c2a71a260aa4b1e833b8ff23452154cfb3054e0a94647837b0f1e16a419d40998552349404c8d4b1a820aac1a3c7f91a990aae2978d4b0ea24b746a391ed122a54847668d3f2bd6543204cc2ab0eea0aa46928fb30ea2144c703852f120638845ee81cf18720d1c04c85e91526186c8268e192416179a549c52f2afa256c45288b92ace0d641f581b5060e4dda04cce070a5e02646d385e7128241347d74347987209547108e070eea308c04c85b924160d1cb2f8e18813330e404c8ccd020622e445f895b131a107634c87e881332f740e78c3916962d3c5a48b4d06f60fac1f68307063e4b7c63f841d0dd6384c3f486190d9a0262481c52f25ba3864ad8871f91fa4b7470c87752a423b346fc85e90b3215b45ee842f0c123712289c7750ea21fe42898e090a5e1764abc89768a27121c29787510eea17644bb836506c60d6496e95210b82144c5fa45c18f1e16a430d90470b3237d2289cecd0bd21eec39d872b0f1e54842d485d90a5e3ecc05487511296205c24e85c12c36166498391d3022249542f382e5226a073c1f289951791121e96e87750ea2380ca908ecd0c3637bc2f4852d0b32252c5ea89030c1215b42178dba85570aa469287511a26342429787f91a2a4b74a908ecd1a1e47b448a961d0c122e82154d5ad0f1e444c15582a70552352c5478a930bb21fe46a692dd2a423b346a385a91a7e17a42cc91d30bce127c38f88fd251e57ac8f78d390912121c28e80130a26473238fc5990bd20a9c38f87270ada10bca86511385423ecc3c78d1319ca0a94647837b0ff234543dd8ecd0f8e548439587372c220cee6818599235e0cec88955ad9a820a9c684520b9c4217a4b2685ed275637e27d9c0a91f6656b490592a98b6a0cdcb37520b81525a3c6c48d7d0a5e1f04ad68fb319de1dd43a88379254e59fc914920b1aba304c6c085d509061b4c30c8413129621ac40b88e3124a59742578ed51ad6143c33092a8ad1f56b47d9906386f2418ab3fc37905420d42ad6cfb30dae56b2b30c7c304aa567a76ec48f0bbe3b72acfc47f2b3d56b605495ad1b1259fc6be8d2b19de0e54b308fb2ad0f14b42cc904712b559fe05495ad1b1259fc2f68d7b0bde35ac2f48fb31a5614bc67782a70f861dd43a886d72d0e360c9d5923b1aba19843398d810c325a2eac78ed4ad0f0e5415387c321be22e4b438ca70ed21f6c609968986b2559ab43c7c3054e186c3ba830d2d165532b3fcfb3015234acad6968719de36241ca82a70eea1d443c786d72cfe16a46bd85992b8a329c196830d234159fe29787c30dae59f46b58605209e55f44ad8985122a1fa44a086e31aba4eac6c1567d8a5e1ba43f48985251e588cb2e83590baa1f7a7c2c7511f095986ae285e3194e3f34b308d80ab5b02a4695967f015256b4b3e422184820882ad6d687015233bc153852f25ba360cad888fd1d9a02a467787750c0e18246bd95ad1ad55a1e0548bb6acfb35f4b1e80a90f1e16a4b3e8d7a9f6702a46c38fb30ff236229c9c5fb25164e4a7d9c0a92a4235ecb478d7d2d123ecab40d37b12e53ece054968f1afa5a0469595211af616642968d8719de1dd43a88fb311fa15b45db87bb0f12360c21796869f671764947881123de1a547d99250ad1f02a4b408d2b01522aec55f8bb72d1b18049d7568b842231a2b44c5e90bd6527c6b5568181525a046be8cef054e54846bd852d1b0e1ef43a88bb70f761e246c190df122a57acb43cd6b2d0b1be4b41c6090fe95a0605495211af61e3c2d4967d2cff17a4766567d815233bc2cc8bb70c0247541c98c68acf7326c8338cce9d1b0ddc74686b1240521a63668868acf317547e6567793ca30bab3ac2a504aa07cc1a2940d05914c1e3a8852d0b3221ac9835673a54e3572b38d2291c0159be6be8d2b200b0de4802566d995a3124b02c6cb090618643df87510dd6095cb0289470f2e249476a566b86fe59a63b48eb4accf0d8418a56619826596e3669642acb30dfcb1c532b87024caa772c95b122a16fa2acc5591dca16fab21c2a506c2040c0f9862e82ef0dfc9148e010dae5714660964302ee30b2b21c39718ed294e2098a531da919a63df8668ac7f1b5cae246698c361b8c49f4315854a09543b787bf0c321b340f988c50e5213941a588a3117e48d46178271058a0cfc334866701b20c541cb889aa3c70dfc36b9639245247a41f585e51876385466783071b521b340f98361054a2c0c8f156398dae1f7ab13d217124958260f98c3aabbf178c3b483810fb957163b483810fb556fe37487e8a43b0d8490e55bd8ce6384aadcc6730e1556a6376847f128d566e0f989b0ab07580c1f5521da08e4872abcc365187555d624295de8fe7) (q (ReplayFast.packedGroup 6 0x25940bb895b11721f1408189030a3a30cc61585451839240e4b380990dae1c24330890292cf14bc2968dee920715bc1ca8965061a0a9c3b7890302ed25963c785a90c32411c2cc8df292071f0c3a8957d12b6259c45c879f020654723e2c78f0b521dbc65f8cc118922a4c2f686eb0bbf261c3f4458d8f1e16a42b783950ede026436b87510c16316c8ea85991bde392c6db458b83a21bbc3118fb301321b5c8f487c50b161254362824f0e3e16343b38673090e5604afd865a8b1b1e3c2d4856f072a0a9c3b780990dae1f0c3a896650b1a22ec45c84e5152636746f984131daa1e5c8e1458d8ade026493583592111162e0e886ef1f66026436b91e90ade1e3c2c58903053a16343b38673090e4e1cac085de8b1b3ecc3c789032ca60a741ca82a70ede1d442c689650a5a36746f98c2b0d96590a4b2c30d0f1e16a415387c30ea225946f98c791866166412b921c92cb0a9c37787c30c3245acaa6866104161c242efc65b08d214a22c6ccbf196214b4827458b8f1e07442d4856f072a0a9c3b786ef0c4602643e187c5091e177c7a7923f2c721cc412783590b9649ac2f488b9117e2a4c4c695bf1b6d07462b78395054e1dbc3778fb301321b5c8f487c30ea21e3c3c681d112ca2b1491d84450c0a1984339865f2756082c57a830d060222ac4b6879f0b2e162c2c6852b26a2569257acc49198232b4b028cc6958b07443c6876f1f66026496e86d723d215bc3a88c7b15ea121c5624af581323b743b395571f992b16562876f01321b5c2b780a90ea205dc7258af515ee3e4276ec0990ade3ecc0e88fea98f70e541539651196259f4660496583a21e342b78395054e1dbc3778fb301324b7436b91e90f861d444b2923b088a19cc63d41d18dde1e34aeb856f072a3ecc04c86d723d21e3c81d85c11dba17ec222843d297a121c481829b053a074496f83312602290456c830d0826466a0e8c13703a206d28b5c7c30c3221ac3948925117e3b54840c1031839413e3e18c4917ea331c65682570d9a186423f893ea0771e342b78fb301321b5c8f4871f090e0e545cb8bbf170a1b4cb218bd692071bbc385870f0cf219ec48185289fd72b143b78fb301321b5c8f4856f01521d440bb8e4b15ea2bdc6588f919b7e599c6104e4b872a0a9c2f7967c82ef15bc7d98177013131ee32f820b02ee2e5c5eb830d0c3214bcaa64965872a1844b27904f12ca2b16297817692cb0e5415387c312b6261c3f486e91791240e03e80f306620fba38fc5df2cb115be7d980990ade19661bf95768ae315c4672456f99ca35342b78571873231822b7cd4d01323ecc2b786590ae115be6a6856f19ca3ecc04c86d723d2326c15187bf0eea1e3c2d48d3f27a22a4c4c387e90dd6318232ccfb301321b5c8f4856f1a822eac2978c9b0f7e1d443c68c610dd6196469c860524764eac33c86731a66109c6a282f9082640ea32cc7bf19ca1dd42f787e9130e2614add928f0c323bbcb3c8d448adf02647d9856f0ae3351c6308ce50dae47a464d82a3061a1dd472d8f531a8915be6728fb301321b5c8f48c9b05460c343df87750ea21e3c377856f0b5234fc2968599208e46844ac954d12ce082c3cf86610e1619641f0872b1d6915be37780990f1e1e345d58edd0b8234cca5e82ab090e351420985e32389121e36b87671fc10be667282a3061a1dd43a8937b2a9a24941058e4b0c950aae2ea817a81330264155856f05f2121c6898d091d9a4b74a9085e91a1e340c5d0860919f612147c841c590160712243c09905560e4c15382f90ade1f0c3a88ecd090e4b74a9085e90a5e240c38f8b8f0c1231ec2b88c7091f725e44b9895b122245aa38fcbd31bea4204a8741c590c6070e0e1805d038915be17c856f1d9a18045d0456f85f215bc3a887c3054e3b3496e85e90bfa18045ec8bd3179214b42b8c6e50ae10be617c85408adf15bc689839318fd15beb1e833b05f30e54176c39319010aae04c87511a9633943de8775068e1c7c6a0852f0de23b3415595210bd20be41768d3f0ade166447e88fb251e2594af589410f3e34e4699866112031474958471f9d9a18045d54347868e352a2e0c78d0bf614d42ca858b0cae152609b94c48a830cec68942a98eea08442a187990601026604c878f0552352c2a085a91a7e14b42cc87f91a9a1bc476692dd0bd217f46a38d390dca10bca808901238e3514330954b0daa1c222a0c2a91a960264b1e8346855302647d9878f0f860aa42e085411a2638843ba85490b5237e454988b9130e2b1438f968918712b162cc8d130eea1fa48ea8bdd0dd217fc6e2471f8bd22b1424a8bdd0ba6073c0da853d07d6057c09f45498a8230e42a085c11c4214d468987751f66152470c878d23f61bbc6e286e926d6369c369871f06b20decab38ccd11760c34b2196611fd6384c1f091358daa56e238fcda71c42371437486ef0c461c7cb308619201e384c1b086d51fc21dac666471f9c42371437487c913121fa42f48bdd0ba6073c0db86af0e3d15262e085411c42344c30d86e30a9217846d3913506b2559c8fd88bb2cc2371289ad1fb0a82344c2e08e210a9217846d386d30dc6186c12a85350eea1f0c3e48fb31b8a11fcb308827131224843f48f850bd22f7470985d3039e06dc31086d50d6e1c7e05183ec8a9305ec5ee45418b820aa438f87f90a92) (ReplayFast.packedGroup 6 0x48a43ba8099070a02a43a886d72c7247a42ea83ad039e0be470a8da1198e31e459d8b37090656dc12b86eb02e205cc61987c306c21b4c49f861d0c3e07147a542f98a5e0a9c3e1877501320e143a8861910d6256c49288f311720be40818a5318390be6b368cce85530a140fe837f1e6202641c2871f0dae59c46cf91e90d963304b218c2c850b07f41bf8f311a660a146a087c10a5e48a46a2861901320e143a886d71d6a47a43958c9b05f24dec6a389251f090a1638f81fd81320e143a882a90a5e2a340fe839f17ba17642b792ae83fb0a9c29787c10b6a1dd404c838501521d440fe8c230bce0a145a68b491c42369c24195b717ba05c40b981cf18fe095c3758341127e1b4c61c43418c3a187c0e28f64850b14bc04c83850ea214420feca93054e1dd404c83850ea21e3c2e08e2117ba073c63f86eb03fa0a142d48df90b3217b41a096550fd107f60fe8c38850b1b64379848b0a3a26543028709051226fc80f866101720a1470c41fd9c422d2c29787c10b6a02641c287512c9a37143f48987130a256c8f6928f23ee588c30c8e192cba040c1ac8e130dde175466691350ed619cc0cb83db26de02cc0fe45c18a5e02641c287510bb214463fc9579255d0aa604c8a8d05520e7c28885c117b90d0630c83411c25170604c839f0b8202641cf8b848b830a9c04c83850ea21b441b2825518f614c62ee8bbe8a230264154839f17ba0264154839f17aa0aa4546848f0bc2540c04c839f0f8e1bc42888bd70c4248fc12785310adf0d945c245318f1e16a415387c30eea02641c28751067e22e45e9852d0b3257c48ca895b07ae0f541bd91351ffa0c346644511854e1dd404c83850ea22e1430c87c306ca095419f88b912b614b45e942a9951a0a9c3e1877501320e143a8878f2a762bd45628e4b1c4231fc6d382570dd614442d48df90a5a16642988e1306820aa461c43418c36386437791350ce60f6c84887991ff90aa636a82571b4e0a9c3e1877512b61ca446288b911564b4cacf8103055237146668e190de64a043b58739068114c630c84130d96252c49f88f908fe15546e285d50b9d14466d3809918fe1dd41c287510f1e05ec74991fb0baa1abc23e86b71b8a1444709856f1c32186c2988c388adf1e342e086730add14c66d386d304ae0a9c3e188270d4e48b493b88bf0552040c70c8ccd0f1a444a288c257054e1f0c30c84130d9624fc41389470d4e14c449088df117e4934a8b84b3129a144419f4e4b81320a9c1c287510ff232046d482570bba1b3cabc8c7b98f60cfa288c51104d24bda63dd2cf0fad2bd615387c30eea02641c287510bc22b140bd902b2ac2173c29587390bd22bd47108df92ca616643f4898711fe56d44ad856d1c32186421486ef2b7a195a57ad02b0a561e3c2d48099070a1d443fc940f1bf62bd470a95790f8602641c28751067e22e48ca95b507ae386c57bc6ef22692bd63e1861912b622e4abc833e958b0eb404c4a9396ae1fe45a74a8d8132352c3fc8d4d073e2eaa243c5fd092a565cb1d441ba4523ad4b1c872b0baa2f5c9c48bbe8677227c16240999f66026420d833b090e344a4b6c5e31fdd0cee04c8fb324b2106c19d496580de049a20dc0991f66496420d49038492492a3e2c6b90d62265428e829b053a1c249e68fbe883702647d9841b090f0dcc75a87332509106e243841b1c42176429787c10b6a02647d9875106e2240c66787c50bce259461d47c5999e0dc43e08c3b21c625e491086190f8a38524b2c36d21c640b4b40441b8ff2121c63f86eb07322d2c5a7852f0f8216d43ba80991f661d441b893bd12063334151835306a230e4127825b0e660ad401886b10836179c6118da7209a120c369893e8837259420d8e1292cb3334151830d0dd60e643e085b50eea186472d962b1c32261c90587e89207476c04c47c58dba4ef41a9835104b61ccc15a841b22491dbe21f84068cb30ad41a844878cb254ec04c8fb306e24ef48ed835306a2093c35886b90d861ccc150873b0e8e17449dd902b0ba61754a5e85e91fb2121c7108c81199e30ec6d48e1b0f7a438c30d86e712f625e4acf95f11b8e47ec6fd44878eea1fe46668c7f151a386418683990422121c3f44659aa7602647d98371277a476c1a98351040e1ac435c8747205619647108e15199e30ec6d481f306da104cb3291508cb31fe47098ccd18fe369c61c8399082607ccb3291588b17013c02681b08adf192c75095a28a8b16cc2c84487a5d20c020bbc535239502667d980990cb205dc2b780991f661d442a241779f66026436b91e90ade02a43a887c502ee29ac5338487191d05de7d980991ea615bc1ca87c50ede3ecc04c81770b160a9c36b91e91992330466395b112660fdc62447c59f66026438fc5e32cb1162e18682a70b16383c6198c790206163610888b9245a0c022c5c30d054e596c61a8e5b17d505de7d980990ade1d4496e81770a8b478c0e8c1cf17bd05de7d980990dae47a42b780a90ea205dc5358a67191e0744243cd090a5e0dfc9148d0d062b599c5ff41d18ade3ecc04c817701521d440e88d030a5a178c36b91e9191e299c53596391f9a0d64686831517fd074636b91e9191e1e3462b83970e3e121c5ff965b1a1905de7d980991ea607442c589671f66026496e858d0ade0e54153876f0dde1b5c8f487c30ea2))) (q (ReplayFast.packedGroup 6 0x55d2a86c76517b654343958a82aa1b1d946e15503a97e3612a80c5d91bb953fe24e85d91ef952fe1ce87baa95f141ca8c8994a913147424586f3137e140cad393c7224951de3bd87e8a82f14bc20985d70ab5503e2f084d2a43f1efc374847f128a22ec4c4921f067d4ba624185d70a5e1b2c20987bf0c324b644a08fab122e245427288e1128a23d476a84b3095e1b8c2ad823308c6036c0a992e8915f1efc15388af24d54dee1b7937aa7e7178430653cf8ed21d9470e53cd8eca37729d5c5dd1daa09f43eb4a838c122a0a9cac14f297d4e4629795cc92cb0e7ca7f47298eca1dac70880990ed637622a4d23b12ca152439453818e061b129bdc39b06a14dde1449274a6df0e7c3dd535186de0d429a5c57d0b514cde6a88fab1a694c1e3b19306a65347ac2cc53238d021c42130c26109654c1e378878325514ba69f9866ea5b325049c29158a59f11ac22552af8f0e1ed2181c30f06054aa636a8681256e321431e870925b21ec2942c477295d3c3e3b08f0ea4e318246c5526d873e24da92ec7612aa93a963038ea4a49b08f40f1925a909b213443d9336a47f023405d5235828204ec3c3935ca443592c70e87fb1c3d487636b92158ec21f62905c16524130b64195515b83e6456a08dc15301f6046a903ced508264e02901c367274147b6245851d09a536461088d90a3c7115c9e7495d92ba178c8f3433ba1c60db40f9833b12f1475629985eb1ddd47368e18972958b1b34245851d28ba1bcc56280a7240d472e36a8af70ce648228e3c0f9269932ae2418944983330640f98caa91bf089c46f51c38f8259128d0c3a12d19466e3e4923ea32b0354a9f516b81a651da2ccc7790b3145663ad924ca26b0e6c94251258db2586276ac75b1da9444e3669234a12301349a54f5383c252224aec5e306f20d543998f5312b9142e183850a8ceb1d8c33a5089838a1f146f04b038d9a48d40f98b02a09f1b64385458d854e1634659504d84ae49b465950478bba576a822c39f0c023b3281dc4750a511a5629785d911f61f5c348869512b624548f75039890a095449f4ffd8a3a140a7f5c3651ef13efe12382e09f670dfc7984fa186c2311a7c8d63b0a513e1636d960e9f0319cc3204f65810240e27a9c6af0fc13d3e1c98c4c9dbb025442c4e5b8f160e7cb1b4cb3854e32ca725c0f924e135e612b833e8e531e343944b4d8bc605ea5a4c35b05892cee3798506966f1b8c4a24af58dd2567a562c70d09a619849c84a8d829a505a535c6190d96299a2dec989130e25142de895a94cf1f0c37582571289294e3a782a7061a07cc081836112db0cec45c49658c0a4e523e2c7f90f8a07146ef494d9f021fa24a5c59b0bde485224bd2d12b42125c28447c58f8a59a44a581c519720d84613494b8f8a59a44a581c5184d252e3e282a72ace48a40e28cb90cae3762493c8510259107645f898d117214cc2f6841d12b5046e822811a8f8b1f140e289018ff2377a46fc1d9264607e23e2c37f0ffa07146b84729888a165232dc5f11af1195e0f986cd0c5d170637989008b371ba42f787e88b331ba42f887e88a831abc35b870a80fb01fc03e83308a23495c1f8443d8dde196a18ac61b2652150a17cc6790f1a1bbc21e8656858f186420995c683db02cc24884d88153056c09f409981520714677809906fe07b204cc0a9038a33bc04c82c703de3452163c1c503da48a468682c71a1214bc0548cef14ce29ac04c87510dae47a464782f9062a339217cc39b17410b1e0f680a9038a1c7c67741ed81520714677809903da07be1cf8ba083db15040e2c1c5015202640f682c703de07b41bc81c5015207bc0f68d890dae480c65385111afa14bc3df875124521f7c6c085d50c324dec49288f305f259ca288c1c5015207bc95481ec83df02a40e281ed013207bc1638d8887e74a8c38442c787422eda0f7c1c5260507b628883590b3207140548d2b054e2af455c877501320e143a883811826329c1868103117622e445e88e1113e24a440b82c7058a044c08a81eb03de07cc0f68d810ece1b6c7e6863f0c8a17542f185e50cc210242398d7d1aba1e7c20f959109061b4c2cd83f302e612cc25788050c6514460e280a90b3248a46c086190a2234ac15387c30eea1d447988d5d0b8235f4297895b10d6245449289411f0a17a48038d828b8307140548599245236047988d5d0d9634ac04c83850bc61f743b48c132c86329a2ccc599015207146c385111a561dd404c83850ea231a42e08d7d0a5e1764957868786ca304a2e0cd2b054e1f0c83886011af6401c243852d1b063e846b54599838a0e8c04c4511838a0e9404c441b8bf61f249468176850b095c63d41778c4605da0e2c099038a0e742888b57050a2d4c4b68e090a5e1f046408371066e1dd41c287510dae3ad4b1c922923d21cac2f28e152cf636a430c830d05464dec365841308365534492862d1c36082cb1945118a220a140e2837101320e6c36b8eb52c7247a43b385d50bca2e5c5eb852f0f7e1d4430c937b124a23cc17c8bbe8a230a140e2809907361c7c5ea441b87ee249c7c243418de6546a154c7c52a360aa430742f98ea2294a154c78d0d0d0a160e2809907360e745ef81c501320e6c3fc8bdc83fb007c4b241c581321d440fe837f1e620aa40e2839f08350716154852f050a0a9c0fe837f1e62) (q (ReplayFast.packedGroup 6 0x14cc4ad87811a2154364b68e1d09063ecc6d24691aa021a445ed51cb92da38747fe88170c32186c3918e111c2e3f3480385d52c191a462218d4906ba09544b68e1d2a1a186430d86911a22384470b8ab50ece206c8e5550d888635241a18df71a22540e29995c8aa0325b470e9489ab8a332c3af8ddca81f02cc26d53cf8f9a48824b6cc370886352412a83651a220a9c4b6833f117e25fca808f791bb91c6e38d859aa4771c8c38a871d0e4a25da8d0c39f2d09464631186210d1d106e2218d4906ca30da155c2ab0bf614d42218d49168e2d14ab08da51bba4a0436787571b861f5c4bd8973242e4644665841b1c2e186c3729661186d46462218d49158a486c63e518586ca559a8a4c5db0fad21a630c87c304aa21a27fec8bd0886352463e8d11054e0e4c7fe8c36a0bf37743ab8e1c94af0e14b424a2f872632cc10888e7050125b62218ac51a9112be152921b06c61d644b64443968e2d1461b84af145e45249ac8c7d1a22110c70f839d20ce0d4470e82ad281e332c8c2836d20bd110e8a48443055a295a221d14908861ccc52bca5706a1110e665914918fa34442218e1704224d6411184af186e295c8b68eb506da38728c4c24d0661456e12f8ea124b608fc1714fd9848e080a221ca5723121f8c8a49359168e2d141a883530e760ad415686b904b63f640188ccb281e110c2208e1d1bee370c2f8915b12ba182a8c4d149168e2d1452b8351055a46128c3c52d1bb946169ac835106a61ccc39d82b50d621ae412d93bb1fb20fec018514986e228ba52bca2f07362f6a517ca2f14ae0de470e4a5794ae4f3c70f4a57945e31f45ed83a114ae0ab41bb83571c3a1ae46888bdb186e1b445a38b45234238143e083a11b0a0a3412884af25ba1fd470b860929123c8252bcccb065a34445ed83a1186e361463e828d095e0c248c387bb0f12385c9158a56945f31f4a818c371b0a0a345ed84af1a2245241d0835123120ab451792c52322332a8a4cd1126b2540c61b8d85051a5434665832d0612461491d9551245245240f98e10aa1b36149319220aa0730dc6c2836706d6332c9318e1ca91312146e1505f9c2e088c82f545d84a20a34790540f9c224ef42578c371996081c1b681f3229d456e15c84af186e3844103915a895f12bc63e52738dca49ca257c4af1b0a0e3468844af895e496470f44af895e34429e7c7fb1b0948ee9108d84a3ff1bac1c887e8a03f1f24ae04ffd84aa040c19f8ccb06b20d9412f8eb51c392b1663e83931a211cfe36f83590ebe0de46a48c3702060a9412a86cd03e622ec45c88bd09ca0d2c44f8817158a18c41648dc30aa63bca20ec103054a1072380c25f008200fc17346f784be01e4020803f00ee47fa20dc25f0835111637b86230f1a48ec1308445203e1cfc32f8ebd03c61c02259c48b1ff9097e12f8099096518b620886670c594ac637892b08ed356143fb44b389661da412f872b0ffe35c49e6d36f17991da63b48ddea6ef07141b28c02a4c31bbc7ec524988da1122885c48f0db2503a289c7c30a2533860ef825c975b134c0c784d6972312e43844af586de0e6c1f549318e1254bc38544b38966097c477c0991bc11dae1cb839919c11d9610593768e5b34ec3e28cfe8e5309c406c826c8d4b055c06f89308967097c04c84b28a93139476a443f887e140a25ac20b24e912ce3b48ddf0ff2097a197c5c128ba265407692a284c318142a4425f97221d9470f8765175a097c1308d110ef61cbc396832f1b8654a41278c371b0a37749e787290c321dac3a587330e6231f437584b30bd25224aad91351c0a35242978365115d0cbe3b2825f065e1ba468884b38ef61fa4257c39918f90cbe3b282610e6217a42f7955b1c0909869e787651bba36942ee8bad1b0a1ca4364874b0e6630dc13087d706ca352489a8bda84c31d9461b8ddd0e52369420993cf0bba1b243de86190e6225ec27288e122b23b5419781f104c212bc6e184831c0a4a045ed44af91c2251425784b30dc6118c06d866f11de1462130c8e108fe098457a432f8d4a0982154c251065d097e3b28ddd130a204439493cf0d921d2c398825f0fae54042ee92611c09097e3b28bad1b0a0dec6ee8985251e2e4439493cf0d921dac3b4874b0e661cbc39687d504be3814b2e8dc30de612d4a948c3706ca352489a8259055112d67028ddd130e23d44c488e10bce49246d2425fa79e1f543b28ddd131213948f587290e96442c6d2841322b23b543308c370f7a18641b2825f096a352457a850f1b863e6c37986b10e1143a62a890e8975b2e443b2876924412e465c8950d175a1bc439493cf0d921ef430c87650e961cc4b128ddd1a2237dc63e82a70f0214b43768257127e11fc930d02b1b492e465c887651c092eb639592610eca2eb4a8152618eca35225d6d50d17221ca49e786c90f7a18643b2874b0e664f347028d49221636942ee847f175a49843eb897b186e286c63e526186b20d525d6c7bd049e31f461b95a906d625cc3eb4b918eca37745d68b912a1a1d949e786f10e521b243a5872b1a924984a7f836b186d49862f4926117b52eb65c8950d0eca4f3ca8087290d921ef430c874b06be1f5c4bd950f18f92e463b2872b17224dbc6c24b918eca37746c2950d090a1d949e787290d921ef430c872b297e3ab42f491ef122e2eb45c8950f84ae) (ReplayFast.packedGroup 6 0x4fa2622cd89199e386c6408c9d1a2930a66228c0d26ee30a2ad4c6230c4209348e5868f010a0cccad483070d661af43a286ab0e1e1dc614483db069e05dc61d8e1b1a9a320468a8771054e09543738211072622a2acbc72f2aa94b0e4458270954f444cb13810294ab29549618aa6ab23565cac883d31f963f5ca0d8ebaab7f11e461e55bd8d661aac385870f27ba56ee12691ca987b092c8c84b798c42188c5bc8c3cab731aac3598708ab6f3e1c72184a91efd56c672c84ab20b156b67a082631e9956a635986ab07c21c3aad3c6b30d560f843854e299c9238a466f4e499c9256961b683651941568e076959cab3f394c80b84a92045566636493aa9d533aa471055979c7e3d041328f38ab271d1435e8354ab233c6c78f82651c795616189940aab0311e48c84e6f847a39baabec07900ea0a7aabcc15d25c555de7ed8f8d04ca39a2aabc6230c4e0a6c10f554d9ef63fb415f8ec6aa7f1acc355870eaa771cdc39787b2aa5f3e643248ff4aa3b188c312857f0895545e7b8862b1f4d37ae35986ab0e1521261b6884896f331143318c4096e32dc43318b789bd337a43318deaaa1b334c5685409a8123ce2a80c6ab2c5d38a671481f3188d21063a2872f108153ae01c82312131503e35d86ab281d5226152886aa79f3aec2a88fcaa7531aac3978183030a1f829c8c18509a54dee1208e6ea6a31cdc3a187450e7a1cbc0cf8e4ea493188c31292489fcf3f9c7a68f4707823d02981c6210c4e55a2971c19f03ad4b0e152875d04aa07cc61786bf05894a367c6862b20c149f639b92738e5e1ed4935d3fd02ed48864778176a3c348846c451dfa60605da8e5c4772321461e35886b90e1544f606b90d7829e06fa480c0991201417e04c8d709ffb03c4ace4ffb88ea4b8a7b6c09902ed3d8e3fd8dde9e071ddc4a54e1f81322c2270ec68b0d1a022270bd1e121ae139c8ef4e058a6a4ea23a5c4950e9537de3798053009a122c9614ddd8dea1e24aeb44f58de61abc27a87089b8711ac23a85029b4b19dcaf142a98da20aa24dcc0411371111e23593cb0afe00b42234d85847e496a6a4c2ad26f50a0e1288282931f1dec1c7898e9a23013c029859499e33db405e4ccb8ffe05da3b4d5990e761d1c3b44ab195622acc0444c7d811a575261bc605036924e617b82169267041489e48ab80a653aa40cc6ed054e0e1c3c08211088624cc49c91f7103222ac659927d24e92f6e072807d80fa0f9a5a3c2ad26a12b161b893b492db26148fb8987113e26241a584e50d9a0954152836102061d740f9911324d609b4162872905920e2c318845f046e267a40dcd2f103655ca4b2c2a30ebe0c24aa648e38dce28ba3efc3952bb51d2e37c850c8ce719cc78145498a92262238fc46908951a46152875918f511160ce83ee88871df4939441b84be1f2435d849b2be50ff63e495f90ba505de0bb8bda84c31ddc3f4417782ee417c0bb874b04c23814155c5e307f905de1308e050556332c0bb95df1c3905de3488e1f04c238140bb85fb1bee17fc6e184431a9231f41cb85991a22261415391f7083635e20bbcc7d1a221a4470f84431a920e541308e052ac236945a28b470556332c946825f0f92095c2228e1702ee37dc38f8dc308fe16644c4898514d647dc708926b06b248a470e9185186d1c7e3488e1f0ef6110c6a48395054e09843ef8e04888b387c375877b088635241ca82a704c23814ab08da504221c7c6fb84451b861f7e2e792810baa178c2958e1d083625da38fc2110886352412b877b072a09847028b4d1d2647ec70e847d1b861b3c40a469184c238142218d490c02121c8038d111b8631f470b82a70dda1dfc108844520e237da222c4431a921f0c2179187291d0aae1308e05088635241558d8506b6111470f8601158a401c6888c7d1c2e0c242c6c77f0b1911161308e05088635243f1838b279e38742f18b4d0b9e37dc61b873f1b850aae6ee82611c0a1c7c70e84431a920d8c1558df70d22173c2228dc30e7230dc4b28e1f158a1cfe08191f90b311a461308e05088635241b182ab1bee175456295db1a2111161308e05088635241b182ab1bee0a9481585cd1b4a2b1430085dd2446387a130cffd11f2238c4b68e1d04c23774b358ccb0ebe2f6c222837f1f66073c9148da51c221b2c9c8444584c225b470e85d52cb110762978ffa84c337743488e1f0e7e17bc6e184431a9236141c5841d1bee25b470e87c30a5e1f7c1308381186e332c08182a50ebe22e44ad86190c3638446788e1684c31cfc3488e1f0bde370c5ed85e9083a37dc4b68e1d1ec6385c22282610d5e1cc43ed4f6398fa1a4470f86e30c36110c6a48d850fbe3444153852f07161f0c12b82111ec62564ac988af111e0f041404f6392da38743ad92291c211f7e3488e1f0ef6344239fc4431a921a4470f8d85071637744b68e1d1ffa205c4a08da50dbe430c2f28ccb0fbe3f3439f8e10883b30dc3488e1f0bda3ff440b841d1ec6361220ec4431a921a4470f838b12da387436b87790f865224ae2841d19953d8e7b18da5128237727b1c96d1f663872348c96d1c3a1b5c61b950112da38742218d4904aa1a446c291e919960a941b0950d23963d8c6e1951711720cfc52b8bda9ec71a446c28f631bee396c5ed4f6392da38747fe881723aa17547b15517888635243e18ce71bee)))) (q (q (ReplayFast.packedGroup 6 0x1bc30a9190938f1acc35d8b291b221c1c026805320b23a5c28389c720a92ca61838de526063dfc0ec942501e208ac35986bb00f611dc236847920b2415482e8d8d1cb22ca406a8e970136031406481a50a052ca6024881f29fa2ca443f8e109b1b01243198d8d10ee53f45948e11885e085a6c8c24b01e21aac3978d912321379612580f10e6e1aac397845123221ecc383816b20b2115482a80531b23577c9b44d8d81b6033c82c8e97009a19426accc5d063934c606880d71d2e39640d4809b019a0312690c4512bf6116468fd51d20a9317662e878f187a11e43cd905c99e719248344c838306405a632c6bb0d564e449684c5d8f3241a2627c14f022d313631186270445311e201905498531fdc60cc7e506f92fee1c78c4e975f188c313827f04463e9a5b8c0d101ba3a1a52ac6b30d56555c9bd870a945f38443fe8d808ee309048e544458cc605da1dcceed020a3aea1bec627077218841038d15145e188c11184451ee20df419b8393188e3642222c627077218841038d15145e1dc41788f73175e188c68a8a2f070a1af43a2835716e10df61be86230c4e088c1dc8621040e111468a8a2f1ee20dc46c88c1903e630321bec6230c4e088c1dc837d1a2a28bc1c286bd0e8a0d3c5fd8a551f3d30666a9839319052ebe6238c4c888b111468a8a2f070a1af43a28c188773345451783850d7a1d141dc8baf18330e4c1c683571a612ebe1dc8445945e0e1462e43b98c46189c11186bd145e0e1480c8d1518320bc41798ee907724c0c6408f951a2a28bc1c28771072609ec5d784451d05306635e8a2f070a4064311862704461dc468a8f9916e232021dcc7710e8a1cbc1bd82e286fb565c5178d1507720df41c38d88877328bc1c28e8d18521cbc35587db06e636221bec72f0d561f6c68a8a2f0c42188c3138d53181a306417883b91a620df41038ca103e6088c7b84c199a2a28bc3558c1923d234c41c68c64983330343108d530ee2189c1038c19194130a668a8a2f071a30a266fc7370e5e1ec43d981671c39337635986ab0e1e03cc9b44a2f945e34525bccb791e8d336e1538c9d84aa31ea4c1d2171305321e70e8dea98532fbc3108c830ee2189c1038c291899311e64181f317dd311606880bb188338b4a644bfb9c9235647d08cde945f28bc6404bf19dd23c543248f0096f34fbc79e4a2f8c46189c1118a2f16f20e947d1821126ed2de65bc930317e22fec10886230c42389c3a286bd06aa1dc41ba8cdb188230a61848c1983e63dca5fdcbf10e8a1af41aa8b790512188c31382230ee21cdc3978f9906120dd45fd8cdb19ba09443738281112249dc2a186610f612fc651786bd0e8a2de41aa93030c46189c11186211b1a33cc7b8837518312de65178b790c46571c3b886bd0e8a0d5c1d58bf11f7a0bdc776819f27b92fc63118211051a31025bcc6230c4e088c7ca8b790c46189c1118771079e3e625bccd89145f28bc1b89592945f35345bc82a70c4628bc1ac8d7911764b4c2a18e1a945f1dc419b8bf10e5e1aac3ed877116f2095c19b86230c4e088c3a2862105124c0c1718c290dce08445178e291ee130a631086231c4e31045538cda97e30fc41f481cf07592de6311862704461dc439b86b30d561cbc33087b10e162de45f88f991f461e641eb87db1f3e0d947174bf18e6e1cbc3b886610f62188c62381c51bc92dc61c98a559a8e08446324771993a57e462286bd0e8a1aac3978c870fb61dc47dd90371a3e0f6c1a7905314aa4bc469082fd1e2a364474c8bf094ab321c6228771193a347c1ed90530e8a1af41a7872f0d561f6c190930305d23e4c81b8c2904d239c40c5909b1e6e1f5419c8d588ee3311435986ab0e162dc43b849f38efe1b9c1c9957a8ee309243b8816d06621d1464386bd193a0f6c1a782890e5e1aac3ed8c45060e1acc3108709053a006c23a92df25ce2df44f995a514a92dc61248c870ee205b464e8c450d661d1431086ab0c461cbc19090e50e120a7423a92df16e24b9a68fc6ab188a1acc3854c87993a3114ad34c479c56347c1088c86985330a462347718e5e1cdc62287af193a0c1c35986bd0e8a1aac31195a70ee21c2a043c085010e0ccab06c085010e0caa75cceb91dbd58263a286ab0e5e0e04b04932aa0d758348355605ac0a3d62b06d0870c923eb2b04c18105d1581679e86491edd57ee22f846520b957e63118627278157ce2249054abd741543158f82abc739e46114de99cb239942a88e389bcb18843118de91bc9327662286b30d561c2c12495e32b8a57cc64e95eaabe7311439b872f0f5e4782af5cc450d561acc38587370e124ce407a869f00364782af1c7370e5e277c19653f7a7ee3acaaefc7db030e1f62aead4091edd57361e483cb1e81571e6798c6cab331d6cacc53cfa79e3f5a7a7cebb28363c7a6c8cf4f194134866908c9506c633a2679cd9119e557061e98f54ab53057ca4c8fa4a543068c9504c9d95a2334c5be4c45ab52188c313824d043e311419093f90c42188c70d8e151902345466782112c123dc2622cc450c46189c126821f19394fa6698839319e5317635e874518ba31b41c3835718c931163308c452b52198418386210d561cbc19083d50fb6385468a8ccf1c4230ec151875d06da2c0a9bbc6231c3531161d286bd0c463e6c6224c9d9b12386c6408d15071a) (q (ReplayFast.packedGroup 6 0xb9c9818fcb1fe20f3c0748f2901f602fc7f88151023e0ae408b8845116604443a2872f05ce0b94007862326ae48c47d3827305ee40f477f86151eaa0f64abc46159e5203ec05f8ff1023e0ae408887450e5e0b9c0a88117149a217c9818b1f1f95047e79480fb017e3fc40a8811f022e293442f86151eaa18b47e583cd163d18b630a8f55017e3fc41e880bf1e5203ec7f88151023e045c42288b3001e356230ac0bf1fe2054431186270c5a18549ec8fa68c5b18b47bf8f2901f602fc7f88151023e045c421882f1f961d4472c826507551d467e5862d1efe3ca407d80bf1fe2054408f8117108a22cc4218873001e1d441318c828ea318843118bf717f22fcc3a88fa726f641a23a8c0bf1fe20544331931a8c5b188431382068757023c06c80ac823f02fc7f886210c4e03fe15f82071efd003e11c82351071001643092b510be21bc5268151006e08c415f811f022e0c7418b8005001e03fc07e87750ea220840fa81f910d61b34492862c865b0374a9c40bf865a3d5405f92e51e520eac72c8897175e3f2a44bc0d9138e50ba196cf290756396419680bf25ca053ca188e8d138e405c7e5824901ea36321d5cf2901f638a419680bf149a38ac7aa814f022e0ae49f08f7f07563844117823310733f2c383906887570cb4311862508a201841d583bd20d2348422c889720aa213c224883909be13ec28b8e96875703bc01e905d2bf60eac22b906902be415412692389c5301247144e2b9c563f2c7178c831d1b03ec05f8a4d022e0ae416093e11efd38be0b4832d01de00f405f886f02a6051c82e8eff08ea49049798fa7048a3dfc0c1901704c650e2715c32d007a03ec05f8a4d049238ac08b8153028e417477f847525e538ae31386212ad23dfc1608c829c233ca407d80bf149a3d540a7811705724f847bf82c1202e38447e583e12b4538a6afc8fa69c2300dc7aa814f01ba0f4c84c4c4789be1462196c32d2a7d271e310862704ca4bb47bf432d817e21bcafc8fa7188e39641968f552606271c7bf432dabf23e9c3378049065a00dc0a793031efe089c97d4c47849203b46238d8d87c20a7a623c6270c4255a47bf80bf149a405c1608f2901f6045c0a78c46989f03ec6274d318582045a632c6bb0d56063c26992d09737039cace49c7938e405c1349438938f396405f866f25ca061c79490612b6252d2337d05901aa036c06f8e971cb231947aa432d88a20cb205fd5f91096044401b8fa7009202fc77f81471c22225c40e866f20b2036c5cd8e588cdf02fc77f80f9138e19ba623cf55175f0f947fe49c7909611d423489c720b92e6e3a286210c4e038406f8fcb1eaa0924ab4818302d20f9491b466f817e3bfc42580f90e6e1d1439e86230e5e19bc82e94010806271ea1d90548cdf3e9c05f8eff1c22212c44b893d0e6e1d1439e86230e5e05b41de9069085a157c20190550c9216c43c7866e912f3bfc311862508a20cb41d583bd20d2116482a844b0abe10b21dec24d0f5a472a1d5c4510e6e1d1439e86230e5e417422b9401188d0cb63108623138e416214bc0cf247d0a561ed8c14817f20d41de903d07560a547e5829708a201ec05f824902be0f6c195958b009e3e9c0248879006e188431395691efe076411382151c3a41a4324905508d611a482e905902a638a440e4297817e09240af804f2b5202240cf81a9007a3d5474b8e591a6248fa05fc6230c4a020407380f501da3a5c82c8e59017e137c27395f2852b0ef481e8295019a036406e80d31cb23d5474b809b033e031214acfa704520eac1de903d02be012444b8111006e2e6c1968295103a053c7aa819f1b190a563c7828902be013c2288d2120d209343d695a90112067c020803d052a564414b432d877a40f47d38049006e1884311832d103a1144690948720d10cb635e814f1eaa067c1ee83a31f360cb25cdcfa704520eac44b807500fe0204144953f052e4bccae043ab877a40f40af8fa7009200dc310862307563f2c11482791d2e06a409d8025018a020406680e501d23d5482c814f103a271e230942320ba1eb4a4343ab877a40f412483db12a20ae41d58e2f0e6e1acc3f743ab8756271c7aa8f291a624f0a1decfa70d7a1d141c283bd175e09dc74b8fcb01ce38ac1be8399072e56741f0834f0fca2e6c0d590649c571cdc35987f0877b3e9c44b8e2b1f9608a4746905901c20ef414b4e8d9f4e38ac7e582290d660e1444b87370fe20ef41be87e520ca551474b80d3052d38ae1c287370d6638ac3f8837c9c570e147d3887910be1af43a286230c4a1f948328e2f07ca0f847aa9017069e053c7088e8d0e0e4c5c71590689d1b416406f93489c5f09240af8fa7009224f401b832b066638bc82c8e291d1a41740a984611c222072746c78f27e21eb482a906928461924116866e9c5f057c12483330e6e1c1c99c80f51b2652642be813e9c5741543248219072a351a714c7450c42189c39780df01b63d5472c95692465389e06f81c09c23089c1148de59efe4c0c7e54d8d87ba075a68cc55f0c4618942b3856b20ba4b3c82a4c5d809208b440e4b298342050230ac0f10c2a0bdc1788eff207a0574594461598ba18524e3c19f033a40f45d78e968c2b0c1c39b872f0c2a1ec44e34b2987be4b8a4e3d0690c42188c68d8445888a346230ac24b0e6e1cbc4e3808500ee) (ReplayFast.packedGroup 6 0x13496f81d7034a06742ca400f801e4fd423786250c42530cadc4d1f8e6e1acc1ef87f09a330e541be4cf3828e392a641d4471489316e17b9356989b137cb274c4789be316a5fcce5d09de39b25fbc1a70fe12fce0cf8fa4975f051c8e34b9b90fe20ea42cc5b90ad6216258fd08b0ad23c324cbc3650fad156e296855a924f1f547a648978f3605da38fc6b30d5630f43874319a12e41cc2b58f0c84e74f6c13985630ace3c02139d06f0ad63c2210fd3050159047e2b494b0817f54f442f400f817e3b2c139821f0abe003c82e83190b0a415422b871f031a06040c58f29202e3d5472c8157023e50c441687b5a07e03fa38fc0bf1d960c64082815b043e003c45990611cf2225a18cc21f001e1cdc35d87430d561cbc77f85910e3e1ed483083190fc2308c269924328010c6638f9061017e3b2c10f87b5108a3d542af818906323ca2459c7370e86013c0298590801f087c2af82730c464fc42be905528063bfc007804d00a23a5c7d388b31eaa0524068892720d21164324822d132e203c5078f29020204b2493c00f00a23e9c0388073043e09cc2be8eff0c42188c34787ad1fe20bdc53648b3843e09cc2be8eff0e3e418405f8ecb0d761d0c41cc5d110890c6672c80d72961003e10f82730afa3bfc3da871f20c202fc76581670abe225c07b88451eaa003c0a48926801f02fc765821f04e615f477f871f20c21ed44228f5502ce225c091831927e2415435d86ab0c4622cc41c87d918462c7c26984db1fe211d40c485b3202e1e3c0074839843e09cc2be88391dfd211635d86ab0e5e211244bc03f0d564a1c093940f2656308a18cc21f04e615f477f87b50e3e41849f89055017e3b2c0b3803f0d76188435586230c4e18943978897202e1f843ec8c2309a6503c26d8475006203bc2d980f702460224103878f06322c7eafc94cd19e63e9a18cc2251efe3fc415d8318912f02fc765817f03123d547948e5901ae51a241cc71f0c291f669658e18843f087c05f8ecb02ce1f6210fc0bf1d96087c09e8eff0e3e39e441c47d9817e3b2c10f813d1dfe1c7c73c80bf1d96087c09e8eff0e3e418435d86ab0e5e16ac23a84d30fb2308a422c17d02fe225a41cc0bf1d96087c09e8eff0e3e417483082730d56188c5e68bd517a6175c2b48bbf12c2415238fc0bf1d96060479488391ea9087e13980bf1d9600fc35d87430d7a1aac397821f009e04140d59287014a02cc0c5818920c21744422421f817e3b2c31186270c4a3bfc794871f010a020c0b2816708963fc482e9055043e15a47d382f71a051c7e3da80bf1d961aec355872f0e3e06040be817f20c2225e26d88458fc2308a38fc7b504e602fc76586bb0d7a1d14355872f1eaa20e483088450312405c1aa87e1112e1c7ca6349c7809a458a38fd469029209cc05f8ecb0c46552c82a81c1296221842b492b520ba1c7c3c7800f1fe2507cafc87ad284a20cc9969068801f052431182f70786003c7d3831d24620aec7bf4897817e3b2c01f862301be037406890591f963a5caa5804d035e13f482a8651207a44a483483391f4e19246a348459eaa20e472c819701ae2114a3488971fe20bdc6268fa6912f02fc76589c71f960f841249208908b55ac72c48398292040405f8ecb031a062c80b8e59011e035c08f9431105a20a4972887110aa217c0ba81bf06b60f0c6268ff11f4e507c5f98f7e8f6b02fc76585b51e5239e4080818d0302062c80b8f551cb2035c08f92f68ea311d4a16471f82ce5272337c105250d185635593d484e7419413990611e5216e435d87430b96188435586270c2a4cac33746158d761aac139861509b641843a185cb184519be1038f7f1c0233040f98c2c8c2b419413990611e5216e435d87430b9602fc76586ab0e5e062480b87e10faa381a1e3c149038109ce05f8ecb078e41740c6818103163ca480b8f551cb2055c139459d8c46189438f43c7878e02fc76587370e8611d40b385ab1a22185405f8ecb031639640b384750b56157c79485b3007e1d1439780d729623bfc0828e991b9606347fd901706463fc41718155048650541338fca878f419482c866f1eaa037c79483c71dfe3464a5843c78cde3d542ce83af017e3b2c3a8818d202e0f1c1e18fcb17363fc23a8c0bf1d96041401f804f0316372a337c0bf03023b2a2cec0bf1d96167430ac1811ea9167682c80bf1d96037c794859d02aa3fc4a0f8f7f031a062c0e190171cb2217c13492e5285d167679480bf1d9606340c590171cb209cea0a811f84d2099c6f240ff8b3a02642d040bf81fe02fc7f882350462379207fc11f017e3fc40a882731dfe03e407f81170cde185207fc0bf1fe2188431382b901fd185607c804720b202fc7f88151006e188c312883f1086283c95c84512846115482a844b0abe04bc17b937b1f4d09ce1398843017e3fc40a886210c4e18547bf8f2901f6045c15c82068c2b09cc42180bf1fe21a5c79444dd81361372139c11f0cde047c82c8273017e3fc40a880370e6e1cbc95c804b20aa1854235846d20ba41a43da862d8f3a05da30ac037023e416413980bf1fe2054495c804b20aa23b43118625188e1122139c45108c2115468f905c823f02fc7f8815102221d14311872f1e5203ec08f82b905ce045c981883f1f9638b41398e97246245ac7d34273817e04443a2872f023e))) (q (ReplayFast.packedGroup 6 0x345a14ac1bd0321015606380df019a003c20486210c4e00f4ab480551c5e31947c3809b20463cb414a866f08623b4c82182c10762495214ac0df00aa3c14063800f0c4e1884ab48f87052a18ac8438e2f009a00f404d92870812319481180cd0e861d1408782bb141e217418b885520850c5e125809b007a1cdc3a186230c4a031470881af298248e40b3858e8577037c02a800f0c4e031c31095691f0e0a5431590871c5e013401e809b250e03dc7378fad00ba03343118625025a04ac2af82fd29823844821429581be189c06386212ad201547c38e2f1cde3eb4026803d01364a1c07b800f08123194811805d0d7a1d1414a9043069e0aec436887310860c5c782866f1a623b4a18bc05d05fa4d3a15dc1d900be0334310872f28ca07dc1b68361016e3cfc6a84295818e0aec1248055052a38ba15dc05501be031c7178e6f1f5a003c2048c652046189c31095691f0e017402f87450c461cbc7fc83c305c60aec668946510de22b418b82111895015631380c70c464f6406880550a163a8c5d18e9b001e031c3838eaf0c4e1884ab48e810c561cdc311872f1d06192462c87af1c45316638387971d5d142e068805517463a6c00780c70e0e3abc31386212ad23a04315803d019a188c23a850b1cee39bc741864916b61a7c74582f71a2d142e23a850b001e034402a8ba31d360fd406387071d5e189c31095691d0218ac01e8061019a1cdc311804f02c21a7c0448e8b047a3a0c3248dc9183251fc75688db1d560df42f8843498330764030805f10fe21d448f821728ca0c34336450b81a201545d180c70c4e1884ab48e81007a1acc35d850d183251fc01e80550c4e031c310956901a23a045d18c19009e137c74d800f0e0e3abc3158061019a1d143978ea30a423164741823d2bf20224745815b0a1639ca62cc00f07ea18aca3988d510de2324a3284190572154474c8e729833137c0688e9b001e031c3838eaf0c561cdc3a186211cee306423a8ea30b2215a46f94c1981a239dc00780c70e0e3abc31586210c46306475194010ad237f43248e6f1d0530660688e77001e18ac063805f019a18843118e6f1d0651cc32488db16b621fc34f930b1d150ee602e806107712e8e00780c70e0e034402a8eaf0c4e1884ab48e810c560334029859d08d204a427b8ba3019a03440638055001e1c1c75786270c4255a4740862b0b3a11a409484f718325474751800f18b215440c58e7298b318846ec4c199d56014c00786211d4e47f45d1951d1cf63a8c2dc854d1bad2e8e01e81bd0e6e1d0c3108e770b1e1a7c7458e6f1d060bdc0d98ba2979713ec09443198582392a0fac00f081257ac324951680ab026c0668055019104a631186252a210156094804d007a026c94380f7018e1c1c31386212ad2033439b86b309be13f427d81f500aa3c5421887f71832414a02ac627018e1884ab4809b0252137c27e84fb019a0154737800f0e6e1acc35e87450c463c7478d8ee11e5651cc0ec84310c92236c3fb83571e4e351c43f837d072e4d4a02ac627018e1884ab487070136013401e928701ee04a426f84fd09f607d43a2872f0e6e1d0c1fe8e6f019a0c6402a84318352031218cc00f0e861d143108623021e3b9c5f8818b0c56506470540558c4e031c31095690e0e026c026803d250e03dc09484df09fa13ec0fa87450e5e1cdc3a183fd0d661af43fb835706fa01543f2904080ab013401e809b250e03dc0638e6f0c4e1884ab4805506321f947d14319801e0fd4311864928e6351c46a83191ef60e5c1ca8c588633003c01d86210c460764315880702e6382a0fac7450e5e1cdc3a183fd018e39bc02a800f00761af431086231f723e3c79a8f1120ea42740ec83f50c561924a398be11c1623540d4880706ae05cc6a74129818e026c026803d250e1d0c3a28129021e062431386212ad203dc0c583191cde017403080cd001e032426f84fd09f607d47dc8fa907ea15ac1dcc3b9025907d63a187450252043c07b80c700ba03340fa9407025609cc17b94ed049240242b58ff483eb031c030805f10a2212c4278a0f10ea215c46c885d179610c483a8f83203a16e40ec81c302f20d741ad81f48863003c1fa843128e615ac383909c9797003c79a94a31e552dc61fa843090ab0ec40e14319819a0c640644213842604aa18cc12900ba018400784df09fa13ec18c9073025a0fd41dcc84f11b210c2063c0dd01be1d0c3a28b711d963f4c026809b007a4a1c063812907723f6c2f9c18b021d0ee606e8b711d96037c7e980c7009a00f404d928701ee017478f83b909be13f427d8fdf1f9e16e42b585f302590ee67658b71019a4c92063c04d007a026c94387370e861d1439783b91dda031c78f83fd1fbe3dfc98c883f149a215442f81c31f423f6c2dc8bcb02f206a467e83871f8d3e860de818f2b9a3f0a7bfc04d007a026c94383b9001e154c7ed84c925a1356639b872f1ab13dce07d925287873fe41e190229eab18843138fe32ad220ca794c85d03813c26afc8e8c9e03093494b466f809e19ba77fc3cd21313b2e06e80d71c8d3a5e0ab81491e113a3602580491f512c7e58f90729cb305547ff4e2f81be5112715cddb0cc63762714c0991971384635986bb264e03140d785029bcb424ca269078951b04045464d8d849a492a6acc7b10f3205da690c7370e86) (q (ReplayFast.packedGroup 6 0xf7c96d43b98e6e1d0c2018590857b07d406380d9019e036c02a80cd1eba3a7c7e982bd1ff241ec39b872f0f66225a15ece6f1f5a41ec78287370d661d0c35e874502d20f9495081d72086069417e90830b1e1fdc1ab856719da338c1c5837c83eb031c06c80cf01b6015406681f51eba3a7c7e9816b057a0ee412483e5254a075a1dcc7370e5e1c0423580c701b607d406c8fd3019e3a7c7378fad009a01547ae816b1e0a18847fc82f71b22421c1dc87b10f321112380c2bd018e033c06d81f51d3e013402a8f5d02d603647e986b30d76140c0d292db07ca1c0423c8d908e03031c06c80db1fa639bc83583b8857b07d406380db01b23f4c0678e9f1cde3eb402a8f5d02d63c1406687370d661d0c3a286230e5e0af423c846b20d60ee41f292a103ae410c0d283fd05fa420c2ca87ef1986342a1dcc0c701b603647e98e6f1f5a3c1400784090d761aac26b86210c463fe417b8d1719ee104c68042bd9cde3eb4026816b1e0a003c31086230c4a1124380869f01123fe4121824b05ee3e1c843906b0c56345a0fac0c701b2033c0668475077205ac0fa8e87009a0af4a6b8c870e03005406442bd83ea031c06c80cf1d0e2f2c1dc816b08ea1cdc3a184fd0b2a16aa0fac3b902d611d406380cf019a003c310870703ea014c5e58e771d5e0af47458e6f1d060bdc38088ab04863a043158d0c8e03003c310804110aa29ba15ec16b019a003c31082490d3e0104740862b260107d645681f51cde1c1c23a8839057907d645687071cde2fc40fa8ba3057b3abc74d86491d0507d673787450c42010401f8701145207d4a978a4714de0af418483e3158128a63a28701007e01047dd93ed201a0bdc51448ad8e0e11d43a286210c4639bc4568a751746010401f8b590e0229cc52593ed001e1024315951727d60bdc7734ba38e0e05ac23a87370e5e1ec4690932e94eb003c31086231cee3abc7418e8b05ee29d468b8a730c563b141218e80915b1c1c23a862310723abc5a1800f0c42188c34f930316b221563158e80907305ac1f282490d56013434f930320b60cacb04801a877311d406380d9019e0154066800f081218843118e7d1e8201345e587071cde3cf4b0283b90d3e0104aea8b5887733dbc77187370c461cbc7a387b105ee1e6468d42bb895a15346cc40c7818e397402a8e3f05760ee49f881a51c6a0354730859f8b3a100e234940087730aec0638e5d00a6015471f80cd0772167c71a80d31c8e100c9a883df00f20a7a201ce6d0e6e1acc201459f9cda015471f87370d66068c201cc291ca90ee602a8e3f001e102439b87430e8a1cbc1fe8181108a39a215dc0551c7e003c20486bb0e860aec0c088391cd10aee0638e5d0c46189415d8e6d07721674201844e8773003c20480c71cba0aec73693f11bd238e41dc8e3a8807140473080d51c690ee62af80f900ba4c5215dce39018e397471d80551c7e017403080cd001e1cdc3a187450c42189c2f482bb0abe163c0b5846b03ae0ee42a985b31cd2061c729907d1c96081c1608e428773517c71c42bb9c7203e400784090e6e1d1439e86230c4a1cbca6084031ce211ac6f48e650ace167a063ce3b0e6e1d0c21480c71c7203e415d85e90b2a0ee42b58bd2877315ac2f4800f07ea10a402a8e3f0e6e1acc3a187450e5e0ee45fc8e3503461fdc1fe8c4706f90aee0638e3b00aa38fc73682bb1c6a069442a8e6101c2391c7378e45115a38e471d800f08121d14397816902d64c0c7268de91c860b9c15f8c8a915b38e407c80551c7e017c06681d7075e0f941f193031c9a511c62d48559cda015471f82bb1c6a069406694ac8b3f374c2cf42bb818e38e400783f51c76018406a80d31cc2391c3838e710576215473488ad0c564c0c72148ad801e154c20c88d1108e4c7a42ac0551c7e034c7238e3900ba061c7298e4b05720b049788e428577035473080551c7e157c2b48e6502d60ec2063ce3b00aa38fc0b180c70abe15ac2b48e6d1cca0aec71a80d51cc20ec623a85aa8577157c02a8e3f02c6033435d874310aa0694730818103ae03842e88e471a3e183a063c00f07ea38ec20486bb0d56031c26b8e611c7a040415d8e6d09c60ee215dc0d51c6a03847238e6f1c8a015471f81631c76033400781a5030239a425381d707ca393417b8cf4818f015471f803f001e0fd471d805d00c2031c71a80d31c8e1c1c7388e3d020204b4427885311b2243c21a86491c8a014411e8dcb29aa03fc73240c780aa38fc00783f5085238ec06687370e861d143978e3d02020ee426f80c71cda16541fe8181001e102435d86ab09b639a4a4885b91cca15346e640c7801e102439b86bb0e8606940c0945b1cf211d42c8860c80ab018400780d701a2031c02a94211c6a1c1c7378e711c8a2f2c72e83f50c920aec71d8e3d02020ec442a84352682501a42acbcb1cba157c2b48e650a1711d49b643b180aa035c15d8e3b00c250840688e35018e39bc72287071ce22f2c72e86490762003c1fa804d019a1d14311872f1c720f0c2b48e6508ea1a7c9818e4d05ce390c15f82f719210f0ea69842c8763003c310862300822d643158e428577015406b80c701a238d47378e4528421c1c7388bcb1cba192400786210c464c0c721862b057606a45f042bb8e6e1acc35e87450c42188c72a83571a8e2f840d587f71a32) (ReplayFast.packedGroup 6 0x1ef450e803f0082010c36a8a5b0c822c5c5b386610efe084418a916f0a9643824eec9c7273e0e044ee89c6968329a45a088e384ae238a4eec37913b90aae3b082aa95b31d748f249dd93ba0dfc56c8b39874624da56cc9dd0f061d841bf807900ee0cac3d9807b068616aa32bcb0f162e195c4e94a3784ae09544dd4a1396ba2a7c55389ea93bb12945a945158bae4e22252c4a50a2a28dc3fe8b39142605dc36b939f2b8a0de452089dd10362a4251bca37094b12945a54a3795760dfc9cf89c691171d843ed459f972224c2252c59f00ee01d403c807b0ff21fec2528baf162d12861b686cf0c321282252c7f915b21b3c2cf87bf0086282451b8b170dd60874587861913a609441b684a183e612948f984a121c625ec1a58c7b1289128625084ad25861a9a252c36d0d9e24944978921128e222c4bc8271094a438a63dc4a304e131963778da496231d343ac8a4e8b3f167c5888c971622010c10e807700ea01e403d930118ca2b6658887cd00361b6456c4c598eae17bca7f4a5b8daa31622cfc59f0ff6296a4e4cc291391316e1cb921a8b3f1f347318a1307321f3462d8a91054e167c51ac2570eae1f34021821d00361b1c36c806b1af231ec90b85dd139a28d4acd8ade80d700fc020835900d634b262dc7cd18b6322c2cf4c918082010c36a864118b219842a18b669917010c10e8b390f9a006c36c8ad918cb17742098a4104fa277262dc03f0082097c1b7921098b301040218f80946b1f3400d86d9192e28d24c7c211131d273636c89cc96b3010c10e89ff16b1312e1518a4a988f17643ab86cf1efa2502614c4130bba09f2612c6d90035306e3c2867713bd2fe61ca836519b509f6871827d23e52fc636f8f0e97c31d6c9744bcb8eaa45325d7cc9715612e8e10589fe96f3011c5d749e793fe279a588c7cd0b3d22be3bd88ae9613104c0f9915c953b0e2c0814a758bda4532525c619245d291e1339146947712a4a7a4a298cc22a9a4e3cf6d1611249e2179266915b1b4464e421f811a033c10f923e8def2ddc53f86f721120ab4552489784aa30ba42ac75b1eb51fde88983612ced1c0620991f28b3f05dc3fc8b4a8a2b1d9c7c24319a9ea139c28a4317a6c60af698686968577052498840c78d964e0a055c055001e1d0c3a286210c4e1cbc05580c71dc606140be81831e1a3ac40878ef70aa60aec73b80d3057a3bb478a95691dce48cc3159428857b031c06a80d31e0a1c1c77641f589ee04a2063c0ab00aa033400784090d761af43a286210d56189c39780c702fa062c0c48f171ece1f847a6835503ea55a415e8f5d09a603542538e7d124e34d46d583392baa0c5c7a842bd80aa02ac063817d0c4e18840fa95691e2e06247a686ab0e5e062c3f08f67001e102438395d5057a39f404a83190faa188431186271c4a4f64b02431980aa01742ce812909ee157c9878f6a857b189c3109569001e10240be87072baa1d1435e818906aa3d34355872f03161f843118e6f05762f2cb0281231a8e33441b18e2483eb02ac063805502fa06243a186bb031617447a080d31cfa0aec09181f5283e4fe47a38d591edd07d6355872f0fc23d9c79c95ad26cd031e06380ab00aa017400784090e861d143108627021e0aec0fa8eb31cfa03e406a80d31eba3d0423a95690e0e39bc79c95d51e7a0af40c78f4d0582045c9869464857b0334055803d1cde0154759800f0c423d9c2a98b1126261a7c5bc41f58e861d1408780c7015600f402e86bb0c42189c397816b030a060c9d485d103ea0354069870108ea16ac2af82bd2ad21c1c73792330b3e3b6481783191f19167e00784090c461f64611849f281e4a1c0298eb900a6003c07c855326aa28ec80e82c11f050af60078f1f1fb63aec0808553262907d63a286bd03060d543a186bb030a1744007816b057618843138e731d4e154c0fa95691d0e50ac23a85ab0abe51820fac00f05760614753855303063a449d4803d0e8a189c312872f24661fdc74040c7815600f400786bb0e861af43a286210c4e189439780c72ad20af4087859f030a060c9d492330ba20d540fa8ea31ce63a9c7488e810aa21fde1608a3b193232dc65e803106ca176c0598c1a83eb1d1405580c7057a167c0c181850e5e189c310956924664ea400780d50e021c1c0fa90931dae3e2c814908b0c560b049ff47018e861aec2e8800f08121aac2698c2320fd07d631386212ad2003c1dc859d0e0e07d476c8eb7283a3b7c2a68dd083eb003c20486210aa207d483c901d1f0657aca1441f581f207d22cfc05500ba003c7b08eb31cfa154407c80d502323d7441f83b90b3a283ca1d8f58857b02ac3a18745021e0aea0fac56903e9031e05587430e8a043c15d80c70b3e3a8c2b482bc8b3f157c06a80d31fa63f5c2ce85691f9d0af67438e9b0b3e50aa063c061018e034c73980f903ea3a8a15dc03d0c4e18944e341f580c2003c2a88a9c818f003c2048fd71d764f3c07c8a9c8157015402e800f0812031c06c81f5057a0ee42ce87011f9e3d047768fd70ad20aec0c08ebb279e03e49aa80ab18490aee00784090d761aac26d82bb1fb51c0615e81f50772167402a800f0812188431187070e0239bc3fb8ee31ec23dbcb028f590ad237f498194089073243c07f47f78e0e05a41f28d932b151c0615e81f5088b1cdc38392728807)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155e99f8556932f1b444cb4a098fc63132501c7fd11dd27ee3ad941693f31b2c903458d872616324eec36113b900360a3800c930705a44c1476f88a62dc2035c46b00d510c607384308ed30344a27474b87421da229bc5370edd17f62fe874a93e3097c82b49ed84be4092171c25f05c50ba612f82e885cb097c172463584be18d24f5c16502ce1eda33ac7c70ce90b1e3ad82c6902b1ddc40a48fb8f8223ea334c7770cd1279e1ba918a93c7097c91949dd8eba59d24ebc7c12ae9275636a8fe093a700eca4548138ef6204a08bc01508f2092c7624019aba651ea006c0f9022d001e2548007105a02bc001800d0031138625484e086af1af41ab49d18ffa417a4e4c761139127363b087e093930de43f049c78f1a575a2a2c76100de014c02780730e561cc42a249c58d521abc28349c38e561cc42c8476b87221daa4ddc053009e14d4a9949ad92824e1476a458f8b82265428e86d909161bcc3128623001e53042048507224a4edca194503802a17044ca824b0a3a1bcc24589bf0a06546c073846d24721cbc3a187372322169c516858e862f076418b42e784be0b9a4ccc57d20ed260e1f292da916b37fc07f48b19eda2f322c3c15f027605042c3935c807f1b6463289ff0c46025c72093a3007e493492293b28cf719ec71b48a784ce0eaa3fbc015250902c613280b1001607da39ac47127924f1ca5e83fb291a15fc73386890dba3a74a4146f781a23dca33cc15101ae0014927465787ea114c20c4641806a036c40f462f848a0b6c9d393468abb00d4067880e8aaf059c23885b30b561eac3d287ad29ce0b7c9a3853729e5152e0aa953689c3035ca5a44af8eba0d8412a87f716060ed455344a5a3be47821b4c14d029646a218acbdf17420e545d542b182be48d412f832a850b097c15882e88437053409641ed8aba1c5c2ab407b802a022434f824b0f6101e600a80f50ca21a7c3d840778daa1a04aa14075802a013c270406b8afe4f2c016844a8087473c85a84a923890106014849121f607b201fc6d90dde149433c8708807b00d406b9492803300ec254845b1fa100564e380191576325c00a4019802a01040218019007a285c36a9342807b006403d8a1d007a1d5430c89f900d627ec03a83af126e558c1d186070c0226ec50695031421006603b803f00ea0ebc035801900f201ec4f589372ac6496c4e183a30c0e18244f389d51032274203dc7ff007900fe03b803d051a0dac00c807924b600fc4ff8b4080ef01ac5484075894a28944f8828d007a01ac2528aa506be28941d78015003201e492d86f714fe238c4ff8b6e80d7005412f8c5080371d641b18284802b290400a8abb003600fe01e87ff168900f64ee8b4a80670a94697940d1691006e00a89dd0086087400d8a2116be2b2c3ae89ed2ae607cc1b38887113e4bac53d401b802a2774252801b163600fc252807900ee01d403d8043043a4b9c61489f08037010c10e95630bd200cc00d8ac1161e0da46238b2d0c0226b200dc0332afa00f400d8a09185226ea01ec07700ea01e403d89c91561006e4ee801b0db21b1cab185e90f061d6403a807b06d200f44e993ab188e19844eb8f910e2100f61b487592ae607cc6148887113e4bac531403393ba006c36c87590086087401e89cd14062b7c1b4957303e6221c44f92eb006500fe6128ae8807b27746128aa8806727746128a5e802f040c0f98982802b00cc4ee8a41002a0d641b8801713da26ec4e188b113a627141518a34802f01e400c925b13fe277400d86d90086087401e8b19151628245898b0f15a61ef451b8016807b01e400c925b13fe277400d86d900860874020803d126e0e1401f8a2114f62d7c5b58ae303e608442099142807f277400d86d90d8e010c10e803f146e1a442ee82a5146a280a01fca9718522a1a01ec9dd094a28945bd8a7f154a0a8c45a8a34806700541b88033002a0d645348e1f143a2a7c5ae8cb319523242019ca69006628740e28a0880672904151875d0c5200541ac89dd006626645b98a9f0d92095c65983930d2227ac45d88b9242e284c0f984e50696227c4d88631059212bc138872908be05441859497269900ce2528b5313ba00cc550839314a627b2019c30d00f2006492d82a30eba1b2401981f316061984331862f2b5e32cc6a34033854618a44e28cb3038a195a00ac3151482277400d86a9094a00540198b7b13da4e6c1b08aa080671294035836d138a4e6c4f8401593ba006c36c8043043a006403c925b13fe005453d89f9138629bc52f8a730f7a094400bc6e70941005603c801924b627fc021821d0082277400a8a2113da2d7c5b582110e69005615180790032496c4ff89dd00361aa4021821d008212943de801513e226ec4f389e32736084410d913f0c5645ba00ac0790032496c4ee801b0d52010c10e84a500ee01d401e804100f600549738b59142e4e6c1088a97215644fc13288e2802b01e400c925b13fe129402081f3227e0054512821116dd005602080790032496c0f9913f009200f4852804322a200fc86e875905460ebc03b80750066005c00a8783126e4dbc062813b217a229c87880cf060e0f740a38b03222e117c1169098862b01044ee84a500ee005c00c80791c3e2ddc52789eb16e60db4588925b066229dc151831516ba07cc453813f1cb604ea18ac9dd16e6) (q (ReplayFast.packedGroup 6 0xbc487a4ea385e60bf48b34e9f85e60bf48b442bb85e60aea74ec0951c853a6e0878a6299b3189466c4e8b81be011c0a494ef29b93a0e0238e829c3f037c70f45c38292170c0df4e87a49e3b24a544e619cc2361a68fcd1f040e189c3a44e858052112a741c049008a42ea740c051047a022266dccdb0e76450273ec08d28f539ee22d84189b2301346c842dd85ba02da73bc051011139ce56585069ce3013407180889cc734143f44e619aba176c6be47f3839e0f743f94e5f8df249c491e4e5d879236e2343c6871b0d393e1f8816b03aa0222726c4c528f9392e029846701113916012813e843f09ec10f4e43988202f271ec6270d561d148bb82e698db512c6364e3b8db247b268ccd19199d38e624f94bc9c6f1aac35d84d68edf139ca74883d0edd38d612f82d50e9118ee31d84269c5f0554a7544378ad250ec9a084368b23429c018430d8f1a1642180c30d04220c0264ec02f2775002e13c800a960300441848cb08023370469c8c710b1a33ea004cb010aa200240088c9c9c4748740c3939e97ef2fdc3f7400788b6001a70fc0d121892c5e3b18b1697b71e145ed4e1d82d203cc3fb4e1184be4af2706c14d0ad21682596c04d1659382e0ef8200951b04042308a8d01321a7229fc6bb0d66141a202c5e70a7e10140c583ff09ad381627394e9107a10ca6ffc05308da36326fec0ef08de52ea6f8c6371ea632f43a44de981d201340b687f69baf18dc7424dd382d616aa6e8cea1048232a2322c30d02ed078631086452bd200ac0f092c89b9b079c36249e583e630bc4f2915891fb10bc4ac88fd24cd163e2f689408ae315c42c74dcb972e2eac5c28aa717ad325615282a7192937268fc95669b3336646034d1d9a3a30b26d5cc750bda31da6d2c6d3002d34163bd87770ef234126a8c2a51aa1163e2c78c0c9b332ffc1c98bea9b23039c0444ad58c1e183437c937494132b545ef499b8fc6137c5048611133535661cb8b8a83cf079c12e8025056d35461518ce49a9f1ddc20e4d3180a209040444d2f9ebe17a44264d2d84124dfc19387b69a431d6c90795aa9a3f07841034017854a0d8400b4d1d8bda30aa68dc6af0d520134029850c9a3333042f68cbe97d31d6c3af8cd495ab469c5ea4a47a2ae291c1318269215d291e52390a894d72b6456a91f28c5709a43158c328b1f2fa41cc8bfc8ae3163c53542ed8ae235341768d148ae315c41cb839518ad02fe05f913c86031dec1804d178d9a3e22661c161036132266618c889a17449c88c82bf21b133a60149630980717bc6104bef882624b447c81ec97cf33a41518ca094d7300c1c98bee8b1f0e5c1ca8be68a07120c535437784be0ab41bb950a8683140c2c783409a030abc1014cfd846a3bfa24cc2a506b60cfa20dc499083533de2ff8b12895f0a942574ced84060b8a327c6e70c9d338e676925a86e70dcc9cf8ce299db08fc12087b080fb01f405b4ce3a0ce488266fc247049a0b9a0e5c9c50e1d06ee0db81bb039604fa66dc37b20f9292e1528a4a99a317b47034cbd88e60ffc2114cb78ba204240934cab8dae1bc43844ca985c60abc92d4a3d806a036495c469d829a168451e821a8d331a7434c8ee4993b52dc254933a993318843b18748909b26b47fb8faa842700dc0a780dd101d002e114884d106e02ec004800b0425325e0b394b8992315f40d0813c8807069c2014c8b8202159c09640c189d60302643c7fd02ed31ee06795d3052d31461d281b4989b0e5c9344c2584860b8a5fcc46909f654aa5edc7610cee39049d195d71df21ebc23a816d00f115b63c28c650cee10a43d785970ad92ebe3bd8d1c84c31b8c13048e991d220d25c8c52327f52deea4080b696ef092c11e864a96e7194c9184b7189164edc07389f50a0d2dbe3e08caa96d712342034b67873a24da0e9c1d503a62c6a5afc6810e112d763c187b296b309141954a75820e561a24ec7bd0a5e3ebc24e4a378eb229d2161c399146d09ae1528035007200dc54e88bb11720d2c44f826b079e0b0a5a9c6f907425a0a5a5c2c90d7e09c25a4c5e91c091da613d8768968b0bdc93c482b81b208a441583aa802b00546434b41802a337a337c0150cdd2cb600a8ffa9637005470e441b802a106a455c01511552b1600a8ac4963300549834b17802a4aa2389c0150e25257600a895c962700549d74b11802a4eb2587c01527252c0e00a8f4495d30054afe4ae3802a57d256fc0152c512b4e00a92f295970054a8f4ac1802a54c234fc0150d3d2aee00a8fee956300549da4651802a1942554c01527392a9600a928a95430054ab74a9f802a484a54bc01523a12a4600a8df0951700547064a87802a393a53fc0151b9529ee00a8ec4922700544894a77802a479a539c01525bd29be00a92be94d3005494f4a63802a4a1a29dc0150a75297e00a9240806300540184089802a022252dc015244d294e39d87b283af01bc0eb4a4f805e530251bc211146d29063aa8e5e946f110c9448598946b0774ab486d522ed289600a847525ad28862629474943b039c5ed46a588c21a9234ac7bd0d2914563ad8514883b1f0420e40b1845e02c215dc1010575285e3688bf889431ef4250401b854a006a1e3c0d7078d1a461b1869085531ef41544a138d96579a396c0990e590c0e3ba830294231f04a87433b8eb20cea506c75729fd) (ReplayFast.packedGroup 6 0x49741ac850f093a08243348a130de62b3c19392b71846238465c8c271b3634ec6ec8ddb04aa1b8c25048e1980623845fa8c33186a30b4152861914821ddc20e897891c31efc36882551ef225ec4bc88e1186232847008e0f0906186c59b4ca19852104ca928cc0986332b46d08d9f1b460a9430c8d4e9427025c287837106f61e1c2d2852900fe0b445098cb9184e366c6da8d3b1bb2095437484a094270dc41bd8359180630c46108c1d186617745099283148130c660685dd1ef225ec4b988e1242e30c46588a13198d30c66148c5b18f130366568da1054a07cc4d8921718b631ba601cd331936301c5e3cc291a8919a6104849d06e20dec92e8bc720762b3c1938c3924ba33347038da71bbe352c70c82a50ebe120c29786d304aa19a25f2c6d3090614bc3344bc78412127404b925d0f0e169403f852305a230e43df837106f649746e28ccd1b4e377c6a58e130dd211fc369841304aa1864ad991f296131ba436982550206487c45f871d1da1151e99b8d428413127404b850f24ba169c3c385a504120c9c294949100fe03a41688de11c422a3c2a38c3a951f17746d4454786f637841ac8f7912f623842a38caf196a284c66a454786f60dc46f08a3f04aa1b4434883851f96151a51fcd37194230346148d52864f3fe48fe4209812e143c1b8925d06b2308c51f8d4d041240ec37992b71bc20c9c60f8c3118661b3c241960114810c9e1bd8de124ba308c80b83591ef225ec4708a8f064e073c2a3cbc718522f92193c6d104aa1a441c2854705ba0c9c1f74a8f995e331466a84132a4908261bd925d1846405c04b807f05a2584c6f082091b52333c61d8b091c290b4603b8763043a0b44809454784aa1b44348838507de064c3d58fe2893b169c3c385a50a4e4dac0e8c6d91c8226541b8837b24ba0d645b181d1151e3f1482786e1093a350463b8b2b1baa30b47018cc1072e316c52d80890eae1b4430d8777054a006c45d88b90d1213944ad8e010a8e47ca24ecfd120b2308461a8c2717ea300c30d87770eae0a9424e50598da2095482c8ddb1b6a31cc3bb85ef1c1a0e5c4c487e8a0b3176462c8c7119620e5c00d4fd19a7634e460386d118b13f163408b1b167a2be45868b2b13c21b3462c4a8f9c8249746e28ccd1c0e377c61c8e191a9631fc24282a50ebe14bc12a8777072e1a4c33441d186e20dec54783851f8a07441f74fc59f8a296a547ca3f1bc238246408d4d199e30ec2ec89da947f497471049db8da2006a26cd0ef21b6446c7e8912a891b123426c426b96a22a3c4ed826b147d3c160268f04a0af122c5d6449189220322268cd131c2638646048c38891b123426850558a6a174a829c7870b4e01e2821c0d701a24282820c45f08b2470281ecbad0bcd40de0278139035229fa812c4550785381622a8e04a03305dc04c8d9aa02f0dfc2f34c6da8964fa46364fff812a00627fec3f508a610d20f2c1e519c53fee46984349ff347ec2f34ff790be44f26e6c101280d1d063a08dcc9fe714d49024faf81a20702003c0db000d006606f8018808302cc020431988aa0c6263ec14f18f938363e095fe9a43115c7064c958bae34825f3cc9517cd2e463798b9097b71b5c5ed40c181aa0302645c157191509ae1b3826a8abb01142ae474b844e4c2a29fc53f1f5d19ce36b867289671bcc25943578e8a0d5a29bc6010e95124e249853695d300ac574407988ea01e208dc03702350c6606d831898fb035c63e4ff1871a51727f7c8610a953f8e1bd8a749aab2f745ea85d917992b2e2828d550a12014c5654fe19efe3f7e6c48d6b0bde35f27e8c2bf19e51a263b186890f6107fe0ff83829f9f2c345a785d916553f2e0d8857d036d3f1e0bb872d24413ee60bb89d124410b5e16b8d869aab14146aa8faf8d761acc2844fa78c0a1412179c2f305e243da7d2cc770bb231fa7d1cbf107053e868678459219907a636181e914d13e46231866c9a3b347461d4f899be64aec70a4f8182aa052487e4bc581a2035c84f4b9d84862e725e1c14f21cd267e01b899e974b35042ed8d4a973b0b841044b899f0247725c0cb81173a2e245e18ba5178a3e161b288e29f070c841f84e5d88f216aa6dcce5d1b713cae0b685aa833713040cd4db99e5636e27c0c4ef21a90b5616a82472639382e70586c48a632f342988bdc85970b2c1c144bdac6a12f2002c00503913dfe6c38d6b1afa28346b846958eae1a527becd4b002e384a7b9c72f0e8a1d0c5434f5b870606527a9c0b5039a065a7a2c32105c53cfe11591749e6b1ec408382de9e5b304c1b68ca69e570f2c1e2911e8fbb1d843ee4f1d81da01ea78dc07300de16c25dcc1491e192ed65d98bb9188e2ed2788c25f05b21ec2787c2352131277e3a487b10596277a782c0e700f53bfe33f808885a30b447f94eed892a122c2f3400b8296002a772d33f1dc139160db81b5019205847224ee18d561aec2694d018d561aec26d42e185c20b922c8d3bd0cb21642170cd0105c13a6e3a287431d352b0656082e4815304140544ed79aba361c2ee8d709da701cc03785aa80170bdc0054ecb88e25622157c2af05cd3b161258d908a7f4fc429f495792ae58b46c34ebb92f2437c6c14eb9829e426275bc3cd1c5d0c6e0aa831a9d5f1b6c9dd4eab806e00ec01a90a29d473a8c8cf910305ee45ea751cea321f2))) (q (ReplayFast.packedGroup 6 0x1e1c75681ff0b4e16941ac83830e3a097c03d807f0aea167c4dd838b0ff6381c2978e191e0637124efc6d926662f04384457584be025c3c38c650cee15d44ef4b778b4a169c0dc8209830e169c3c385a50706097c7828208937735047e88d4a8b3f35347048e211c36371c61d82550da247347bc41b987c60f5c0dc8a728b2714d43e585a50bf605ec2c989bb154a1abc35b93650b3d15662978558938f169c3c38b770dde271c51293a296ff1bc4b1049658efe08444b24b379af20cfc12a8b7e8af707fc90e81870b4e1e1c2d287611e0a4974104434997821ec2104c3a51f9507fe3c3835903fe1f1c10486f10f76558c1a192b72c4a339c1a485e90ae615ec9b28761209e2f745ea8b37179908260ff83430412300a606c52726d1300e3c383a30f750ade5c88de083ff0adc15581fe97531abc35b870e856f0adc1bc81ff841207fc5d88bde856f07fc5e682b703fe08242d387870b4a165c5d886d7243a17547208c03165630345d48dba981b0b1c6be4c038a5e2edc7208bab13562f641c5877712962ea45e44bb59c0e1fec6be4bb1976e2e2e3fd8bdc8a8f2ed45d842b797be07fe0ff87cb056e14d42fd859313762a945c542b783fe151c15b837904122e467b18d70969b1d6465c42b783fe0de42a3820906b2165c15b8b4d18462e443fd87bf1a2637147038da7159e120c70c8c7f18721b4c7f84b919ad635746c38d7d0de61b3c3ab852f0fae25e447a92b70aaa104c6c04b4d841226545c88d6a856f151c104835909be1ba415b8b4d0ff62fa668987b91c0e369c3bd838f12992d3626f871c856f07fc15b84df0a8e08241ac871d06ea2d325ddcd131c320e3c1304b4d97d21fec47bc52f0f7e344c70c8ccd0ef60e3c3af82a30612252caca8fa48e3b3f8460986d11b0d151e6f081ff06f2151c1048b631c4236247048dc71a2a2b3c4ca8e1b190236a424186cf1fe230ea2a3c1ff06f22d8c0ff878706b20dd42a38c231c4238246d48d151876333c3ab852f1ef230a415189791c2a437c3b189d51c35151e5b18209056e38846c48e091c36345461d84850da23fc464042b78db239020ffc1ff169a07fc36b8e41056e151c38e8d3b1baa376c1c588f70eee55642cd89891c1a0954613471d8a8e07fc15b85a50b2e1c7447bc761243a1b5c3c385a50702061c2f28689174e36546df8d3919623084369838b002d1c7636b8e410f0e0b1e90e85d50ec20e042f28689058e0e2c38e8cc11c0230b46d28d9e8e3b1ba4297965d1296245c48a871d0eee30c4b308c34858f350464d8d33058e17bc3af8eea8a8f07fc36b8e410b4e16945ab8d4d1c12386c2a38ba91b8d151e3c384850f861d8490e8359070217946678c3b0d1236a415282551c2a1b4ca2a8d16864f12e438741ff856e07fc7b18de083ff08245c98b63056e08242d385a50b2e0c9c2a38bbb18462fa43fd81fe867b36542098dbe858f585469941ff9b4e352c5a78dc50de62b3c70c861b0dc61ddc1638e1300ee1b5434081ff0e1a148c04442c78a5e1d6c20986cb192a0b1c2aa833d16de23da5ddc99517231fec6e2486992562c6a2a3c327056e0d642cb8b9118462fa437485ef090a2eecb2e86c70daa205c50685471c2621a461c4b9197222fa63fd8e0697231b641ac85ef177617646a586d9172226148fb8fa51966344a5e0c6d90d022c6c29380b509192eee2f7965d102e262c5c8c7fb1c82352c70c838b04c119a61c48d78864f08242d385a50cd2371c4ca878706b21bcc3028b91064e1c2c68d83830112097c19187b097232e44357892a864f0c9c5be8b1a89ab1b6429380b509aa1c3a334c5a70f0e16941ac85971c42353470487570bb214bc3348da90d9e1f5c4bc88f50aaa1024209821d1c2919a65ab86d91c82386c30d8bbb0e22149c0448c81177a38543b18668977b29043648a1112f52eee3408e1514821b244bd8a1119012ebe191808897531bcc4958b9596361c2a15bc2090f0e16941ac82b7172a1b5c1c0921d0ec22d3472081870bca1a245d38ba91aca35bc6938ca3182235d46ad8d73054a095468b86d323852ea62cb8d7d1aba35ac6c085ef1f552e9e2d386f30c0a24ac385870f0d1a2c6c596804f03652e5615b82091726276e4ed8d7097271e1c29a85fb1376174c20d838297174d942a049db9b0e35f469587570bb2304c50b8cee856f3624104c78724ba08246738e5b056e1bc475687bb297e4adcb1285e9070a308c1ac837b17ba276c5d38b93177a2e2c367801a971b0a9c1528c8c93b72cdc5d48b951706276c5c64b37988e2eec5e08a3f8d92283215bc2090f8e169c3c385a50de23ab4a5f86d9209e15cc387868d26ca149c58d949900420dec15b4a13a3f23132393cc93072e35e445f898d04c22ebc6264689812e1d8c36a82d10cd3518c344449d8d9230ca193c6810d1a198458d92e72b322bb2104c37106f649743c385a50b2e082438893230cc21e9c3d683270cd20fbc1c2849d14261c9c65c8c271a762a9c6ec472786e20dec1ac8c03147e1c9c60e4a3f8da2095460685dd2b321a446634a139b4e333461c86d31ef923863668016893b0d646f08e21147e2a3c24e8c1f0e4f56646194669839e26ac0e9449d97d21b4412a88ad0d221c9c657885519a90c9e99180970e220dc41bd86d90e1e1adc5d68cbd19b2108a104c37106f6) (q (ReplayFast.packedGroup 6 0x6340c385e5031e01ec0dc8bb703a23c148298a870a7e15f41d3964f05da41420e8c6b30d561c2c3d693dc8373169c3c385a519ce558c498857d0d1a1364543407b831e061c0c680170d661aac39785a70f0e169403d8f051532136203dc7430e8a1cf43978fcb206e2a1a00ac5a5002e4fd400786bb0e861884355878706b200545a78b0d1a222cf42f486c908262b745d6851d15f228340ff8b2a802b06e400b82091cf216949fa85a70f0e0d6403d8c23002a074473c85a50f0e169c9fa807b1846003c397857909a241cc78290531e3a3a9c83f8e6909520c620e8c7871d5a0d2200ac00f0e861cf431086ab0c46189439783af03a20dec5398a550f62400c68f80151f6a33744348f8d019a01247b384491c5e114c83941b9802e082473c85a527ea1acc2d387870abe3a9403d81b918463ccc165835709aa15f40d380ab1e1a52c47b342cb859615e41684209802e1acc35d87430e8a1cf4355872f0b4e1e1c2d2818d031e0824749905503fe47ec2be8a872a5a151c762870e80f71aec355872f0aea4edc03d45758d661aac3858c0d0e1d151ea968a310e1913667828b2d0e1d135639785a70f0e169426c8f0500f63c7407884d489b31acc35585a70b4a1c2c387868d19ba21a45e093e7165a135681b81b289a317a435986ab0e161eb466e8bc127ba151a1a4c01717620df2165c017001e1cbc2d387870b4a157c1658f0520a6277c753907f1e661dbc83942d18f0e005c3a18d11001e1cbc2d385a504120b2c78290531e3a277c753907f1cd24be484b42cb802e0df435986ab0b4e1c2c3d68cdd27ba276a104c5a5002e4fd435986bb0d561cbc2d385e7207a149c8298b9483a31eb4ad341b98b4a1e1c2d380170e5e1aac35d93f5059629541d786b30abe073c0dc857d0c0a02ac0e88c2312623ed47b38f0d0f5a170c17b900283a3073c9fa8d01281e08240c48e9b03a20f5c2c541b9839e169400b93f50d661d0c35585a70f0e34440dc80150e161c3c5d384d5077a4f9c09483ef206e1652165c5e7207a149c0e883e1056f1c1c3d84209816a34020ffc5e11cf1005e00b82ab0b4a07fc00b82cb056e1e1c29a89ed06e21f249b582d106922e4400b82cb0f0e14d415b89ed0b4a07fc104837126d61f24168834917ba1fec1f14349869237821f1cc13194e35746148d808693388461d8315999e36a46148e1485a301dc12182d0859717e4ab142b78b4a169c0ff83e3056e16942d381ff07c6005c3c383590706097c80f82a10596134426c8cd306b216943c385a703fe0f8c1c1825f002e407c15082cb09a2136410487fb0eae353461d8315115a17541a48a8e89b31d5c55f8d2b182631b445685d506923b5a268c20917b90f8e1448359053a29cc7408a9514da28544ff82d391c62d0a104c01703fe169c2d285fb03722e4c8fd8592802f005c1bc8209179a005c1b8878705a601445a78b2b157e27fc3de852f1686186c66987bb2ac60e14a4d8a6d142a259452242d383fe08242d3801706e20d6416995631632339c2f4857929363e5c6328efd24560f8c2688b8517b22e845eb8c09172d134660986d11efd0f8e6c384d119990b4e1048bdf002e0dc45db87fb17ba082600b81ff0b4e16945bf8209056e005c2d285a703fe08245bf8c110b4a169c0ff820905a62ed42d285a703fe0b4c00b820906ea2dfc1ac852f07c617643fd875716c6304c38e8ca719de3de456782a31d750f8e00b85a50b4e07fc1048375199a1d7c1698d130ef630e46c3852f16fe2d8c3c3835907c61bcc5678b17158e4e8470942d38b4a169c0ff8209002e2dfc1698e0887c716942d381ff0412361c00b8dc50dd22fa436c8375138e23da169c52f16fe0d642cb8e211b12345461d85d90eae3de44bc88f5113e1554204821d1c2a0dd466781f325d508261f183d70b1629ca00bc1ff002e082426c87610dae0b4c3c387bb24ba0e8a169c5730af218444d586f30f0e2c5c16990531375136610481ff0f0e13643dd83d70745136610481ff0b4e169461884d91bc2377c3fd8bb289b3005c10486110bd20d6426c8b4f165637dc6238adc89b316942d381ff002e082461886110af215cc1c182d384be1bcc2d387870b4a025c8298f051ce61d22163c7fb1a95082610480170c0e15ea104c0170c0e18140ff85a70b4a0d641048de1161a55646ef8a730ff63f82104c0170c0e18141ac8209169e2d5c5958af918b21b444f042098b4e16940ff8a730706097c1ac80170c0e181438e857d0ae61e1c2af809700f608243a48e1101e2277c16982cb09b20e9417683d12345005e3c38ead03fe16942cb85750ec21b5c1c08f19138e1a242cf89ab20a62b2c5ef82c72ab234ec6138cb91bb2356400b4acb8de626ee384866105da372a163d25d17be2edc1638bc88b3f15d43c38ead0af515d63c38ead03fe169c2d289bb186226ac15b85a50b4e07fc4dd8c310aea17544ef4575937616942d381ff18622b2c1ac87871d5a16942d381ff18621c741c1825f00f601fc2ba8b8b0b3d30c64d58a7293771e1c75681ff0b4e16940dc89bb056d2dde02680530a0926ee2d285a703fe06e43c38ead16ee277c4dd8c1115971bcc04b85a70f0e16941c1825f1e0a414c56549df8b4e1e1c2d28fcf18460e0c12f90531e3a277a4ddc7871d5a26ec608cb4f16ae300e3fd8abe9377) (ReplayFast.packedGroup 6 0x65c0ca8093002e0b1c25d813d897a024c00b813d06d32824af68368897712ec2e189c6802f0b1c3528016827b065c0ca80932bda02a4b2440178126005c89991bd237e44440cb8195058e0ebc09e85c31d32308c29e96488b8757b474c9648827b055c818813d220204045ee8bdf17a62eac5c28b9703861d642b0825510ba22bc9a7401793be005c2e182c693b736ac64044bd897a170c7b646a58692170e1908cdb0f6e0fc4092868b14e514f626f851d0d4a46e225ecdcf1bc217b46ea44bb9a32165425d83630b8512ee6fc8d3f06c632fa1b4d3e317bd024eb1c8092865f3b2428b409389760b1c197860f0c1606540548093035e292c17687cb0979024e0ca80a9065e182c26f860f09760b1c1d781b10736024c1b489db13bd0da68dd913102ae14f2049c2c7065e183c0ca80a903620e6c0cb860b09be12ec1d78369012603b429e89df024a3f1c58d87b68a7b44c486380d10a79292e27e81af0a02473c88a91d3220a47242b48a8c8a7b443c8638e9d2261126e3db87b30ec64df2197c2c7032a0cbc2ff8195058e2aec7e380a909350cbe55d832f0a7a292a518c6c92c0d24263e28d0889770b1c0ca84bb0f962aec307839b097b44d432c873b0e8e0b7c1f544bb832e0b1c25d860b18463f1c05986f3121238ec36c8709012e22dc34084bc897706540548a31058e17fc7e3849b832e4c9c0d8849b1f0612ea24dc3db2a2a1744902849b2b4112ee0cb819507e20ca465b84bb175128c6307832f0a7a0b1c7e38a310329292e7e38a318e7254548a08329024d27b66a08d4b0bb234ea4efc9ed13be0db473549ed999a326c1b28bf493bf30e41b08d4a93b70c847e340179eda005c69d8365184d0d260bb8f6d0691271e5d58bdd06c62e5a4ddc3471872384c5538ccc93171c14226496f8a42148c92541bf829206fa049c3f1058d02460498091128925963ab87550eb232ea495c2c31a8d1276368849c921314842918a5b0d121eda47bcde71b5a456471246898e0e0fc2163c8f7058e1cbc35587e11212564c47b82c70e5e1aac3f0837d001e1a24814902f0a9a3d8a484c00f081218846be8d87180235c448085d91c76182c84b49019b0235c42098d5c91ef39e4163c2c711ee1f740bb87fd244123de6b887dd1ed919c630c87c3054a563c8f943c59866104c60743b38f86292a197c5d10b9a125430942c7865e29bc1e282c70ce20f1496383b3065e40b42e788f71bf6388461d8de10eae14b4ae48d1491ef1fec6fc89011b890ece1e282c70ce20f141d983a92c8e46c21d9c671078a0ea41d94671878a0b1c47b83c5065e24243fd8197032a37849108a8f205602d439887390ce25452484cdf91c4224042e78dc4920330e41c58599130a47dc55a8d1291ef0f14474cb8b17bd0f161978d7b1b12361c1e28687094a2edc47491bf0be257b46b548e9a376362469585ff121235ac6bd91b10b3206b44c290ff102215a452091b51b021ab410e43c5865e0f14ab08ed6878b0cbc5db85ff07891f4e3fc817686d33e041b490ee8fa30c945d74323864a0c8c38e47cf96361eba346c68d06461eda168d3c705a11c762938525011119c63d7868b1b1915b604292fe896308dc33843c5832e065499380a9074a06c21d9c3cb076644da197c3c50e3a0cbc2b691bb22621f3c2f4860f0c16137c3e88d7b1afa361c6ae86a50a661b3c25880a7032d1f468988337077e0f441e991b1232e46340d681af2b3a43fc863910f019a040428b809511d11f3e8df8a09032e0654968876f815206ca2b6c32f078a1c743b784a50ada0f2c89d87cf0c1515b63b78d7b1afa36246c38d5d18263c2c299877906da245440b8ca711fe262c12f856d19de360c130839918d11f3e37987cb2c5a3e6c0cb86b104b62decad0892a8edf300468e836b1269167e0688e9c889b03bc5bd432f878a1c745b1832f1912182c89d9095237e0f2c6b58d7b1afa36246c391d5090a1ba43bc85330fa61f3c48b8915129625144ad8385049e42121e2c76f078a3aa43fd8e60878b1dbc1e288f70fa20cbc22685d90b3e3dfa226c8f7078a0cbc30591bd226612943c786d9093e1dbc4b791b90a4a554c6bd8d6b274a360c226842f236d23de1978c888edf308c7108df91c0e17b46c383c5065e182c89983d107a646648c78bdd1ea656721e2c7d5184637e47108cd11b0e0f2c1e283c9065e182c891912d032e02d4ace471d8d121c74898876f077e0e948d8471d894a1a243b7871d1bf2352c7038e210bda344c6119367007e2ad48fc8bba8e3b1a2438e876e90d31a2c5e0476f9af634ac6c382d719de31b4aed8d70858f0b1c6a6471d8ff6167c2ec8de08d131a2434383cb07660e9489b46878d0e34aa344c2d70faa59046a545c399a238822cfc7fb1c1116569e88d4c80f701ec6a5459381d240ea2bdc6f30a3a52ba2bac4cb0e1d01ee03d8e208a8f1e34930450d873606d226ac6b30d561c7c38444d1974a34ca1d3cfa108be114c869435788f211d4386434992023782168c4b325a20b2e379850c841311d4a9641ff801e117c229907880f71f1468940179eda377a00ac015002e185400b8621001e01ec00a85e503732c3459e841315b901ee00b8015037201ea0e8c6bb1d2506e62f18e7880f7005400b8615002a0de492e80170d661d0c3a2873d0d561cbc2d387870b4a)))) (q (q (ReplayFast.packedGroup 6 0x54fc124800f08121cdc35d873d0c421aac0c78bad0372138660a8f72878b32840074319801e1024acf90231ca63a4418c901c85fb359435e874506aa35e43c7800f0d66188435580ab1ab6384417e8dbd0796353c0e484e1078a21944a793e5100636441b28a8514fd0bf605587370e5e1ebc6bc878f001e00ec3118625257235cc712890b0abe53041e58f611dc634847ac412b8e6e1cbc3d786bd0e8a0d54a0f81651af2188c3138e99024e02ac6b280f727824f5c6ad83af1c2238946de81c909c221741ed8a0f1c523b147e48e2b025638dc11382fd1ef538de7d4943b1f6138ae77382271dd138a60d889c69c4b003c01d881d21324b947ae8f1729b638fa708c00f08123d34acf8e5304ea3c926decf39044e3cf26a7c3cb0f1e003c01d81c92132218481f8dbd1f16089c7d844e1801e00ec0e4909910be353c9728e471fa6138478f4e0b9e9a055c8144de78d661aac076870e9b973d84759941b1e2d28ce5428a3306c62b326d6c00f20523b0ca0d8f249b57003c6a78da59e9e3f5a6b9cd79001e00ec6b94d659d2e35926b3cd671cb23d82004cd790f1e003c7b08f5d00123aca6c2c6210c4e3f626b9d5e51ae63d826bcc00f08b6117483d43a586fa0e943b58d6c9aeb50dca214009801238fa6b9c00f00762074af292e520f63cbc2708e649adf003c20493f69adb1e3c00790491d8e506c79347d5801e102431086231ece3d34b0295d50faa38926b4cf391e9a38fc3158f6e9aa7003c5868d531641359e0ac81571e8d35967b0814d1dc5356e02480471dd135667d682271f0d354e2a8941c9a9f08bc1148f709a4f05dc04c8e2a8b6350f42d8466382ee2cf43318b4299c31acc3558ce10e15347e03980712321347679e8ee30156003c01d9403103e21fcb02874a9a37346c7a3814b1dc5346e0a481551de10fbe35986ab0e160fbc670d5bb0e1d336e37984fd2a321c3a66cc6fd27010c9e3e386f10db20c9c3624cd5847208ac11891448b2b0a7435c86b114e61654384846f24190abe67082af04b9331635881e30cf532de3088ff30c2515d6378857491d7115421988eb0a3132d62348cae996305dcaaf8dde995f13249f34ca38e224d143874ca188a611748374895912a3da4100802f083d319e37886f30c212ece9218448960f09345834a11826e06c23cac7870ec2222c00a87b28c8b0e646334347942222ea03dc645176605dc6a8834700f61e544564645976619145ff467b8cf6496a48cc6b112312a4e5498176993b13bc28b467b8cf6088a64ac2391e7d0bce74f82f321f92f0e64a815517853256895815121b5324e0078ed91e66506c8454b07826e0caa411c17701322c1c585882297132e2427184eb21a1323613281f68923585c24884d698db169c2d280888cfb19f477f4bb382ee333c64787c519351dae5d9876a986338a40bb482388c2208a2d0c4610b4130461d089368dbb4dfc12386dd1c15303e0f986cd04e12fee3bf86e717f5303615183090885249e3be892697b71bbc5ed4b5f8daa2d7a604ca7307d12b1e1cd8ac6980317fc58848a58a6614bc6b6465b8cb617bc2f68d668cb7196c6b445df8c361b9c5b7430584220e64371861b05461de42ef8959291e22942b5830497f708441c682a3061222a25f4c38d0dce42c2136c28d04a209b20f0c76303c1177e37583990546437c2ef4a1b8da2286a5e0c21122f12ef63bc85ed1299152e42e854a9777097c3e887b2976b057c9af476b8ed62feca254bb38716512a278c27f09e12ec69948972975f1d5c3ac8ca2974f18645de4ba59c0634242a18c76972b3db46b84b938742527a5c5d12513ea12ca5bfc39f1d992d361d087ba88871e04108838d2242110a538c6cd03e617044ca8661051229c48894b13890a49bc8ea46838d0201dc34187b695971fec6fc4ac7a7622c4a554c75b018d2a9e2c683cf11c52a663ab8b4c951f1e143b193789427289438447a994261ea2269c98b09a52a3618482a3071a5652525c781054e256a509cc6d2c8e595a4aac397142625524f6c48f28b1276e85284a922a1002e069800a93171abc35b8708926b097c17288a78e761ec23f0c7310e721ec23d4cc81267a362227ac4f516751e8e57c82c314290aee1db82ba8a23361428846a5801e102471b468595521742341c2450401170e3a2930305d1075e03681d683c332740f045958d0a1a0c044453d83be55a225ec46f2015099e1338e75114d12ee2398d3085f7463c864827922e50b1e3d487a30e9104f6ad080272aa1047e37f898a812703b45bd40178126005c00784090e5e1aac3f082c72b260bec0ca8197027a3b84a07859d14c619bc09180ab13be40a47a6901d1dee047c79242fb8e5e1aac3f0800f1412183c8199097211e27b49b3854d06ca377a09ec3af18464b447b3908b1e661dbc753805502ae182c04a84df1c85024e73c8017ac72024c1638017027a2aec50481950152143209ec01701260b1c55d8b6326b20654054850d17ba2f7c5e98bd5171e2e843bc85330dd60e643f48987027a0ab48ad8d55179a460c84a91070eae0bea09ecbdd172e04f43ac82a32062256a1b4ccb1197e0b0c664413d97ba2e141b68b96802f005c163813d0126005c1b48195097604440cb85c30b2a276c12b89351a321d6415280a71a3a1b441a48b4b03d607cc03b8f888977) (q (ReplayFast.packedGroup 6 0x2423c80050d561f6c144800f0812188c5398f1d2b2616ac2f3895703a2567c5c043d3801e0ee631081b885970b2c00286ab0e5e00243ed820902da1cdc1dc847500f23cac0fe8321079726ac55f8b4f0686334a1dfcff920750b2e00282090c42189c3a283bf000a1aac39780090fb6082412487ad02da003c01d84090d764bc416583cb276e3b8445584752bf23c240ff807510661f54055859d2b3a0ebc84c43cb84121cbc004816d001e1cdc31083b9037201e2165c00505960ee4264819085970024104824902da0ee423a80f505ba0b2a104c00507963f9c35587370e8a1884313872f0fb61ec41f88fd905c608221e5c0090f5a37aa17ec00f0076196a165c00503210ade007862119721e4465642098c42329c6c38d811092304a002c00f0812082400283d3056e001400481670412188c3128015259e0d6439b86bb0c421aac397921505fa11d407a852900f23c1416585e91cf20f2a17ec2090d56485400281890e6e142c78895e31d320bf47b3450b8012005400281671cb90bf65dc82fc800b0adc1048009002a1cdc39780051dca1c1c3d884751e55001615b8009002a1cdc35986ab0e5e3b4c00287b102da3cac03c93e4800b082400486ab242a0adc98187ad1cf2308c7198f670a1600122cec14f02923ac2285c3d120050f4e0c48d00856f0adc00480150a1654fa15bc009041254fc23a80151da616ac0b082b7001e1024a078e9a856f082435592152bc608247ed8009002a3d9c35986ab056e1c2c00786230c4a4b3c83984530096015401d87ad2006055478742b79ece0f4c7ed40058c2e3d9c8018ed91f1a2f0c02a80048413063439b872f0b3a254415b82088cb728e484c42098012254400a84750e6e1acc32d8f5f0fe2063c415820909fa06bc9f9465b8b3a4f7439b872f0f6200244a880151b0a196c92e818f06fa1efc23a800f08121aec3a186171056298c2e985e7224a322433c465b8b3a4f7400786210cb61794480465b8e6e1cbc2ce87b10012254400a8d8527ba063c1be87bf08ea003c20486bb0e86185c4158a630ba6179c892865b0cf33e3c7b590091db619e47364a63841213f42f0860a92a3167439b872f12a21ec251cc14f02aa3afa4a8c9510d661aac981870e92a354fc00480150b3a11e44a8837107ae24dc2d5816101560bb47a88ec72a9a4f0c7934a1994462db44718a7c92a3063c00480152a7e092c23c8c1510571cdc39e85ab1da605847b9459d80120ee423a80151e550f563ae914c87972c845a78b3d16562f2c56e43b980121eb4adc4009801254ea16cce6f1d1904ae11582291f79046e7b08eb31e2e35bc51c811a80130f2c1ea819700120b6409583cb00123a641dc859d078a3594055800f08121aec35583d509b639e490a8c2321163d9c58f88b487ab0f2c35580090312273409580ef1cf2059439b872f0f5e286412687f71bfe01d44598b211f9e2c7a1e5c00903160f2c1ea468793be0c8434343d58012507c35e874506aa04ac0b287370d561cbc3d787db0e0e57e41d289df02460f545a78a9506be0c8455f43d58fee03a453f43a5801e00ec8148f251c16394c7bb8fc31f3e11741328049105504ae004800f08121aec35583a509ae04ac73c819705b23a646b28d4f05fb003c7b3907f1e6639a4254827484d3003c3108d688257003c20486bb0d560e9426b8009283e0f2c0958f5d1e7238fc7a684a904d23072095c009283e0f2c355872f0fb61af43a283551af2003c01d805502560ebc19095f913be3e7c7058f770092089c84c412b874a0f2c3a286ab0e5e1f6c004941f0e6e1ebc126800f08121aec26b81650e86188431186270bce06e409583fd02464f0453f82fd035624ca1e5c18d00110e960078409074a3d847ae83cb1dc250447b343cb831600221d2c0551af20024a0f800f0076102439b86ab0e5e1ebc6f38dff1e12062c7708e79242a308c0c4908b1f1a40bc0ab83cb2132089cafc8fb4825301547a080d91c7d043e30683a10c1500260048d750f1e04a40878c93032618540778e7900aa003c204862318461f647e7940f1d36298c0af95f90fee3d541d2859d027235521d2c00f00763c241e2929d0a9a4bba087c6b31ab60644087837107aa3482087c12900121e3c00787370c421cbc08785e512021ebc38383d31b4a003a139d513191104a63c78dcb001d043e6ad819100121cdc35987430e5e1ebc50c8707049a36141d2902b0a4e265403a812907723c240878f5f04e60df45658d7a821f0f143a18745021e02ac6ba878f001e00ec39b86b30c4e183430587f124b606bc6d58a7f25f6354c7b043a58e6e1cbc3d7824d1432003c35987430e8a1cf431081b90bce0ff4a968f7312a20e943f886010745356e004800f0c4203bc26481b91ab6286452d4d5b831e1aac39787db00121324310800f03721e3c0c78dad0d7a1d141aa80ef12ae28643e84009801239e400784091dc21e3c6498d4f8c2a308a004c6b30d7a1d14a9f800907c20f6c1aa8d21a6ea0bb46b64ca18b0a0502542c1ad075925461ba8950801354fc3c786bd0e8a1884355862700120d544458dad12ae0efeab482e880131cdc39787af2a7e092400784090d761d0c35e86210d562a140278a2d194224040c78009077e35b44a88f9b2b8a40f42e981ad0745328600784090d761aac9db8b1a950b) (ReplayFast.packedGroup 6 0x4c0c172807ba88e05dc3fc8ccc80f31acc39b87ef000a12941ed81c90b86277a004c0070e6e1acc004837f0fde00147dc4009803e4c0c3a2807905ce0d6400385d5000a1cdc359800906e20f5c3f782ed00f63fb203cc01f007a0f841dc403d800e063c00287370d661aac39787ef0fb60d2200fc0070e6e1acc35587ef2a7e007c38586ab0e5e1f6c00295bb0d12129200fc6b30d561c2c003953f0d661cdc3f7837d000a1d1431086612396337c00f83ef070a0dc41bf803d0ff226ea01ec00502ed007e00380050c4256f435987370fde0df400784a5145e17944e88d770826357a004c007000a1acc39b87ef0949001e08d80790236001c002808100121d4422240098102046c98180a5075e001c38381f503fe0b643118627007a4f64004801f058209a200fc7070c4e188c1f593d900124c0ca238841075e07d40ff82d9000a132400f81ad2b420094a3593fd19ae0b04b02403d8102046c05283af000e1c1c0fa81ff0e6e1acc0c783d706e21fc493e847514aa29cc00482ed02c239547a8803d1df50296040811b000e1c1c00280a50ea249aa052c0810236100c0c7811b06ae001408d80070e0e49ac040c11b000e1c1c0fa81ff05b2003c01d83d301020ebc1f080ab283e062c134805514aa20cc0528d652131029635d86bd014902ae08d808107b6001c1f0959307a61c1c0fa81ff05b20ebc38380050c42189cab48a55106604a47b08f171e9a3dbc6b78f510f2e0ce469e40818236001c07a959c800f046c00380798302061c0c283191306100a003c6ab0e5e001c3ed811b000e564c131808100f256e200fc0ab05fa007a03cc3af000a1d14adf8c3d14aa11b4201930305b2062c17189df00f1100e002874526060b9415bd4471861098e08d873701020f6c3dd826280f33d3402a807884c700141a44081800a3db465840078236001400784090d761aac0c78bad000e0dfc1c08263258a001400784090c4205dc15b90192b0a2402003c11b01020634981818f2b720014adf8f6d000e32c2040c11b07c202021e9c0f508ea1a7a1abc0050e6e1cf49a5908d09c1046e08d818d2a020d5a1e2c12b1f2a08d47cc43578236060408d80050d661aac1e2835728590f1608d83c52b2637ac0c580050e8a18843138fd92a7e56ec3b8868905c60e964ab83a4814b19bcaa280a4878b063408d43bd800a0ef208dcdeb000a046c1dec479211a4642160c05505f904a66ba82c082371acc355870b02361aac00286b30e8a1c3c67091cb05ca091ca2380051861046e35986ab0e161acc355870f03ea063c0c38129000a56f46ba86b30d561c3c8e58247044a1dc467083c51d1a0b0408d40799af2003c204959f1c1601e2003c3af1aea35e4002800f0e3e11b452a82d9077a3d7471f8d6f1b7a001a1dec00f0812015403c95b71c5e502a1dcc249000a1cdc3a187450e7a1cbc9498c15150d046e3a282e727be046a165c5510ded0b06007803b00aa4262131c005010a13520e8c25517c10206002959d010213520e4c6b30e6e1fbc1be90330fca404203cc0791b7a072443188ed0a36356203cc00f007601a484c88f10a363d72002c6bb00f2003c20486ab03a2001426d83b8800b0b2c002826303a21aac90a8079009e01cc310817d1cf2374c7e7855f205e3c3476c8cf305720b044d18f8c84c70b2c00a807900e6374c00241d1800a01e40c085d50d7a1d1431086ab0e5e07443ed8355152a098c17289a3288e29245158a51138227dc15383930eaa0c5e1b288ac84c71af40e88745000a0d5413182cb00f20604037804f00e201cc39b86b30e860ef46f583e513062fdc1be8dd30abe3444201832b0ed60ae47638cf31df50b2e03c8071000a003c20487370d7a1d1431086ab0c4e1cbc3d98317242a0f4c680818302fa080c73c835513c63f3c165902f039e271a18bc0790e6e1cbc3d787b300a60f1402780ab00e2001400786bd0e8a18843558627030e06043ed835504c61c1c10182e90596073c4e390291f863ddc7618ef7045e15445bc42cb8e8a01e403886270c42080c037923684c700140c2800f00f2188435281b882d340bc7ed90031f6a3e3476c8f3304c60c5a03cc00505961cdc39784d702d601e40b4800509b2135c0b587370d561cbc3ed8cdd0f6105a600282cb01e61acc35581690fee14fc23a89130e1514fe0028169059603cc3fb8d9285970b2c002953f022e56e2285c50b20650f06817900307823f6a285c00f0c424274736862b1f1d136600284d702d600541d884d886331cdc39e831889b356e426b8015000a11e46e944d79b26001416587370e5e38743d942cb8e6e1cbc16587b2863306940d08f72859754fc002872f01e21cdc0b487ce84133f6c7da82791d4d07460c38004803f07fc0048d1b1e8e347479c4009801208e41168f98801340341158fba800b0b2c10480050e8a188431380092ad20b8a004c1d10012007cac3820925e20b2c0e880051905074610487370e5e0b2c3d8824b0e0e002423c80050d561f6c35984d725e20744285816709b229cc78e853f2492564c4ab83188a17003c2048ee10a15135e3a2930305c5074610487370e5e0b2c3d88707000a1aac3ed8009001e102435d81d1276e135c5a0936902c202cc74d41d184124bc41658005001207440b3850ba88e0ada0e8c2090e6e1cbc16587b10e0e))) (q (ReplayFast.packedGroup 6 0x1b5c189875306b60a943e18c730cd21bb42218033117622e46ed81eb112648b449487890a4a19cc18186611bb21e7c2b08c4a8c2b55842f08cb68b5318042d485c3aac605da2d4c6010ffe2dfc6b8459d8f86413220dc53508363a4a1c7d01924ba0e3c6ae458786f248a21c7c38f06f24e7c80c438f9a6658fc656838f075e36742c388b92101161e15287e30f7e3ee46cd852d0ebe1b5c9d295b51b450e3e1c7839118a515ee1bc939e8aeb50f4727453f8dce08441c2828907b6024c14d82810322224493b85430cc227ac50987b68a4b1bbc32587650e15147e2ea8f0689e310bc30d87c30a6612144ac948f127e239427886928a37169400a85a71811142e7508ca88a132e6c14b44f59fd23cec22544e184be1e1c19091410f62169c58d44db8de61422252c38709491366146825113c910fe534843f0061135e20980aa89ab1354675839118a913561c7864489973edc130400f8ebe0e3c151852f001e253225fcdc904c107ee34080770d061edc0fd960d112912961af95da88db461c1aa444d87b60f841a74005800a3362193c005064d11160028574886f001436e440b800a2ed2049c00501250b1e00282c6880b001471a411f800a047a201c0050af50ff6002844c87eb00143a043ef800a3cd21e7c00526bd0f160028df0878300145bd43bd800a29d2158c00505610ee60028586874b0014574437d800a54621abc0052335028e00280a286730014a9442cd800a0b3216fc00505bd0c6600294e6860300149d942fd800a4f1216cc00526b90b060028ece821b001408642b7800a12fa14cc00526c909ce00284ca84d300144b84107800a041a133c0050d89098e002874884131b649d141ff87ea10d20fac8fb0fad060e00286f30d621b0c0c141f18d621ae438441c9924653ea0c1ccdb0a0d05fe5d890e282d31ccc529412b979e29045e84129a4ae19ea08dc4f50a090426342897481571d74338405585460152052d24d1989021e00a867481030424202407b82ae22d203cc7831cbd01561cc8300803f147c5b8400f8d361a62004c23d1469001e22b8436800b0014003807300de16cc0048007803e001c0b58005284e56e400f8079000f001c30a808100f601540038e79000a003c20486bb0c421aac31186251846127c71d8bb31a4e003c8498edf1e6e41e40a9946c8103001c73c8055003e003c204884480f7001c30a8055000e39e400f8005001e10243a286210c4e308c7708d011fb256ec0c189e3056d015602a8007077a007c0b580050e6e1acc35586150e121c2c23a8a73094a2fdc9b8407982d60014a624055803e001c007840900aa3b84680817d030602940404055800e39e400286210c4601e4003908b003e003c03d817f02fa3ccc734808f010e015483f4087800e40bc00287072b76472c7ed83c1044a0364133405588ba015203dc00721163b640a980871cd2001400780072116117403d9018810f007c0c18087014b001c00287072b76472c3b8824702d1021e0038ed92116054c0078551003e3ccc07d8119108e243c0c193a908ba001439b86b30d561c3c07f8349080632c42af87f28103001c845800f1db2154484d8409000a1acc3108627209e55a43cb928d1bc501ee254907f0e0e56ec8e587711fb6400c112824701b20f3c04040558952036c41894b6807b3fec407401f800e001400784090c421aac313801f00f6021c7708475285a015484685b31d6600f48bb816d0aa63dbc71e940927be32ea02ac007010e003c204801f1dc211d403d80050c42188c6938055000a003c84685b3007a058476f8f150aa65292043c087000a18843118d26810f01ec00f8007000a16a47b2908d007a021c843903b23fa353a043c005001e129c80c4081800e3ed40248fdb001e00ec14c889b2aee4b44104407b800e007c00286210c46423401e80799a4e426a01ec0052b01007e00286230c42349c01e8007001e00ec310909b1ede424c02a845d0a9a055c6ec8b0b1cf2007c9b392fb0c42189c11281f104063e4a01ec007000a003c20486230c4a00f424f8ee10a4a38ec38395bb0ee211246b383c502ee02646ed8db500f20fd44e9842f00aa548c7b04079a0de1e6c7fa403d800e001401e95bb0c2a05dcaf1800721161e6c801403d800e00f400f95e2807b001400390191af2188c31086251ece422c83f805502ae007c01e94c108da4acc2af8c3d290e3ed40958822807b001c7b3908b02ae015445a800502ee02640038ddf001e18846ec840b1ece422c0ab907323c601543a786231bb610bc28c8e7911e2375443393492299007e30a8007800e001403780730b66001c004c0051a3e014c02786210c4622cc59086631bc9001e355872f001206343ed87450e5e1d0c003873700120ff40c6818b003e001401e87510e0e001439b86b30fde49ac3838249283e25bc139850a807b00240c5803c803f007c00486ab0e5e06343ed401f8012060400f8dea807b1d143978743000e1cdc03c401f807a1aac004818d0c4e18847ec80052b261acc3a28ce10e1e0fc417187710ea20e92004c01f0012061c201800512260f9404340798d4a0ff42f3401f8d561cbc00f87db1bd6007c3a286270c423f641748005000e1cdc35987ef19c201ec1be401f830e0026355872f00121f6c0048007003e564c00287370d661d143f7837d00f2) (q (ReplayFast.packedGroup 6 0x2bbc57885d9094915d6076938c8adf2c9c5118b7d15fa2db41618a7c8ac30054957450b808a035c01a92fa89e30eec13d8c4489b311e4044824d1f7d07be2858d5482570e7c458856103de136416983db07ae0e7c1ce838524ba0a9c144829d05362c6427889c7166e22ec45f834b12fe04ac298803f0a3d04ae095857517c615bc619457594822e1c44b8b988ac30e7c2b0925d1161158626c81ef054e0e7c1c285610bf235540ea8bdd170a15be3ab83168ac307bc26c839f0512401c28fc51f0ade2f72292c6ed1791147e5c788e317b1144ead0819085b30b6444c40339eda00ca278cb190f0613c2285c5d5232513c612f916105c21ec40b38b1a89b30e7c1ce8baa880708f428543f782ee0f7e04c837685a70e7454a83db07ae0e7c1ef82d314da377426c83f706ca26f40bb828904ae27a44f982110dce100c44887992b9d0fde27883f7143e071450544f196d2071458a43f784ae08443738403112249dc4da89b324520fdc4d744d9a4ba26d41b289bd06ca0d8c3c1825709b21dfc10886e70806224493b864d0cc21ec412f89a089b337744f442d39bba0a2453682d31429135608393470c7d046607c8553023112662758c7c88871ef450d440387d60fc41c28e568747593c75e8a0883c30ddc1c3808706ee02640bb87830f8e2fc41c486070c020e8c91486db0c7a0e040f0841f00462c621d1c38906ee02640bb85e90c024e7c04c817717e21e0c938876124ba0d641c083a3080634347008c791b42598c6594403880632b46ae8c1d103631ba201c619013205dc42686cb19822e346168dbb18ee144c68b43a398c234ac6998c9b180e13646a2438986ee02642e1408786ee0e1c04c81770ec249743c18bab176e2fc41d18381172e2e141c488e108062f5c2f486db1f9a021c6c585e317a62f242f58bd487130e245c7440384aa02640bb8bf1177e49745db87610932238445e8bd7102e3f344a085e317a90e8e04c817717e22efc3b087830fba222c91485e30d522f5c6978bd4870f02640bb87610f060e1c1bc900517e2222c9148bd5177e1aa46978bd6870f0e848314377806634ec0ea83791e62074c6f080331a7633fc0ea90051baa1f041bc90671ae231cc61395591b36120c7f88ddb26b25594a5e837724c632e21bbcc2703a637840198d3b03aa419c6b88c7305720a8c18482231bb21d9c757422386ce088a1a4c36705460c24111d5730d7e2b620eac1d31bc200cc69d81d5126e0e845e641d5996200cc69d81d324b237820e9cc73006634ec58687e30dd62f340e98cb903aa37544ae8ddf0ff6309c6b88251073644d41b88ac506a61cec6cd83490d72128458b8dd883ab00cc69d8bcd03a632e41118c730dd61efcaac81d51bbe2a64613825106da1fec6b8839b226a0dc467f82a10ef60e643f4910d201e16f20eacc27044631cc0198d3b19fe0e64375877b0fd226240ea83871ae107561118c7303a633fc1cc86eb0ef61fa44c3922d19721ff44c781d483a7088c5e68c730dd600cc69d8b0d04be0ab41ba8d491ae2135467f8c270ef6258c3f48211130a376c9478b031b9e0e8c6ea85330ff6377c86181d306ed0e8e5e680331a7635246b88b0d12ba3d8a111c5e9179a1f8c63980331a762c341d18dd50bda17bc6e78db519fe0e641118ddf06921fec5718acf1ae232e46ed839b039e0dc4613836d04224ef4288916c844717a41d18dd50bda373c2f78db5006634ec67f8c730dd61efcaac8379254e48a493193591b3637641038cb9184e3af4241861903e61d7415182511bb6088c41390df042216ec88443a3979a00cc69d8b0d158e25745c84387870e3d246ec438798e609440198d3b161a25746ea95590c322dbc7d98d9a8627147436c848f27460d04201910b0bee27d20eacddb17b605da0e9c51f1b3500ce5e6831303a635c41af80331bc2556458685a919fe55746ea8b1924e237646da8c730c321214376859c83a70c4c0198de103a61f0c67f82a7179a0e7c72d8b7f208a4dbc30492dd1b9e37543b68db51bb614cc2178c7304221b9ca4741d3961a1d343aa817716323762019c3131d120e8c0198cb9161a0c841bd83871f0607540e984e10f6e52ac2ba4387874633fc1ca8313051231cc61386eb06ca4614473838687471f8c18987cd06910c4e6ef8303806658fc65c4033866e00cc181831306061f341a48c730606378467f83950ef60d8c15c8a990f86556437582570036486c4aa85d5117622e42f48893070e0a241d18ddb0c36497c4a2852b0b6e11f42e58dd487471bbc33b8af7209e376461384a11b350e1e47192751746376a189cddf24ba3f1a181c0330606396c5e64303979a373c0198cff0606376c3bf861b054a1f0caac8b7f208a49b43048dd502ee36d42998c270ea61b9481c430380661e249e640798efa13c2019cd710f86556403c80330dae37846138a9d04aa22fc181921517b6376c30d86e317e2178c3538d9b09063752181c07900663ee203ccddf1ae21fec6f08b0d19622c646ec8619126e558c19b9559060622ec63980790746095c6da860113ae3752181cd7106b60a943348c7280672f346b8835b054a1f0caac80330f062a0c5f88c731b6a366c334825708fe22ecae18bdb1bb500ce6b8835b02ee0c4c67f80331b6a18248038c730b1a376a019c6f119fe0e1c7528dcf0ee6) (ReplayFast.packedGroup 6 0x59ac9b789b485a70e1416c925d16ce0b4c5288aa30e2228a44f742d98de20e0c56686f10706294416c83a113690e0e36b85a285b31bc45af89a300de01b4011807100e616b43308cab25622a8c2108ae505b20b744f7838303e6172a2d6c5ad0dae2a8c25789ee8b5b1bc42d1c70f0b0301b4038829e8997132c57c45058826014c02885d9135a47643249180855301340298b3b08fa37dc570861b0dc609844c28a050552273a265c5050b02013402986f303962cec24a858d0b4637dc632838513563e9c5a18b5716562d3c56e84cb1641168e02680531676125408d86611bee2ddc301805318ca2d0c5958b4f15ba2c84785891725a628542a18a6c8b1b01b4038925d053d162e0e98b3d165626b456e45818a0a014c0268af9023627146fb8b3b0cc2125429f85810a3e14c42dd45818b022d3c0bb87ff157d160602680530de6072c1698a928a7f01340298b3b092a37dc37989c502361f8c549837f8cc2014c028807100e6147c347865f0e561f6c1bf8c870b6d14c603880731bba1a3c655450580a601342f4850515f114966a38a59042227f228fd5c50042008c7e687670bca55fa247c5dd06ed121e0e7858a87d3013402781cf073606c21e4d0bf22f2139c8bd43a380a601348ce84e721810e760d683b8870f0b1c8c443578f0647d2187c5350f921e1c64c43039712385a0e2c30f02ed00ce01991a10c120e1a019c0330c12362c37c87f5074205dc04c8d3a806718246c5817700660d5c0e2830286af0d5c1d187ff00660e741d183c90c12401c18783e91c32238c63f43e986be0d745f689f3187d0f261e483570ffe0e8a1e4cb53074634d460586d300661824ab18b531aae0c3c3ba86f90fde401c3fa87391a8e0e1463186e70bee1c849408ff10906350a1d1d1a107460e7430486f9079216b469143c9890e468401986090df22e4c6028d2918be1b4c3e0848304a2401c3fa8d47070a3c821d1c48703c20e8c1ce8d611afe295c63587c3182e095436984830c1200cc79090071b1d0e8e1ce83a3006618248d0900718d2304c7c28d8287472d4c8d08d2a873b0e741d186092ac6332a1d1c39d03c20e8c1468c7e87470e8c1ce81e116a61824ab1803318162fb4621830f0b1a401c61f43a387920e720d1d2d1034606421cec6092ac62dfc5ca4387937e17044ca824b182900ce30495630df21fd41d0803319c90d5e30485c286931d5c297897686271d7caf742d994a20d6c519420f8bfe558203cc25700f1082636a8c9e83df037467e412985b2160483b4087812e183c1898612803704245d5801b07ee4e7c90e8bdb070217942f18bd9172e2e141bb8087177e2f54152875f04aa2f945ef401b821204a400d8b3907ed006e107820917b204a45c783f717ba04245d589ab03de2e5c00d86c916322f5a0f7c109175604a41a48ba1054e04ac1fb820f0f062f741bb875704be0dec8b083211f061ec423c8dd303de0c5c5c2434982520cee49b83f680370ddc5ee82a52436006c45c81ef2be22f4a107c3f702520e1449b420982520fdc37a9201171e2f740848bab04122efc29886cf00360cec5cb420987ee04245d58b8f04ae2f7419d8b97243622ec44986d9041e082428e8524867704a41fb810913560d241bd833a86931bd43c1923c8677097c7ee86f50f061fc4190916102561ec433f8e4e825304245d58b8f17ba0ddc1fb8bdf072e04a45cb836318b622e445f897f131a17bc5df833b17b2316c45d8893072e1bac12b86d9041d0cee0848bab054a2f741bb87570f86186c3bb826112b610742f4852b2ab62f52094c3f702122eac4748bb706f60c845d083ad07d20a2420189ff0a3d042619d812907ee0ddc1c38109171e2e844d58b1917ae0e745db825f172e0d245c2433b86ee04a41c3810926b22f744d583f716322f5c3648b8f17420e745db87570c8a1e0c67189ff17b22e141b58be9111a1f5a094cbdf0f7e0fdc1bb89ab0af62f74084875726b204a45df833b0bde25e44b991eb17422e3c3bd83990dd61fa42f48b1117aa28241d1852f15c62f6492f8b96867704a41fb857b17ba2f7c19d8b8507ee15ec0848b8f0dd62e841cc8bbf26b22f741bb87cb13560db41288b97215a0ab4a848f9b15c6456c35886b917a627fc5de8bd917aa29bc0c0853f1f0504a61fb857b02122f744d5864517be0ddc3e58ab102522f542978b8f17422e143bd839906da252c5cb8bc915c6183c1a0433b976e0dac5c2412997be1b641fb857b02124d644d58b8f0dd60ddc5588bd50a5e19145ee8ba102522e143bd839913fe3de4128894b17b225ec5e482111126395c4ca410997ba0dc45db85a313560cec2ea8d550a6229dc247956102121fb41ab433b87ee2e141ba8b9706e22edc1ac8bdd06ee1d5c7bc8979113e2e84151830925d60cec0f5807717ad0e761ce92508c8b17545378d548c7f49741fb46178c6e32f420241d7820a04fcaa78616834f069c0eb463d85b64efa28bd35b0a2d18ae9a08dcc8c4f05b4b0685aa8c4b0bdc0a492ac8c47023c42c462182ae119497d46178aee0b7a197c0d1065e3eba23bc4771a61181e0a78ffe8bf313dc35645f784220a3412888a88bdf17748af45cb93b6454a2dec9650fad15265978b31160a152413045bb95da2c7459a89ad16c916de5618ab7156626b455545a995fa2abc5308af31512))))) (q (q (q (ReplayFast.packedGroup 6 0xe0e00e8d8c86ff007458d4357803a1c4a19dc01d16310cae00e8b1085bb007458742d3803a2b8a154c01d15bd09ce00e869e83fb007455d41d3803a19420e5c01d1549071600e8aa08373007494b41b3803a2a7a0d3c01d152d061e00e8a90811300745454073803a29ea037c01d14e5014e00e8a6e80a3007429d404f803a492a018c01d0061013600e80888047296c00ec023003a16b454a401d94da0144590801d009a2cac2f683f700a62d0c011925d169e0e541538261130e57c40e9404d80360fdc0298b4300a22c84011801d009a013c0e781b314da17fc3d140518036013c0288023009a073c0d940518046046c00d804d009e06c41c2860500a217ec00e8fcf14da1dec5958af9003a252c29781d280a3008c2a29554804700740e9806f066e007402881870bca178c0398a6d0ef6008c20f87e31f8e2cac9cf821d0a5e27841c081b9167a02ac522406f80de2a520c3c051030748741fb405380a63192037c01d157e321c3fd857b169d01b69cf83f680a300746018b4e80430d7c553401d87ee01440368053009a01cc00e8183004214a490e8b570bfa362c2f48b4f243a08740298c6516862cac56e8b3d0a0a0752010c183003a2d5c5f880510f8e37743789563043a14742f4802104e6093c57c806f165601c6300801a80df2d3c2428b43093a383448b91ef06ed0086ab1893717e200840d3806f03261e0c03881fd04be1ecc905819680df01bc03985ab002a065a010c9ed1f9e516423e821d2ac617a449b8385004201c49368b670406061c08881fd22c20dec7a28597152a0a845a789a90eae156418b89d8830f064c1ec81988307008c039842316ae01b403886f1126e4adc095829e803b0144011807328a22d5c2ea80510f8e37740c181870b6a1f042f384b9098e07143788937043a099c1cf824f003a0d0c93683a10b522d3c5a186e516422cf43648b12803b01440c181870b6a179c25c84c70f8e07143788267003a060c2da9563079618320e2c5b51bee179a00ec01d00424e6c12e418380a201bc036807317e21d842948eb519ce0e047698182830f014c02681870bfa2caa0c3c05100da01cc29485e11655060e92e835727ae491a08dc1cf0035014616981c5030e014408d8ecd0306072c304801a8397298450383931511060e03889371bba01cc3788ca31d9a1f1c029858107d20dc44b48183134d046e029804d05521bcc0e582dd0656046c4ce839913490cae036807107d20a7a16eca9502360e5c1c58a01090e2672154caff140e0e441cb8aaf134e0fa45444051830e071416982a905ba014457c8df715b90b76029804d0bfa2be2028cb2b126e54846ee848306560b743a68b69143e29e4108805086571b3c03889371bba01cc3788ca305121ef4029804d049e1b0c59d8afb14c23c8450342dd926e548402882dd142901460298051009e43cc8bc8f1b1e2645f216ec5db0d9e3b342f495210de2377416e914d1e160d6448b881712d225f4292899704ae177c4f442dd94ca084459142a9830e0714154811b8b1601340298aff167612546fb8b770bd2046c33086f316be16ea154c187038a0b4c57c802300e637dc3798b770bd214fc5af842100a63194154804d1676125408d86610f9a01bc03680710a92176c16e8eed0085061e0e282d300da014c0268071030e0cac57e89c50de60a7c387432b80a6013436b83830a3e2be408d8b770de637dc59d86610bd21c3c24a858d06fe16ea0c3c1870c7e2bf45118b771bee2b944f786d304a20cac5be860913690cae02680531676125459987c1138a1bcc387828908fa2ddc2f4853f073231947908b6c830f061c31f8a7c830f01340278b4f0dae0e0c2988a79273e48540c382d98362006a0e2c2d306760b6421e832b038a151c51141c585b22d3c0378051009e01c40e2432b85b20f240378051009e01c42b782110752071636b95c50706132c298832b15923a8c0e283a28753014c5b68ddd18ca0ea22b7c2d9169e151e1c1853114f2132e1c186d700de01b4029804d009e01c4039939f242a178c0c381b1133626da21ec2d306760b6431f8a7d0c7e288c1e48053004210f4108854716d90f260298051009a0f2221ec63f09962df426f805300a22c9c2b78599270e10f4632898916c219845ba84e513de1f148898aa323b62942265ca2300a601446ee952116da2c9c53e842f17810b66265863f144629f41c982d88997168c1c185b7099628041cc8a5c899716dc1c887fd099615ec50f45b7944e2b441c68a808b47288c566838d14f90e0e49b838289972804513838b13f90cee169833b0996543460184cb890e006a1cfc6190c362d6a169c4cb1bba0b4c1cf8b43157e28542d18a9502130e8408445a386be2a9c536439f873e006a2cec6190b39132e16987bd09960e1402985a318ca2d5c5a18777142a278436882510b6e2a54536821109da46122dbc7fb157e16b61f481088b470b4c2c5c7cd152514c650189d115a10ea65ba8acd0ffa2df21c1c6d70a3e14c2169c2d307ed0b6655183e913690b4e169925d169d0b4e1698b4f009a013c36b8bf1273e15ec90e85810a3e061c2f187110cc20ea40d985e90b1616ea169c6f116be0b4c5b0925d07050b4e37882d305b20e0c2d18aa32c1626d22d1c6f105a60b641c18acd00a631944f78a2306ba0a3450c42d98f06) (q (ReplayFast.packedGroup 6 0x97c7cb415184fe31ea0a7c46f01ea01d2058c86f25ca186491294bd1ca2127c058414b88ba04a20a4c61f0c320afc0fc41478c3618643ce823908ca19b2094c61d0c32154420c41239fca504c81a411d847a01ca056c57f2036012c00e806308b2538a032c0df01ba40847e0823d0725018e30e861b0abe15fc80d845908690176114822d1f82045c81a405982c2187430c84191cf6195c228845f2042406c81a80f30afe0dfc997401d803a3d2c0a48ef5029e3b040aa8fe502ae409c0a28e3103ad007602e80650c3a3c8c00e8fe502b205440a590271d823bd46488933015240c40ce855f0afe3a3c80d805789de145a00ecf23015a3b040a38ef502a6409c07d805900ae019403181451c62187c30e861b0c32048c15c825f025206740e68e8f003a025481a8807100a24f441f866d01320472091cf23015a3b040a38ef502a6409c07d805900ae187c30e81231ca203ac10f893b100a0254747819d0431087ea66903500ca018c0a6c61b0c3219aa091cf23015a3b040a99027299a40d407d805900ae0194031861f0c3a186c30c808f100e24f433540ad80ba016402b81451c62187c30e818102fa40b4728808f015a048c77a814d0202409c4028829292a155c80a412382fa3944499810517e606740e7900f1d1e3e5c5ac8fc11eea099410f40ad82fa3944047805d00b2015c03181450c3e187409182db04e23dd44368871100a20b408082c9015a3bd409d82650152073c7e087872b1509c630f861905720b6c13842c99c6206040be902d1ca2023c0579495093e12ac80a9021097a0b7a149c08f052305f4728427d812a3c8a138c1f91ee9094e0808f2284330314012889883b72b542e886b7092a4dd43094173a4ba45942e68a091846475a0b8d0e9235504e694c81f8818f153c98f406b8036031c0ed851d1bc205c436c817300d6585c2048138840f560c0c84139999e388413e8c3a80d718a406381db040e04e4245851d016a01ac26693c709662cec0d281af04320dc40c34219832a005c32c958680d7031c05a81db040e1b6428e92c1030a01ac10c8207018e076c28e848b0db22eb431481390f960ce4399873b0e8e0d341d18b6b0a0206c41e78a2d244101ae10380c703b6147424586d9175a18a409c87cb067212cc12987330e760d341d181b5088210ec1e7806b081609c4af0922084e3020c3148a2d0d1d094e0ed80c7040e086689a81878a3a1bcc36c83f3132904e63e5833904b2096c28e86f30db218140c384b3087e4f1c15a8139258217cc8924207818e076c0b98ccf1c4235347248c3b04aa29c20edc0c702e637840b881db1c4230ec8718cce83b7388461d897b0c32371c2428443190105ce2f2921d244105c62ea85d92442487471041158dbe17944e44113895e206c12a835b054a14bc30c87c105220a4c0ed8a6b15b2104420688a1113a044c1a5921710d604546078ab5068a0e641298171105a21ec0b9880883b70a4c14884af0d9a0ed41888103022622ec208950482eb0a941b189b082e7086441240c7818e333c3ae86190f8205d46f0852f040e2bac5738c1f1a6e1b340f982a506c209541b98173185e1ca413882370226094c0578115105a0b244ee887b114222740b884e5242e21ac3188103081a202441282ff04ee08620b9c361054a07cc366852f0cc21d74443834b1242227c1d9897b0c620b24162876d0aa60c1c3c990e31b623be46d9411384aa0d8415281f30d9a14bc3ae8821101e20b443b839902260fe413888871106248444f83b3242e0b141a281030f2605cc17a899f1036086431881db081a201210cc64704310fe612980ae873309541b082a503e61b343ae89dd169605cc05743738a5e199c232845f0cca36c41cc8daf0bb22f6c6d9425386c2023c2448544840f05d46f08ccf1876094c47781771a9a49741b085471b1105d666786290b6a36a40ba837306e2147c2f38c3b03e6094c6f6836d040d094e6148e20840f45549ac820682eb0ddc6c48c3b199e1d740f9870106ce24bc45192eb1a29031e6f08da90a5e333c3ae86190f82120c20985d70d9627e44d68ed510aa031c492892d08c2244447c95ab13f61524047811316aa094c485885b01fe1594a44817484a7036c01a88ed105e146405684e909c6251c1fc82531015152629785d7082627ec0a985548a8f095415284130e0227945358925076a40022a2c52f04aa0a944ee8345117622f4272881723e6154c2e2454389161b64133451f8bae0dda28dc51f010a0fa21abc51b002a16942d387ad00464ee41ab44298a5a186c3be88fc87331d6c7ab8554871f0e3c6d442878c1e18442c28b3a85030e3c6b1405386ea014a05cd2d311261bcc3bb86e304a20e64108864f0a860a1c14084290cc202e414489c50e1914fe04c81d4826305244e581308a771ae435880e904d114c614e837e8a4b05841c944d986c2255200ec01d09b1106e00e841a8a37007428d44e1803a138221fc01d087d0f4e00e83d28a3f00745dd4505803a1652265c01d1c39131e00e867c890f0074636443d803a3002211c01d1205108600e896e8647007419143e9803a1f3a1ecc01d0fa1005e00e80168797007438e43c9803a21a20f4c01d03d10ea600e8ac0874700742c843a1803a33da1cfc01d162d0e5e00e8f0087270074512438b803a51c208bc01d022d) (ReplayFast.packedGroup 6 0x66203ac001204e06f403a8899126600b4a70819080eb00647e080dd0002409c0b0801d1c62187c30c80751d820414054954f0aee075c74c8fe50572101411a81c12a6a3dd203ac0752036012c00c8fc101ba00048138161003a00dc0e0885d11a621dca3f903100fe04fc08e802d1e4653840478e5080ff058430e861b0abe018c21a8439206a019c27780831d1e3e741208b2c80eb0004813816108de2522000c46f00323f0400e80751e9601fc07380010282057c7f2814702a2489480d415181ba012c22b8cfc828f3944237807500fe039c00089332b9500f630e861b08ae00f20a0c933009a04ee077819081cf00dc01a8ec11ca2056c077804c8003000481a846500323f0411b807f00ea3d2c06e846f0282406c1fd80e7026e01340748e8f008a1882073c01d29ca4bf4747400180ea3d2c00c8fc11c62039c0008f9d018a406c09d8141046a08bc7f28f7503ba18d45b983c4827738c430d803700722cfc09d8ec11eea194c01786170409050602580dd003a187430d92b9101e218c46984350abe158c05490311d8206b480783bb21ad04ee01c80351eea393472840c587f613e426180c4800308a400040e780323f0403a8f4b01ba0074718806708ae406c1fd84f9098603147ce808310ee3ca2062d4cb0caa078c27982668107187c30d813a80ff00647e080751e96037400e861f0c3601fc0418225018a039c81a824d08ee3f947ce83cd038e217443b813b842a09dc13c900f03523a3a073c22501ba007423280011f3a08fc7f283cd028e235c4c8400181ba007430f861b00023a3c0d4900f04ee0eec10a887d038d0006024861f0c3609e410a887710f6203c41b800101750316112808300fe01d47a5846f00323f0430f861d027605044998f23004a03dc0858ec101ce00dc7f2839714be40d47ce8465009203141098e8f029f0254402407588de00647e0801d0c3e18740ae8ad301e60894791807524fe412c499802501ee042c760803701ce3f941cb8a5f206a3e742328049018a3a3c06980951325039e7608025044a186c30c80e7206a091c23b8f751f3a0afc46f8279018a3a3a073cec1004a157c791846f1c62187430d8465028e24ec49e88d3149a21bc21a929b0292406c8168f75074a130431d40759e4608940ae80191f82187c30d819f033a403c74780d304f6513c41b887b11ae08547ce823f09763f940a390348033187c30d801908de03d40a78fe500ea3d2c0ae8ad303a63a041128243206a3e747ba80e7204e051c49d893d10ee21bc10b814905e23b04807819f1265039e0738dd280eb00640a78fe502a202a47608153204e149411282431e4601d47ba41538032053c2cb8fe50e0e40d43db862c82a300640a78fe508de039c0a8902681cf03d40b0852503a63a041128243206a3e740738f74829f09240a74151803211bc04d855f02a20564232903503a604dc0a94159803a03fa0a9c3071d82006400e8e3100ce115c80d83fb09f2130c0a98f75029221bc42f8faf06fa3a3a0a9c6371739054600c890d123e051c086c7072069026e2af80f5003a056c21181d3009a3a047f29035044a090c7ce8f7501ce409c039c79d08ca07240a3401980323f94039810d0136157c7a59021204e118406f90271e96007407f903f1fdd026e04d8e8f008a02a4760803700e63d2c810810d204e118406f80191fca007497a801d082a208481a823104563dd40a1cdd71f39026e0a98e5101523b040398f4b20420434813846101be00647f2809b0862403c0ac813f028602140a8901b07f61ab427a83a305d905661db80370056495c7ce804904563ae20a9c0a900e6572a08ec61f0c3a04fc07b88051e5104360398f4b00323f948108e3102c211c408e903504963b140dc8e8f01da39440a9813f021a16ba0a9c61d0abe15f42bf9031203639f441e94b2823b058406f801d0c3e187411c8463023a3dd4121804d1b2203b47478e51008a00d4319808d015a201407b813e823b08e401c80ad01523c8c7608075857a0522039c0191fca186c30c8075204e11c408b8073023a40d464a82431f3a3dd407390770152067c0ce8ec1201e3a3c15f827f11bd039e01c861b0c32018c0568c1911b501d6078815d00323f94810801d08c201d4740804d1f3a08941258243009240d47ba81470072250c48f80690c82035472884dd1d1d01d6230815d0c3a186c2398467206a406c0a3893b11a610d4aa4855f165240c200cd0211c62187430d815f049200641cb80751c9640d4238901b01ce3d2c1f283331e460ac4702819d1d1d039e124807508a2187c30e861b0c32039c76080a90abe3a6421a82b905b623547ba886f046607e2073d02101be092403a84510c3a186c0738e5102a63a3c27388ea82a750d40a8d0272042037c0d590310ac601ea073c111014e0a5200cd021003a03c407380ed1e963a3c7288019204e11840a8850a803302340af801d1c62187430d8019206215f4791813f1c0a00b480d92cf26c24f220a8c06701da39440738e8f011a03c47a580cd0492057c81081511f3a054c76081591f2e0f6c807925b20da4b749de82ec82b30ae49e18f2282a738c430e861b0152157c74c825f059e0bf480d8435107a51e20a8c2271eea05447608105268d05460768e5101ce3a3c0788f4b02be0074718849920620544807839d07b6))) (q (ReplayFast.packedGroup 6 0x3bd4216855f287e211c023801d00d23c8c62790d705720c2c1d786271fc9017611a82370245015e2b48ffc803300ec46380031e963c8c50780011dea011c30f861d1b9a04046458569100a40c480d808b012a023c7478e510a02038c0644003918e00ec00c8003204e15440098ec08007233c43f805911a2231c01d80011dea011c00e861f0c3a000c06680f101ca03ac0348fc11d1e394402e8235045e02347ce8fe51eea201431e80f91d81000e02b902102d6233c43f8059118e234c01d80011dea187430d806320365284219903109be139c001927b1d1d018e46888cf00023bd4023801d0c36186423588ab044a01a406a80e11d1e3f047628e8104e6090c81a8f9d1fca30647ba405782d6233c43f8059118e234c48f80011dea186c30c80f308ea01342d98dd3044a1e3c2af866d1ffa40d480d84cb1a62015a02cc0011dea186c22e845b08be114c8139021206a406c0b580f308ee132c02bc9b900973e747f2874b1ee90066468884700023bd400c931f1d810066463803b0027000477a80470c3e18740be8e511e46023c08088048007000477a80470c3e18740d28f231d1e04040a74001803a187430c8001202a004c76081050152157c00c901b2796409c22e8003119a1062001c0131d82041400c901b2796409c0018001202a1534022c1812059006600180131d8224cc0ce8e8f0152157c00c90311e46000480a861d08a6015c06782908027000c791815d0002405401d861f0c3a03ec025819d1d1e011404a8805100e231c41a814b204e004c6e983b108d64084a74901a8027000480a861d0076000c79180fb0096067474780450c3e025440288c70296409c00988dd0c36157c2bf8ffd2035012e0018f2301f6000480a801d0c3649fc2af804b11aa3ff480d857f204e154499a814a8097000c79180fb0002405401d861f0c3a23240a590270afe016480d8553009640b4403808f030a394200cc00302ba000480a861b03423284499927f1332406c760855f204e115c0ff946f0251000e7918001202a000c813845d1e960064760855102524cc498c401980024054001902708ba006c00e861b0152157c0318e8f0352403c00c80a91e9601d406e80df1f824084234809a80eb02a42c185891e960074718861f0c323a6415c825f080a0bf47ba82cf1fca0edc1189535038d018e054855f00c640c400090150006409c22e8f4b00760074718861f0c3a186402280d11d320ae412f8057203616242c182fd080a0b3c7ba8fe5046204e2031c001202a000c813845d00363d2c00e861b03563a3c1658ec10152157c2c2801981fe406c48288d303fd000e00d8f4b0002405401d801d02c2000c7918019206206ac747804501a2025408e401982c2000c7918f4b027e00ac016801b0002405401d801d0032406c223846b09be0cbc74781a929ca030c807865909ea408402687a908b6037c11292fb009214447ce4019803a187430d84530762408471384e328822172001c01b1e96000480a861d0c3618642af857d0afe40c480d845303fe235446188c9106e247420b849f1e46000c74781a9201e00643f285f48033406c26f84e30b264082001c0d11939000600189330002408400c8fc10c361864031815d24fe412c0858075124621cc03f9035046e118c335407f804a00ac0168ec11c6201fc7f283a9046a05241028f7480eb000c031904b02160094015802d24fe057479189331d8238c44218075206a01fc7f283a9040a1a5c7ba407f8a720b1c1c38285059a1e34a6840759216000c031927f0abe24cc760803700323f04000902101c2007411b80ad204e1e5c2d0406380323f0400e8f4b00c6218c196406380060004810861d11b2018c83b89990abe15fc81894b32035018e46c800312663b047a580370002408400c8fc1003a187430d902708c2018c80d8151086a3f942af939680c70004810902708c223b4001893300323f04031855f0d5a137c4af4063a04e3b047919467205a52f42668190800700647e080012042038400e8f23000640c40d081ab035a3d2c747900f077631043b4400380024084001902708c200647e080e100c6067c0ce900f1d1e09ec27591f10181018e7918063203600048108003204e118400c8fc101c200747a5807503523a3c30384eb012a3b0405e80a9106e157c3da407587f6119c81084611f82038400e900f07460eec0e38861207e03fc2af86ad09ea0bb2031c0012042000c8138461003a1874aa4856311a6241407f400380323f04000902101c238c40b080631e963c8c0018ec1020a02a474c93cb2a9e15dc0eb840520363f947ba804b08aa3ada001c03700c63d2c238816100323f04000902101c2007403a8003012a023c7478e51035239c480782250776426422a8735203501d607d80631e9600dc23881610002408400e861f0c3a01d47478e2710ba2014025804920363e742238735018639da03ac001204200647e0801d0c0e13c481881ad201d018e000902100323f0430f861d0c36067c0d0819d1e46403c8188e8f1c0a09ec0228095203603049e5883501ee041440380371d81000600c8fc108de000481380751e962b4c1128f2300fe067c0ce900f1d1e09ec0698095017620dc461887110f6020c7ce823f047609047f28f75206a052403180a91d8101fe2378899126600b4a70841f0982) (q (ReplayFast.packedGroup 6 0x187430d90248013000477a8253204200247a580571d82019c747803b00ca0a4c791403b80023bd42b3803b206101960008ef5008e187c30e821b109601944034067a04200247a580571d8209f402c8065806a0a4202cc0d5000640540008ef5008e007430f861d100e017c42584df09ce04b480d855f0d59015e001901500023bd4023803701f2016481880570abe15a401d901b1d1e1ab406a84df04fa017e30f861d19e1015e0008ef508c2015a02cc0011dea03e42308003202a187430d8567085a1a741e1884f203652f4476849f232a3a3c3cd87971fca424481a4009a04211840008ef501be002476080592062159c02f4059800640540008ef500b2394402f8569203601942a794bd099a40b2032c001294a3bd202fc0011dea015e216805710a501660008ef501f200dc023801d0c3e18740e0885d141e2014216808d00763a3a02bc01d107100ee001901500023bd42af856928ae406a004c0092041003630e861b0ad210d2004c0df08c20ddc04c817700f6165c001901500023bd4718855f0ad2406c23383fb13ea4f1c7339309291a2a3c321863909a9000e30e861900060024813845d0296105c76080650012409c0008ef50c363c8c080803b001a406a01dd43b2682015a006c00d00060024813814b1d82187430c845d082e127c20c854d205a06047a580011dea3c8c080803b008e007430f8bf908d232d474785291ca22f1404a80f5100e20147e08835103a20a41d5828b052d00360018009204e052c760861d0c32117420b849f0832153481681811e96000477a8f230202186c26f800720362fe427b8e8f2062159c97040098006187430c800d1d820024810847500be3d2c0b580f300b2105c20c849f0aa616cc2d5902d273e0efa02cc009204211d402f8f4b02d603cc0268225001a3b0422f845300b240d480d8879099626e44378fe502923dd202fc009204211d401d80011dea011c00e861900be3f940b683d30b663f043c787ad01ba40d422f84b080bf0034760800300023bd430e861900be40b42a984190cae4c4ca30845f20360bdc2af90351cfe3e7202fc0092042000c30e861900ce394402f849f082e117c81a8069079a1c1c7e040698c3a186400180671ca2017c24f841708be40d400490210972035c0068ec100023bd407c8e31272a0ae415f8f750df610da02fc0d7001240840008ef5001a3b0407c803b00be117c229903520361c1c5fc8fc11d1e0f342078ff680cf0c1c0068ec1001240840de8475007600742648caf1e46137c033805f08be114c81a901b17f21c1c7478db90b3d017e0008ef5008e007467e805f1f8208e408640678de638c406e8fc10e0a024a02fc0011dea011c1e88eb88013003476080030c3a186422d8e7b082e154c254902d1ca200247f281851e96037c0008ef51e464f0ca34830b1d1500660008ef501be157ca5840098c3a1864001845b082e12a4728800d1d8239ec2a9902d001206147a5400982da0024a6790348013037c30c845b001a3b0401d840900023bd4023801d0c36198400c878f29ee08b411b82331f3a3f040048f748033037c0b680011dea011c00e8f230032293462782b900be218441082250661017e86b83af06690066023885f103a435c11283af06650036001803b0c3a1864006903508be105c00c8f4b00be3f9403280011dea011c00e861b0c320f4c7e0823701ba01a44a1866a80bf00647a5861d0c32000c006903508be105c0b3803b00023bd430d823900fe3f0402f902108ea03d41c98e8104863e747ba87990e9619b44a18880808b16ac3c385b28033186430e8003001a40d422f841702fa39442568044801b059c01d8479001a019c81081d31f8201d47f2807f1e9603cc00c407f80023bd4023801d03dd01d603390210f5a1d42033c6190c3a000c006805f082d0196810805f8952129c728818b205900661bf85b2801b059c30f861900ce018422d84532042406c0e98fc100163d2c02c80f310f226e44378f7503ee0994148400b88f2002c7478de901d23f9403188770a95002e0b381d31f8211e40008ef5001a0e0c6988fe500163e72006c61f0c3603bc728800d1f3a09e42848214801b148c0324003919e231c46488d110fe38b442f884700063d2c00c845100ce018422e845b08be114c8139021206a406c02f8fc1001a3b0403180e901de3a3c7288297295209e426f8f9d00cb550401794ca801b283c006406380023bd430f861b02ce0e0c6988fe512723e72006c0011dea50fc00690d705720c24a668fe480bf006422f903508b61c1c810401980063d2c4638a0f00023bd400c902700be3b040b3806301ba037c0328fc120423e7479183d30c4a3f92031c05f1d8200ec46880031e96006481388c910be000477a8047003a01a411280631f8208d411b822f1fca40d47ba87ad05b650141d781be80c7000477a8047003a234401d8069044a0064813805f1d82059c46483932042018c7478d9108f240d462e82331f3a3a847ba40638032409c02f8ec102ce232c41688c711a600ec03a901b00c603b451d8e5080eb187430d807e80bf00ec46880031e96006481388c910be231c507805f00e901fe273843280bf000c7a588d1108e233c43a80011dea007402f80dd01ae037c7e08e5120420f4c00681191fca0ae48168149099204f47ba40758002) (ReplayFast.packedGroup 6 0x2c76080f90032011c0069027006a086c42588070012186c00184df000e406c27d827d1d1d000e30e861f00023bd40058ec101f200640238807149a00348138003202a00242378dfd1ca2031c046902d1d1e1304a95400d8016002400e803700263a3c0068003202a066c2c9401d806e004c747803b203600347288003202a00240008ef5003a52447a184c11e4606948168623206100de00480131d1e00ec80d800d1ca2000477a800b1d8203e400c80470c3e187430d84df09fa40c42b5843911aa00dc40340138c3a187c0008ef500163b0407c8019008e0034728808d100e212c41a88050076406c004801d002610b4a1f82970abe10ac2ae820d1f3a3a847ba805d04623f041e98fe48027000477a800b1d8203e400c8047001a004c728403b801a39440008ef500163b0407c801900064054023861f0c3a0fec01d94a70abe00f4747808d130100f60228003202a0fec0068e51001200eca53855f01d255b424f803c808b003472880090006405401d8e31019a0364067956d1f823a3c25b80a1060100f60058ec100023bd4216884b25ca00f201dc0011dea002c76080f90032002402384df09f63a3c009c0cf011a017a006c003202a0024a70802929f1002e0019015001211bc00681670016394426280ef28ea0132005c003202a00340b3800908de000477a801d0c3200ec0058fc107a603d40e983931d02090c0258fe5206a3e747ba887910fe116417b886f10a2406ca3295710572157c09380f7025d002e01d80610006405400c80011dea002c81a8459203652f424f803d10524b94009885f078e3d2a01ec0af006f023c791400b806e00340b38003202a0024237861f0c3200f441d800b009a018c12388791eea21bc646403d8076018401b8003202a003400c800908de000477a80470c3e187443f887500c603cc0748f4b1d1e023401e885d001620dc40480f72b0e09c47f283cd037d002e006803b00c200dc00480f31e96002c80d80e91d1e000c80a816708de38c4a54829709de09e48188f9d192e341c022857305321e9c0f2403d8012000c80a846f006e003443f806301d23a3c04688750032000477a80470c3e18747168805052e03dc13c95871f3a09c46e8403b806e003400c8003202a002423780011dea011c00e861d0c3600f4469887700963f0406c881f123e013c81a806301e63d2c005901b007610d2027c0370299012e006816700064054004846f00023bd430d83d301ea0e4c7408243009500f601b800d0032000c80a80011dea011c00e861b0c3224ec40780d701b23d2c7e081171a0e40d43c7866c806f000c80a800d02ce002411283931f8208d411b822f1fca40d47ba86370c5d00360048003202a000477a9027006a00f47288037205a514c80d8457001a060446e8f4b10a63734791403d806a0024001901500023bd4912817d20363d2c79184570c56003201bc5d50012000c80a80a7006e3dd402782450079013e2ea80a7006e3dd40278003202a000477a8e310c3e186c7f28057206a4c8431b802f07fe0fec16a86352036098c22b800d16e6236c7ce887f1271015e01a801d00e5013e0048003202a089401e8fe5047208ac0a19034807b05949a38907032d00de0019015001211bc01b822f04623f047f280f5084500de01a801d006e40d423280731fca00f448594de807b00640019015001211bc0008ef5008e007495c8a3d019a108c7e0403780320024001901500023bd4023861f0c3a186c01b8fe5007a3d2c079816309763c8c7ce8101011e20343a5403d806a00640048003202a000477a8047003a38c406b803d0262406c17b80c51f3900de01a801900064054004846f00023bd4023801d02ca132c1c181d31e9603347e0803d0382406c058885e806b157c0048003202a000477a85670ad240c42fc901a8033000c80a8009006e3b0401c8f75006a394400c902701de131430d8b3f08de000477a9225144212f421392d52036013c18690350ad23f94547879d16490066077846f02ce28840264009800640540008ef5003a38c430d861920420024813847100ae3d2c06f8019006e00e402d8b3f1d823dd40b38f2300b252c4713855f10c216bc46b878f1f2240d43d38617077901663c2878d0b5d00ee2af8c968033015c7a580011dea3c8c81080df0012409c001901500ce023c7288059149a215c00c85d52962157c64b81948033015c7a580011dea408406f8003202a002481384710d421c54391902d099a062ca5e8ec120364c6401d8555003215ac4798911242e16fc79581791fca0aec351406780023bd408080470c3e1874403805990be015c7a59021003a389a02bc003202a002481384712042000477a8047003a187c30e816b1e46040402b8e51006a036c0478807100a20a402c8e8f01ca0134112881d08aa52d471c901a80b3000477a810100b1015e02b817d1d81015e00190150012409c0c2902d08e2015c765961320164f4c032c5d11845015e01b8003202a00248138185205a11c41c5822501d63c8c0b5902100023bd4023801d0c361864267806500ae019c6e985b3008a3fcc2bc878f139a1f64263865d26ce3e9481a8fc1051e53da033c0011dea007481885b9085a3b744298e8f118253c426f932680af000c80a847100ad0196001901508e2015c00094611de9015e2af8dd28077)))) (q (q (ReplayFast.packedGroup 6 0x135a018c0311b5238546148c3a806335440188d0324463392018c03112e6485c01a9185178e34ca01bcc9b199e32fc64787df199900ae1c2804506e20bb2013c02324ba00142f380090baa00740008371004e1abc38187e1250200ac2e94027800a046c92e800900020f5c1b885e70baa007401b81b50bd217fc013403ba24e447486c8d0b168a43b201bc00900020f5c011925d000a0dc42f385d5003a025c0b081330f6e545437e9281014606ec015c5e9004f0bb40154013801200140c680010035002614d8023002600241bd8125008a003429883ad03e23e6a004c29b00460dec004401386f60a6c011800900261edc09285308027046c14d8023000a00ec01b801d0026100c4ff8045070a00240888af504be175492e859702ce325c298821d0f62009c9b985e903d60ddc02b8e21009e385202bc3772ca6398c4c3898511ea23fc8fb81ed067a015c4938df91a7e340c8c28c2a80af2614408898909ca0ddc61a88f71fd6351a027c7bd0eaa013c67c8d371b5e365c6ce82a70851013e5f791588097097c28d40498f86292a023c6c10a75011608d83ea80871efc182403d8f822c4a01dc01d0046046c14e829b000a000400980090db21784092818b0c161dbc0378531001a124423887b680270a6c004829d002600dc2e0812506fd004e2ff80132a2a4a0201bd25d0bcd0006011811b07d60e6c002801d24ba00040d780370bfe179c01cc097007e1b6428e8339091622dc59d8ce9089500de0008005003a182c2f0811b0046007400085e907d60e6c1c280050baa4974015c9df03aa00ac6a58ccd187238846d38b091b8900ae0158a99006225cc8f58035006e2f9c18b8d4c806f594ca3b4035980e30ec3ef8c2a8063457c7bc8c1c8057340c68a8bff19f6339439f8c8e80270a7414d811b07d649743798eed1b8601340b380130d1214743f092810bcd004e92e8eed0736136c0d1801300490006011811b07d60e6c002801d012e00042f080272502004c39887392a2a0ef40c84027812e0a7401387b70fc2174c81d898a804f0a7408d86fd0e06028c1e0876f0321000692e802302360fac1cd89df000200741c280050f1e0ebc5b18027191244448999199038605544308865256a253c40088032ca607542f38a9912ce127c01f82752456341473190b322e6261c99384c90456256c70f831d05460c6a013d25d0026179c012c03f1715004e3798097053a009c4ff8013056e02cc2e084b3149e0972009c6f3023e125a002c11b0046004c0028025032e065414e81672b0e00aca6c40258046046c002829b0026007404b825f0012059c64b806f0a6200ac10e87e107de4dccaa3819680130b843408934800b004c011801d053a009400281610056536409f4005800a0a7400e8025004e27fc011811b07ae004c004803125a20b62018c0311c764c9c16c4031898a0bac4fa802d264e06c43098303173d00b636c837b06e2025c37985c116be0fd465e8298800b0a74012802302360f5c1bd83710026025c92e80050056058401686f31c76170428e854316be1e843d38cbd03ce098a016d327036218546aa402b8db20a6c037800d08e256349f24005812e02dc04e809f000a1f840324027a4ae48ac013803f016d00a6042841f2c2600bcaa88076804b009408d8192804b0f5c009829d0536008c00e925d0152059c64b8531001a22ac3f0898b18ca0624a2c85d12456308c004837119ea0bb402140138236007400b837b02360a7401187b70e0e0094176950704421a04345870306fe1bf400e801707ae05a4a8a809726fe004c0b7801b002e04cc0c983c1240a00a499381ab20ae07a41684029836e258430581e90a0d004e1eb809724ba046c0ad8189091a599400981b10146173c6118009008633d2012c11b003a0dc400b4023853a008c345803103e20f6c1f0835300620a74011832906420f6c1f0801d24ba046c0148035005602dc9688025027e0b62015c68b03e2025c19c932700561e943d583cf05b100ae00b89df099a07541768171235d00a6011868b03e2262c1948321012e49740938319005a00ac01285110d0627fc01b8339019200a201bc0170bce1094028847b089e17fc00d403587c2046c0c84031853a008c19483db07c2007404b829b0236148438286ff0796028c1fe8191005302a416c401d812e0a6c14e811b09c21e1c243801d07c2008c19483e900521c1437f83cb08d20ff44e18e99032100a63c3829d0536121c00e832907d21ccc01182f924561a2c1ed83e1190a1384696855f24ba046c1d781f1069e1e3c1768687235a44bc8d7914f22da46cc0ab80df007208cc02495f6803b0a6c14e84870f6e0dfc014811b003a0a7414d84870f6e1c0c1bf86fd012e00c40518a11003500c6302801a803b0a7414d84870f6e0dfc00e8029953604dc00d401d853a0a6c24387b706fe545400e8953150a06b409a8703012e1bf416083d70e0e05a43c3835526b21b0c12d82870062101c815849a803b0a6c14e84870f6e025c1bf95070d1605a43c38c85023616140b7801d08921004014802f000a097489a801a803b4f1c30284ff09260eb4002825904b60484018401997fe0db4647401383b605ca006c1d307261eda004c2f30011002e9cc89b0801345fc179910505ee468a003c76107ed000e0ef8fd88003187430f80011dea) (q (ReplayFast.packedGroup 6 0x1c6fc4057800e369a028c0071b89013e0038c7e809b001c2f34049800e30e2023c00718720d746c3403d8a661bb42f5803d0e2a1c940fa403b86de00a200fc00713bd007636c86f3132a007c0c3400780ba00ec00e83f7000e0cec1a18c33183a0ddc01d801d0f16001c02485151705007600e8007185500ee003801d18560fdc0038049185a00ec003963f06ee14bc3c387610f7e2fd43af921d0af64e7c5ed80570bca301c00a87af186a30cc60e82a50cc2186c3bb968a8077001c61d403986b60c24a9392cc80570d1c334400786ee3db45f88f6d000e01242bd86d7273e57141ac80470056367c6a08cc10a8e3802015c0490c7e00ac652400f84be0ab40448f9a800f0fdcb1f81e1000e015c02d4007800e58fc0f0804d003a00e4036837907ee013c02c8e231a1a00ec28f863f0ef6006c00785e900a2314202cc05707ed013e1fb8057198d01361fb806b0af6186401d852f0f8201b41ac804f193633943bd804c809f1d6c30c854704aa22bc647403980760fdc65f83670af6015c69f85471be5001e003963f1959001e003857b1ed9001e15c8f6d000e015c6d0400795ae2b6c7b680071a660954152875f00560d9c00e8d9d0d9a07cc2578113111219841838561273d0076027855f0092001c1fb83770f1e58fc0f0805900b615ec9cf8f1904d60d641c7805f003a30b470085471a8100762af837707ee1e3cb1f81e100b2016c027857b04d6001c78c838f00be2f6c3df85ed0b1e00e448a8d45003a383a02fc04914862fd46608cc71a32074464d405d800e3c6202dc0491c1201ac70a405987ee58fc02b404f87ee00ec1c0939e809b1d74901403b8c7e00ea024c5e3030500ee0158ca6805b14b43ad80488057078400d802b07ee18fc1558d7c805700b4015804e805b0fdc15c80570c7e3602015c75d0c32013412a83f7273e0d6490e85e51c4600ec19b802b057218fc6288051114a0a04457802d19d501469cf86d70ec218fc3c380150f2a2c1c3d7404d87ee18fc2bd8d2a805700ec02685e907ee18fc6098d8103e600ac695805117b6360a028c63f18260f7c55e8ab912da5124130402b8c7e401408a802b06ed0136026805080af48742f2804680a318fc2c38d2a809f18fc609404d87ee0cdc36d82b90c7e222c7d180478c7e4e7c340821d03f60054a558471112900ee31f8d88806f1ba401b40398a5e1d843e08941109a4b6448a876d03e6312c1d98bfc806f095424287bf02064a5445f89850e3500d63de847f252217ba017c787083500b630c841309061b2c12a852f0f861c040f980ab124a4b643f389468053005c0148919005900ae6c08d5d25b235f2014c035005600e401782ad0052498c00b87cb06aa4d6435886b90d86096c14f81f116be03b429e82e3058e00dc0cb402f855a097c0174039a4c614fc0bb4013855a4aac12f87cb06a20d549ac832b0d86004c3f58262806f004c040402b806a049401582ad05c6097c01b8354806b0ab412f82e505d200d4226831f006f141429e4035855a0ba42ba819080131f2c074800880570f6c856401787ee005c192812513e1005e015868d002d00c66778d8918d2360c6b582c31af5005e156825f002e00be3c381a6802f005c000938a802f00c4017956307964e7c01582ad065600d41748077084232242f380171f36278c35886b91846291c61984cb1faa2ab201ac03105b600d41bf91871f3500d6079813a806300bcab183cb273e00ac01880f3002e0cac2f3403180560dfc3db402f855a097c3e58035009a11bc290821d0062071413187830c260d546a4829f04b200bc6764035855a148c07a8031038a00bc17183550d72096495b82028063182c0878936805f0ab43e582c708d900ae156802b05ca0f4c01787ad08d900be156802b05ca05b4a13402d855a0d52015c47502ce16cc16985aa80530924612402786fe1c42012c6d908e211e42694023872a12fa00ec2a50625004e2e38050801b18643ac82a50f8614b443581748013032c3798268800b49b400d4001800204ac49b400182360a7404b83af00460074002800d093e004c0008087075a0d0402280cb031e06342f0802b141244e486590eb017e42da000c013001a1b640048005003a046c011809700020f5c0c7818d0bc2009c3db85310dfa05bc012860b014606da012c025035600e2013c11b0536008c006800900020f5c00280270bc2063c00e829d0052122c01691248053182c72240278db2025c37f8707079614740518cc30f6d004e004801b06e20002006c009000a007408d829b0046025c92e8013004e1c1c08f800d0fc21edc04281450ada058401484df1dda179c017830125024934023802b13fe00c41eb819080633a0c75583af0ba6552c01d80312086426482083a71d0e42e2018d14b19aa4692013c009000a007414e829b00464974013806f0a621f844c587b703e222ac23885e718ca087401a85d30bd2013c1ac83710baa00ac1bb80370062352c63f87271c41013e0048023008a00041aa83ac806b1ccc45340278026001400e811b0536497404285e7004e00d41eb83ad26b20644195925b25a256842e4861313fe3a1459d4035810a0a6c0048035005f080477e802f083e087201ac02324ba0014022837106b200ac00485d5003a01dc1bb8037006230e46d38df91a26384c6a587810a5a) (ReplayFast.packedGroup 6 0x164041877923fe258c4c4820b112627fc02f8be900c500e63fd8033800601747048d8901620ddc2ec80530da23de44bd834b0066353404d826d03d601dc70a802900d500ce001837700ba362470485d91bf6129468a402b8052333a002c7fb00b5000e1fb800500060d0c00d4027805a22e2001c003126d009606882ec802319dc4ff8c1b047e1ec2001d5630bd20cec3788071070a006c608803301ba000c0448025006e004401386c700f634fc6a0805b18c2339469c8087009a1e0401e40278cee31949d184691261004601b808901420044071802b00ea009a015c2a7006e1a8c659802b18ea31241ea804e804f22f445f881712fe3c1c38b8533019a0162012c08900e600fc0508011004e02140888024804f028400885d506ee009c63a8c69094a013a013c37712ce028400882a7011232cc45c88bd102e009c01c8eef160100e66f7802d1c01009e6be80671af635ac6c18baf00f100961538039004a009c6b5403998ea31246348c77009e31e43c087590a661864435889d012d009e37680251afa019c6bd8ca7013e360a012c257154e332402f8759007100466958d3f18c2326c0518d38800701c460880332ac617a419d800301b234aa001c0dd00663044ab1833b00e2035c01b802706b201c419d87832ac6035c01b803f04be17a41bb8967010200942ea80030512029c5ae87af060e1984008804101923bcc0474041922e246c40b92d3117e25f406986a314821d6c0338049012a0162001c5d506b200fc36c95630bd20cec3788071064e2464385824f00060c8c33082e705420cfc45d88bd117e4b4c40b897f01a62e947798a4100a1009636c8783067601040c980b5009600940538f2b055e02fa040c18d024a0f24788402781ba1bc43e380270322065405680b5013a0ada013c6d90f061bc409280271ea60f2405e4027824a097c3c180810096029c1d8802681031f1c3c181070db201c4293921901020b7c5ae40d78bd201ea05ec0bd0e1100ae0348dbf18f23604518802a80f7127c04580e301ae03940348dbf18f2360403d8a31247600aa06bc719054e035c03140e58d961864072806700a200ac02740e58bb61d5418b914d1855038e24f8dbb00ca38046848c7708fe1bb4518859c81c31b4c13640d59b12019c6bd8ca7146e35f204ad5c900c5015e04d8c60809b31841288c06808b1984554403780ae00dc1d7809500e200dc05883771b3e0fdcab1833b0bd228c45068d950066006a01bc045006e36a2022c0d51ab900de00d80370f9603841b881cf1a920e6c853835300021ac435c8045009a065a014c02906ea005a01bcd3301c603946568cf51b2a30741ca80570eb20d8c3688a170e7e00dc2ea8d9d1b3e05ec00d40e580ae1fe40bb80e31a66015c37987e3195a33d404a83630132368460e956703e6485c0ba837681c7015c07080df0fa503863f1809481bf02ac1bd811b1f050376378878317ed036e4848e088117022c609806706ca34aa068c37102360e1406840d980b602c46a28d4106ee28fc69c40d799ea340c8a68d08803b00fc00e40d5800a0fda038c0710711034e7078df312d636fa05bc0b70091034605583ec819f02ac4ca40cd8d9e452204dc0cd013631a41b88000819b026c608804f01971fec640409b813602ac1cd913506e22d1c0e78045056a0654b0183e680533e6c01481cd0139032663b8c7123aa31d201cc2a5007102fe3e380be818f03149d2402588ea0092009c01313cd03160558e4080f31bb403c40c387c6019a05fc6d9088902a61bd80a8815f02ac1f840a981563e0a049c1f30019023e6a08d0913e6380a03ec0bf00b900060e7839b00020fb2026c09300f9011604d81cf073644d41b883a306a6023c21e86c3056a1d1c6a480450a1a06c4280840706e201342668206808b026c0e7839b226a1cec159837107460d4c12d808f008a30dc09b81b324ca124a047c09b07360dc41a9825b0d860e8c89a87470e761ccc92c81cf1a92030c0db81b1011e161416e8407015e0132047c60b011e02a42f0851307cd030e50e80c881373ee404d8b4c81830dc46a640a19a1e34240318c8f1a0633ec62b80a119c902fe39681768033006403140bd84be012c3d8847507b1022e05883af0116016a01dc11b0075029e90c80a681771cc42e94053816e014c05883af01360ddc1fb8ead067617a424e8c47141a307461086d90c064e9400e40538176006a009c05306ea004a05dcc2d20e214dc058961f180e30ac1bb8c1d1b32411c5ff40b1999602c41b580b78ff630ea059c7fb199d02c60588109126d02c61b5835f180d02be0d08e99032213340ca40ad832213240ca40ab80020fda053d4ab053d00b630c802c808b1f2c89a83710e661cec2058044814730346a340a18dce027e1b18759054a01e203fc07f1e5a019a04ec919254607c2014c3750051026e3c183f68133000495b409785465762023c04700b502566ae8da90ff6015a013c0270b61023e3e483b90bf6102a046c3750655022e1af8046800f001c16b4089800e255a043c00709a102160038f5a8103001c0404083800e334203fc0072c5901ee003948480eb001c6114073800e3492037c0070f7101b60038b6280d3001c7094067800e361a032c0071c0d018e0038d1280c3001c666405f800e386202ec0071c41016e0038d4a80b3))) (q (ReplayFast.packedGroup 6 0x5ec2ea8e9306ee000423e80ab175215042878044801f316c62b400b87ee0014008801519ca003c15182b90002016c3aa87bd0c32007c60381f3003640ac9c783770a56002c69f4015806e003c02d800106ee30a4603400f800a037c64d40098006036c6a0400187ee003c00e801700061ef400280ab0daa026403b8681043a390435b86e10de63a840f587111d2a009400a80230baa00040048ccf1876320470d8dc71bf60db4368825104221dfc21784ed22e2486c0604009800a02ac720802100521b443bd8005015639043de875906da00246fa8c751b6e094410884ed102a486c2428d3f03fa37ba004c005015639040048c711b82010c296837680130a8c39f8599130e227c1628307023602bc1b8892b18c100060018005004a1bcc0558c571a2a2ffc00c8cfb1a06323c39f85f119ca0dc40fe80010012319c17d40238006001401280231a2a2ffc67d8d0302fe323a011c0030046333c014c3691891008e00180050eb20a8c0118dfb1876320470d8dc7085e0db418b8211018245c2011c00305461d64010836d21c625e44b9889f23d60b14a3b83070bd232243f085d2804330d46108beb058630aa00ac21d01321bcc05586810e2237f435a87630f0e32143d88357077a00541ee8190802f007400789651a1a005c0018e15001e00146198a170022351200bcc33003a331c686800f002e123c01b40178006005c010800f1c2a351401483630baa001405586d9132a39046df8e0f0e7e008c5a48df28053003c70085d906ed0086002801186e2004200ec0df0009005e0018e15000a03441ca8d44801f01a4002800f06f6005c190811b015d005e0018005007601f2007c00f00c2001402480170de602641fb40178006017402786eb000a0094031877b0daa01bca3b84d9130e016c916801700be03141fb4017800a0dc402a801382ee0046000801a801f1b54002806307ee026406286b70de6017c028804f0006017416180591d26006a003d21702e9001600d8007000a2e540088013001e4e3c2fd81cb06ee0c3c061400f8006001c67780670026329c3ac800f1b0631a46c480051af600c4021852b2501004e0018011001e001c002808d002617fc01840118006001c0028b9500ce3624634800f1b06186c3bb87a91a56022c60986d10022329c0178d7b04ae0ddc3ab852d115e33ba008c25718b6255434888bb0bd21754aee8a66801f000c003800f1a561ea45ca800500ce022c06386af0db23a4c01b8d7b06ee411c677400f8006001c5ca8c691b121bac0338c13002209446c08029018e329c36c84a1006d001e00387fb001d00464ff8ea100ed003e0018005000e003c008801b002e0074029802b00421bb46e392810bfe083c3988739011a0ddc4ea83148057000c1c68d148043000c7dc8003000e003c008801b002e007402986d1051a094405889ff04160bbc447888504da07ac03b8e15185e00aa00ec003000a001c008801b0f521fec6a680b1003a1bb46e391fb041e37ec1bb8037208e345200ec003000e004400780170f52014c0588fb913fe031c10586d905de00dc4478377102217ba00bc0030ff6386a008c0030196001a007c003000e032c30d800701621ef400286e7001e006c9c78e93006e11f41bb86cf0bde25ec4a2825100a5003e0018005001e00441c287a90742006a008c003001e137c373861b000e02c43de80050036083c2e7928106ee00dc2ea852b0eae1b3c2f787fb12f625e45aa8b511bf6014c1a5889311ea56d4128828d01c209bc14182ef128a076404894a90946120441b855b01fa2022007c007000a1fec001800f1a9a37ec6e388191a29003e00186e70c3602c400782a91f3600dc12783770d9e00d43fd8dc6801f000c0598003001e1fec6fd400f86ee1d643de852d151a1fec0018d14800f000c7dc805d009e0e443758049051a001c02d808b00c632cc55388bb00be224c25a89fe800f000c0278049051a09447dc805d000a018c3bd800700be08445fd896300c217a404640078f0a27fc063820b014a1abc4b18f9b0bd202ec008400580063ee40018005066e1ea40078cef00060a9c6c4877b1afa019c00b8377000e0d2200bc3370115003e0028337002e003c027801d00be018c0238aa6803b000c02e89ff159e082c037881300c5003e00187fb1c120ddc001800f0dde00746e38c8101621e1c2ec8ba7073e3852007c003001e320200ec00319022b3c007ce1b00423452002c003002e006c02b801d001e00146a6400f8006005c00d8057003a02dc00b801b0f0e003c02b801d0066018403183090546088c10480688067000c00b801b0f0e003c02b801d0ff6333c68a83090546088c1048e14803b000c3c380671afa362469586eb001e304c03f8ca719de09443bd82a304123604250803714e20ddc7ef8694802f006c00e80171826006c019801d002e1fec024401d803600cc00e80390ff60164041804f0ef2313412b898523ee4b340314039803a02c402c8083009e018c409820b0079007600183370f5235ec6be8c690ef217b437587e9130a022c8fb8cb319dd005e001803300ae00e437580671af635f469586d10bda00741ac807f002e42b49ac82ad19de0e148ad947713fe26246c180b90061007600180331afa019c01480d5006e00746b58c5906ed00f64ff821100bd00e602b80330072) (q (ReplayFast.packedGroup 4 0x1764000800507ee037c03580090c32326c6728d510ef610744bc90e3180d001e00180071c1200140048d4106e201943fc80128013000c00380010016003470480650eaa00246168075142d0026003800d185a000c003800b066e003400481770002019436487551c1201b4002825506ca285c8c285d5117602ac36c80df018a2654272834b1982380c6dd91f3181e5744ae1400d86ee000c00582a7066e001c03680010c3200143ad852f05da00343bd88c512b6261c2cd800f009e014428180cf006d003e001800b001a1dec19b800700da14bc15380010eb618644ad89791eda001436485d90fae037c00f400d8006001400d81cf00023db4054806a801700141bb8f6d01be000c00080630d920ddc0038d090bb234543148c8f06c616f44b99217001d001e00180010016005400b8019000e018c68a8d030ef2024c1bb40078006000400b801903e600540058377001a37ec02c80072309003600183770002005c00c81f30016095419b82b9003e1d7430c87810a5a0034457805c8033000c0058337002e0ae400f8015000a012461d8bff0ae230ac05580190b3230844ca8037208e0dda00cc0151856002c5ff8001130e00b41bb401787ee001406f800306ee00540058001191e333c65f806117ea009c8c24015800a14d400d902b006e) (ReplayFast.packedGroup 0 0x1200141fb80010022016a000c00507ee00440018377000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42072 : (runProg 6 (evenMask 217) (s42072,get4 s42072 0) p42072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h64 h77 h78 h86 h87 h91 h106 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R (R Z3289 u48 48) u56 56) 64),Z6517,(R u1 Z4 1)⟩,⟨(R Z911 u86 86),(R Z4204 u87 87),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u65 Z1698 65),(R (R Z5100 u86 86) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,(R (R Z5817 u48 48) u112 112),Z2443,Z2443⟩⟩,⟨⟨(R u68 Z170 68),Z3506,Z6660,(R u68 Z170 68)⟩,⟨Z1151,(R Z4368 u91 91),Z1151,Z1151⟩,⟨(R u53 Z1877 53),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2703 120),Z6046,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3721,Z7254,(R u1 Z398 1)⟩,⟨Z1363,(R Z4556 u106 106),Z1363,Z1363⟩,⟨Z2021,(R (R Z5468 u91 91) u106 106),Z2021,Z2021⟩,⟨(R u120 Z2897 120),Z6206,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u78 Z691 78),Z3880,Z7608,(R u78 Z691 78)⟩,⟨(R u78 Z1545 78),(R (R Z4909 u15 15) u86 86),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2225,(R (R Z5632 u48 48) u112 112),Z2225,Z2225⟩,⟨(R u57 Z3015 57),Z6372,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3353,Z6545,(R u65 Z26 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4246 u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1761,(R (R (R Z5141 u48 48) u86 86) u112 112),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5852 u48 48) u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3568,Z6722,(R u65 Z213 65)⟩,⟨Z1235,Z4414,Z1235,Z1235⟩,⟨Z1929,Z5339,Z1929,Z1929⟩,⟨(R u53 Z2731 53),Z6080,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3757,Z7424,(R u78 Z467 78)⟩,⟨Z1433,(R (R Z4596 u48 48) u112 112),Z1433,Z1433⟩,⟨(R u120 Z2062 120),(R Z5508 u91 91),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2925 57),(R Z6249 u77 77),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z738,(R Z4060 u15 15),Z7700,Z738⟩,⟨Z1595,(R (R (R (R Z4959 u15 15) u48 48) u91 91) u112 112),Z1595,Z1595⟩,⟨(R Z2267 u48 48),(R (R Z5687 u48 48) u112 112),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3086,Z6412,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3413,Z6574,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4286 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,(R Z5186 u86 86),Z1803,Z1803⟩,⟨Z2609,Z5972,Z2609,Z2609⟩⟩,⟨⟨(R Z306 u15 15),Z3613,Z6983,(R Z306 u15 15)⟩,⟨Z1305,Z4446,Z1305,Z1305⟩,⟨Z1961,(R (R Z5390 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u117 Z2750 117),Z6129,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3797,Z7492,(R Z544 u91 91)⟩,⟨Z1470,(R (R Z4654 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2137,(R (R Z5559 u48 48) u112 112),Z2137,Z2137⟩,⟨(R u121 Z2941 121),Z6302,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4128 u86 86),Z7769,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1617,(R Z4996 u15 15),Z1617,Z1617⟩,⟨Z2318,(R (R Z5733 u48 48) u112 112),Z2318,Z2318⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6453,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3471,Z6614,(R u4 Z154 4)⟩,⟨Z1082,(R Z4328 u91 91),Z1082,Z1082⟩,⟨(R u4 Z1836 4),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,Z6006,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z353 4),Z3675,Z7097,(R u4 Z353 4)⟩,⟨Z1335,Z4496,Z1335,Z1335⟩,⟨Z1978,(R Z5418 u91 91),Z1978,Z1978⟩,⟨Z2806,(R Z6170 u77 77),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),Z3841,Z7569,(R u68 Z581 68)⟩,⟨Z1505,Z4688,Z1505,Z1505⟩,⟨Z2193,Z5596,Z2193,Z2193⟩,⟨(R u121 Z2973 121),Z6330,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4164 u48 48) u86 86) u112 112),Z7837,(R u65 Z845 65)⟩,⟨Z1643,(R Z5042 u15 15),Z1643,Z1643⟩,⟨(R u78 Z2383 78),(R (R (R Z5773 u48 48) u106 106) u112 112),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3209,Z6484,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,Z6522,(R u1 Z12 1)⟩,⟨(R Z916 u86 86),(R (R Z4214 u87 87) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1712,(R Z5109 u86 86),Z1712,Z1712⟩,⟨Z2447,(R (R Z5822 u48 48) u112 112),Z2447,Z2447⟩⟩,⟨⟨(R u68 Z174 68),Z3531,Z6673,(R u68 Z174 68)⟩,⟨Z1182,Z4380,Z1182,Z1182⟩,⟨(R u53 Z1891 53),(R Z5312 u87 87),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2707,Z6056,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z422 65),Z3727,(R Z7307 u77 77),(R u65 Z422 65)⟩,⟨Z1395,(R (R (R Z4562 u48 48) u106 106) u112 112),Z1395,Z1395⟩,⟨Z2027,(R (R (R Z5481 u48 48) u91 91) u112 112),Z2027,Z2027⟩,⟨(R (R u120 Z2906 120) u128 128),Z6214,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u78 Z695 78),Z3884,Z7643,(R u78 Z695 78)⟩,⟨Z1555,(R (R Z4925 u15 15) u87 87),Z1555,Z1555⟩,⟨Z2235,(R (R Z5637 u48 48) u112 112),Z2235,Z2235⟩,⟨(R u121 Z3036 121),Z6380,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,Z6550,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4254 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R (R Z5156 u86 86) u106 106),Z1765,Z1765⟩,⟨Z2560,Z5862,Z2560,Z2560⟩⟩,⟨⟨Z238,Z3577,Z6803,Z238⟩,⟨(R u57 Z1250 57),Z4422,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1937,Z5350,Z1937,Z1937⟩,⟨(R u117 Z2737 117),Z6088,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z493,Z3778,Z7439,Z493⟩,⟨Z1439,Z4620,Z1439,Z1439⟩,⟨(R Z2078 u112 112),Z5513,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2929 57),(R Z6262 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z748,(R (R Z4084 u15 15) u106 106),Z7723,Z748⟩,⟨(R Z1603 u87 87),(R Z4971 u15 15),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5692 u48 48) u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3093,Z6422,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3422,Z6582,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z4292,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,(R (R (R Z5201 u48 48) u87 87) u112 112),Z1814,Z1814⟩,⟨Z2623,Z5984,Z2623,Z2623⟩⟩,⟨⟨(R Z330 u87 87),Z3633,Z6998,(R Z330 u87 87)⟩,⟨Z1313,Z4460,Z1313,Z1313⟩,⟨Z1965,(R (R Z5398 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2758 53),Z6136,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3803,Z7512,(R u4 Z551 4)⟩,⟨Z1474,(R (R Z4665 u48 48) u112 112),Z1474,Z1474⟩,⟨Z2143,(R (R Z5569 u48 48) u112 112),Z2143,Z2143⟩,⟨(R u121 Z2945 121),Z6308,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4138 u86 86),Z7778,(R (R Z784 u14 14) u48 48)⟩,⟨(R u64 Z1621 64),(R (R (R Z5005 u15 15) u48 48) u112 112),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2323,Z5738,Z2323,Z2323⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6460,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3477,Z6622,(R u4 Z158 4)⟩,⟨Z1093,(R (R (R Z4342 u48 48) u91 91) u112 112),Z1093,Z1093⟩,⟨(R u68 Z1851 68),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2681,Z6014,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z367 68),Z3690,Z7128,(R u68 Z367 68)⟩,⟨Z1339,Z4510,Z1339,Z1339⟩,⟨Z1985,(R Z5430 u91 91),Z1985,Z1985⟩,⟨(R u53 Z2820 53),Z6182,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3860,Z7584,(R u68 Z589 68)⟩,⟨Z1513,Z4700,Z1513,Z1513⟩,⟨Z2198,Z5600,Z2198,Z2198⟩,⟨(R u121 Z2979 121),Z6336,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z859,(R Z4172 u86 86),Z859,Z859⟩,⟨(R Z1654 u128 128),(R (R Z5059 u86 86) u87 87),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2401,(R Z5782 u106 106),Z2401,Z2401⟩,⟨Z3237,Z6496,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3331,Z6534,(R u1 Z16 1)⟩,⟨Z935,(R Z4222 u87 87),Z935,Z935⟩,⟨Z1726,(R (R Z5117 u86 86) u106 106),Z1726,Z1726⟩,⟨(R Z2451 u112 112),(R (R Z5840 u48 48) u112 112),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3539,Z6681,(R u1 Z181 1)⟩,⟨Z1193,(R (R Z4394 u48 48) u112 112),Z1193,Z1193⟩,⟨(R u117 Z1907 117),(R Z5322 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),Z6062,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z440,Z3733,(R Z7359 u77 77),Z440⟩,⟨Z1406,(R Z4568 u106 106),Z1406,Z1406⟩,⟨Z2034,(R (R (R Z5491 u48 48) u91 91) u112 112),Z2034,Z2034⟩,⟨(R (R u120 Z2910 120) u128 128),Z6222,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z3890,Z7688,(R u78 (R Z699 u77 77) 78)⟩,⟨Z1562,(R (R Z4934 u15 15) u87 87),Z1562,Z1562⟩,⟨Z2239,Z5646,Z2239,Z2239⟩,⟨(R u64 Z3057 64),Z6392,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,Z6557,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4262,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,(R Z5171 u86 86),Z1787,Z1787⟩,⟨Z2585,Z5914,Z2585,Z2585⟩⟩,⟨⟨Z251,Z3585,Z6834,Z251⟩,⟨(R u121 Z1271 121),(R Z4430 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1948,(R (R Z5366 u48 48) u112 112),Z1948,Z1948⟩,⟨(R u117 Z2741 117),Z6102,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3784,Z7449,(R Z518 u15 15)⟩,⟨(R Z1444 u91 91),Z4632,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u57 Z2093 57),Z5520,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2933 121),(R Z6276 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z752 u77 77),(R Z4102 u15 15),Z7737,(R Z752 u77 77)⟩,⟨Z1609,(R Z4979 u15 15),Z1609,Z1609⟩,⟨(R Z2293 u112 112),Z5706,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3100 u128 128),Z6430,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3428,Z6590,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),Z4308,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R (R Z5209 u87 87) u91 91),Z1818,Z1818⟩,⟨Z2645,Z5989,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z339 4),Z3641,Z7018,(R u4 Z339 4)⟩,⟨Z1319,Z4468,Z1319,Z1319⟩,⟨Z1970,Z5403,Z1970,Z1970⟩,⟨(R u53 Z2762 53),Z6144,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3809,Z7523,(R u4 Z560 4)⟩,⟨(R Z1496 u77 77),(R (R Z4669 u48 48) u112 112),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2151,Z5575,Z2151,Z2151⟩,⟨(R u57 Z2949 57),Z6314,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z790,(R Z4146 u86 86),Z7784,Z790⟩,⟨(R u64 Z1625 64),(R (R Z5019 u15 15) u106 106),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2346 u77 77),(R Z5755 u106 106),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u64 Z3172 64),Z6468,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3491,Z6636,(R u68 Z162 68)⟩,⟨Z1101,(R Z4348 u91 91),Z1101,Z1101⟩,⟨(R u68 Z1859 68),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2692 u56 56),Z6022,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z377 68),Z3696,Z7205,(R u68 Z377 68)⟩,⟨Z1346,Z4520,Z1346,Z1346⟩,⟨Z2003,(R Z5441 u91 91),Z2003,Z2003⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6190,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z618,Z3868,Z7590,Z618⟩,⟨(R u78 Z1529 78),Z4708,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2215,(R (R (R Z5610 u48 48) u106 106) u112 112),Z2215,Z2215⟩,⟨(R u57 Z3001 57),Z6350,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z877,(R Z4186 u86 86),Z877,Z877⟩,⟨(R Z1658 u128 128),(R Z5074 u86 86),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2418,Z5794,Z2418,Z2418⟩,⟨(R Z3259 u128 128),Z6502,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,Z6540,(R u65 Z22 65)⟩,⟨Z942,(R Z4232 u87 87),Z942,Z942⟩,⟨Z1736,(R Z5126 u86 86),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5845 u48 48) u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z193 1),Z3548,Z6692,(R u1 Z193 1)⟩,⟨(R Z1208 u56 56),Z4400,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u117 Z1914 117),(R Z5330 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z6072,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3739,Z7402,(R Z462 u14 14)⟩,⟨Z1418,(R Z4582 u106 106),Z1418,Z1418⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5496 u91 91),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2918 57),(R Z6236 u77 77),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),Z3963,Z7694,(R u78 (R Z703 u77 77) 78)⟩,⟨Z1571,(R Z4950 u15 15),Z1571,Z1571⟩,⟨Z2245,(R Z5663 u106 106),Z2245,Z2245⟩,⟨(R u64 Z3070 64),Z6406,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3386,Z6564,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z4275 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1791,(R (R (R Z5176 u48 48) u86 86) u112 112),Z1791,Z1791⟩,⟨Z2605,Z5958,Z2605,Z2605⟩⟩,⟨⟨Z281,Z3593,Z6854,Z281⟩,⟨Z1288,(R (R Z4441 u48 48) u112 112),Z1288,Z1288⟩,⟨Z1952,(R (R (R Z5375 u48 48) u106 106) u112 112),Z1952,Z1952⟩,⟨(R u117 Z2745 117),Z6118,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z532,Z3792,Z7458,Z532⟩,⟨Z1450,(R (R Z4650 u48 48) u112 112),Z1450,Z1450⟩,⟨(R u121 Z2125 121),(R (R Z5535 u48 48) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z6294,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z756,(R Z4120 u15 15),Z7756,Z756⟩,⟨(R u64 Z1613 64),(R Z4989 u15 15),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2299,Z5723,Z2299,Z2299⟩,⟨(R Z3104 u128 128),Z6438,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3445,Z6606,(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),(R Z4316 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),(R (R Z5217 u87 87) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,Z5998,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),Z3647,Z7073,(R u4 Z346 4)⟩,⟨Z1326,(R (R Z4486 u48 48) u112 112),Z1326,Z1326⟩,⟨Z1974,Z5410,Z1974,Z1974⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6154,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z566 4),Z3835,Z7531,(R u4 Z566 4)⟩,⟨Z1500,Z4674,Z1500,Z1500⟩,⟨Z2159,Z5586,Z2159,Z2159⟩,⟨(R u57 Z2953 57),Z6322,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4160 u86 86),Z7799,(R u1 Z814 1)⟩,⟨Z1635,(R (R (R Z5037 u15 15) u48 48) u112 112),Z1635,Z1635⟩,⟨Z2354,(R (R (R Z5768 u48 48) u106 106) u112 112),Z2354,Z2354⟩,⟨(R Z3205 u128 128),Z6476,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3500,Z6646,(R u68 Z166 68)⟩,⟨Z1135,(R Z4360 u91 91),Z1135,Z1135⟩,⟨(R u68 Z1864 68),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2698 120),Z6036,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3713,Z7242,(R u1 Z389 1)⟩,⟨Z1353,(R (R Z4528 u48 48) u112 112),Z1353,Z1353⟩,⟨Z2009,(R Z5453 u91 91),Z2009,Z2009⟩,⟨(R u117 Z2846 117),Z6196,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3876,Z7598,(R (R Z622 u14 14) u15 15)⟩,⟨(R u78 Z1536 78),Z4728,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2220,Z5617,Z2220,Z2220⟩,⟨(R u57 Z3011 57),Z6364,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z888,(R (R Z4194 u87 87) u91 91),Z888,Z888⟩,⟨Z1680,(R Z5083 u86 86),Z1680,Z1680⟩,⟨Z2439,(R (R Z5800 u48 48) u112 112),Z2439,Z2439⟩,⟨(R u64 Z3265 64),Z6510,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R (R Z3290 u48 48) u56 56) 64),Z6518,(R u1 Z8 1)⟩,⟨(R Z913 u86 86),(R Z4206 u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u65 Z1700 65),(R (R Z5101 u86 86) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,(R (R Z5818 u48 48) u112 112),Z2444,Z2444⟩⟩,⟨⟨(R u68 Z171 68),Z3527,Z6662,(R u68 Z171 68)⟩,⟨Z1153,Z4370,Z1153,Z1153⟩,⟨(R u53 Z1879 53),(R Z5302 u87 87),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2704 120),Z6050,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z405 1),Z3722,Z7259,(R u1 Z405 1)⟩,⟨Z1364,(R Z4558 u106 106),Z1364,Z1364⟩,⟨Z2024,(R (R (R Z5474 u48 48) u91 91) u112 112),Z2024,Z2024⟩,⟨(R u120 Z2898 120),Z6208,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u78 Z692 78),Z3881,Z7627,(R u78 Z692 78)⟩,⟨(R Z1548 u86 86),(R (R Z4913 u15 15) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2230,(R (R Z5633 u48 48) u112 112),Z2230,Z2230⟩,⟨(R u121 Z3026 121),Z6374,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,Z6546,(R u65 Z27 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4248 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z1762 u106 106),(R Z5146 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5854,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3570,Z6740,(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),Z4416,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1931,(R Z5342 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2732 53),Z6082,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3763,Z7431,(R u78 Z472 78)⟩,⟨Z1435,Z4604,Z1435,Z1435⟩,⟨(R u120 Z2066 120),Z5509,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2926 57),(R Z6253 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z739,(R (R Z4062 u15 15) u91 91),Z7701,Z739⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z4960 u15 15) u91 91),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R Z2268 u48 48),(R (R Z5688 u48 48) u112 112),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3087,Z6414,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3417,Z6578,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4287 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,(R Z5190 u86 86),Z1805,Z1805⟩,⟨Z2610,Z5974,Z2610,Z2610⟩⟩,⟨⟨Z316,Z3620,Z6987,Z316⟩,⟨Z1309,Z4448,Z1309,Z1309⟩,⟨Z1962,Z5395,Z1962,Z1962⟩,⟨(R u117 Z2751 117),Z6130,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3799,Z7493,(R Z545 u91 91)⟩,⟨Z1471,(R (R Z4656 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2138,Z5564,Z2138,Z2138⟩,⟨(R u121 Z2942 121),Z6304,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),(R (R Z4130 u86 86) u91 91),Z7771,(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1618,(R Z4997 u15 15),Z1618,Z1618⟩,⟨Z2319,(R (R Z5735 u48 48) u112 112),Z2319,Z2319⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6454,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3472,Z6616,(R u4 Z155 4)⟩,⟨Z1087,(R (R Z4330 u91 91) u106 106),Z1087,Z1087⟩,⟨(R u4 Z1837 4),(R Z5233 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z6008,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z361 68),Z3677,Z7098,(R u68 Z361 68)⟩,⟨Z1336,Z4506,Z1336,Z1336⟩,⟨Z1982,(R Z5422 u91 91),Z1982,Z1982⟩,⟨(R u53 Z2817 53),Z6174,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3854,Z7579,(R u68 Z583 68)⟩,⟨Z1507,Z4690,Z1507,Z1507⟩,⟨Z2194,Z5597,Z2194,Z2194⟩,⟨(R u121 Z2974 121),Z6332,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4166 u86 86),Z7849,(R u65 Z849 65)⟩,⟨Z1646,(R Z5045 u15 15),Z1646,Z1646⟩,⟨(R u78 Z2384 78),(R Z5776 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3211,Z6486,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3323,Z6524,(R u1 Z13 1)⟩,⟨Z917,(R (R Z4216 u87 87) u106 106),Z917,Z917⟩,⟨Z1718,(R Z5113 u86 86),Z1718,Z1718⟩,⟨(R Z2448 u112 112),Z5823,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z175,Z3534,Z6674,Z175⟩,⟨Z1183,(R Z4382 u106 106),Z1183,Z1183⟩,⟨(R u117 Z1900 117),(R (R Z5317 u91 91) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2709 120),Z6058,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3729,(R Z7348 u77 77),(R u65 Z427 65)⟩,⟨Z1396,(R (R (R Z4563 u48 48) u106 106) u112 112),Z1396,Z1396⟩,⟨Z2028,(R Z5483 u91 91),Z2028,Z2028⟩,⟨(R (R u120 Z2907 120) u128 128),Z6216,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u78 Z696 78),Z3885,Z7647,(R u78 Z696 78)⟩,⟨Z1557,(R (R (R Z4927 u15 15) u87 87) u106 106),Z1557,Z1557⟩,⟨Z2236,Z5641,Z2236,Z2236⟩,⟨(R u121 Z3037 121),Z6382,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,Z6552,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z4256 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1770,(R (R (R Z5158 u48 48) u86 86) u112 112),Z1770,Z1770⟩,⟨Z2576,Z5867,Z2576,Z2576⟩⟩,⟨⟨Z244,Z3579,Z6808,Z244⟩,⟨(R u57 Z1251 57),Z4424,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1939,Z5351,Z1939,Z1939⟩,⟨(R u117 Z2738 117),Z6090,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3780,Z7440,(R Z514 u15 15)⟩,⟨(R Z1441 u91 91),(R (R Z4624 u48 48) u112 112),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2083,(R (R Z5514 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R Z6266 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z749,(R (R (R Z4096 u15 15) u48 48) u112 112),Z7733,Z749⟩,⟨(R (R Z1604 u87 87) u91 91),(R (R (R Z4972 u15 15) u48 48) u112 112),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R (R Z2290 u106 106) u112 112),Z5696,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3094,Z6424,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3424,Z6584,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z4294,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,(R Z5202 u87 87),Z1815,Z1815⟩,⟨Z2634,Z5985,Z2634,Z2634⟩⟩,⟨⟨(R Z332 u87 87),Z3635,Z7006,(R Z332 u87 87)⟩,⟨Z1315,Z4462,Z1315,Z1315⟩,⟨Z1966,(R (R Z5400 u48 48) u112 112),Z1966,Z1966⟩,⟨(R u53 Z2759 53),Z6138,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3805,Z7513,(R u4 Z554 4)⟩,⟨Z1475,(R (R Z4666 u48 48) u112 112),Z1475,Z1475⟩,⟨Z2145,(R (R Z5570 u48 48) u112 112),Z2145,Z2145⟩,⟨Z2946,Z6309,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z785 78),(R Z4140 u86 86),Z7779,(R u78 Z785 78)⟩,⟨(R u64 Z1622 64),(R (R Z5013 u15 15) u106 106),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2342,Z5752,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6462,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3481,Z6630,(R u68 Z159 68)⟩,⟨Z1097,(R (R (R Z4343 u48 48) u91 91) u112 112),Z1097,Z1097⟩,⟨(R u68 Z1853 68),(R Z5245 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2689 u56 56),Z6016,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z371 68),Z3691,Z7142,(R u68 Z371 68)⟩,⟨Z1340,Z4511,Z1340,Z1340⟩,⟨Z1986,(R (R Z5433 u91 91) u106 106),Z1986,Z1986⟩,⟨(R u53 Z2821 53),Z6184,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3861,Z7586,(R u68 Z590 68)⟩,⟨Z1515,Z4702,Z1515,Z1515⟩,⟨Z2207,(R (R Z5601 u48 48) u112 112),Z2207,Z2207⟩,⟨(R u121 Z2981 121),Z6338,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z864,(R Z4178 u86 86),Z864,Z864⟩,⟨(R Z1655 u128 128),(R (R (R (R Z5066 u48 48) u86 86) u87 87) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2412,(R Z5787 u106 106),Z2412,Z2412⟩,⟨Z3256,Z6497,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,Z6536,(R u1 Z18 1)⟩,⟨Z938,(R (R (R Z4226 u48 48) u87 87) u112 112),Z938,Z938⟩,⟨Z1729,(R (R (R Z5120 u48 48) u86 86) u112 112),Z1729,Z1729⟩,⟨(R Z2452 u112 112),(R (R Z5841 u48 48) u112 112),(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u1 Z182 1),Z3540,Z6682,(R u1 Z182 1)⟩,⟨Z1196,(R (R Z4395 u48 48) u112 112),Z1196,Z1196⟩,⟨(R u117 Z1909 117),(R Z5325 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2723 53),Z6064,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z450,Z3735,(R Z7365 u77 77),Z450⟩,⟨Z1407,(R Z4570 u106 106),Z1407,Z1407⟩,⟨(R (R Z2051 u48 48) u56 56),(R (R (R Z5492 u48 48) u91 91) u112 112),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R (R u120 Z2911 120) u128 128),Z6224,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),Z3891,Z7689,(R u78 (R Z700 u77 77) 78)⟩,⟨Z1564,(R (R Z4942 u15 15) u106 106),Z1564,Z1564⟩,⟨Z2240,Z5652,Z2240,Z2240⟩,⟨Z3061,Z6394,Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z6558,Z35⟩,⟨(R u4 Z986 4),Z4264,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1788,(R (R (R Z5172 u48 48) u86 86) u112 112),Z1788,Z1788⟩,⟨Z2598,Z5939,Z2598,Z2598⟩⟩,⟨⟨(R u78 Z263 78),Z3586,Z6845,(R u78 Z263 78)⟩,⟨(R u121 Z1279 121),(R Z4432 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1949,Z5371,Z1949,Z1949⟩,⟨(R u117 Z2742 117),Z6110,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z520,Z3786,Z7450,Z520⟩,⟨(R Z1445 u91 91),Z4644,(R Z1445 u91 91),(R Z1445 u91 91)⟩,⟨(R u57 Z2095 57),(R (R Z5525 u48 48) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),(R Z6278 u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z753 u77 77),(R Z4112 u15 15),Z7739,(R Z753 u77 77)⟩,⟨(R u64 Z1610 64),(R (R Z4981 u15 15) u106 106),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R (R Z2294 u106 106) u112 112),Z5707,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3101 u128 128),Z6432,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3430,Z6594,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1030 53),Z4310,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1822 4),(R (R Z5210 u87 87) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,Z5990,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z340 4),Z3642,Z7020,(R u4 Z340 4)⟩,⟨Z1320,(R Z4474 u106 106),Z1320,Z1320⟩,⟨Z1971,Z5406,Z1971,Z1971⟩,⟨(R u53 Z2763 53),Z6146,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3823,Z7525,(R u4 Z561 4)⟩,⟨(R Z1497 u77 77),(R (R Z4670 u48 48) u112 112),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2154,Z5576,Z2154,Z2154⟩,⟨(R u57 Z2950 57),Z6316,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z796 78),(R (R Z4150 u86 86) u106 106),Z7787,(R u78 Z796 78)⟩,⟨(R u64 Z1626 64),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2347 u77 77),(R Z5756 u106 106),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u64 Z3173 64),Z6470,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3493,Z6638,(R u68 Z163 68)⟩,⟨Z1102,(R Z4350 u91 91),Z1102,Z1102⟩,⟨(R u68 Z1860 68),(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2693 120),Z6030,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3707,Z7218,(R u68 Z378 68)⟩,⟨Z1347,Z4524,Z1347,Z1347⟩,⟨Z2004,(R Z5442 u91 91),Z2004,Z2004⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6192,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z619,Z3873,Z7594,Z619⟩,⟨Z1530,Z4722,Z1530,Z1530⟩,⟨Z2216,(R Z5611 u106 106),Z2216,Z2216⟩,⟨(R u57 Z3002 57),Z6358,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z882,(R Z4188 u86 86),Z882,Z882⟩,⟨Z1659,(R Z5075 u86 86),Z1659,Z1659⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z5796 u48 48) u112 112),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R Z3260 u128 128),Z6504,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,Z6541,(R u65 Z23 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4236 u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1744,(R (R Z5128 u86 86) u106 106),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5846 u48 48) u112 112),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3550,Z6694,(R u65 Z202 65)⟩,⟨(R u120 Z1226 120),Z4402,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u117 Z1917 117),(R (R Z5333 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2727 53),Z6074,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z464,Z3741,Z7407,Z464⟩,⟨Z1419,(R Z4586 u106 106),Z1419,Z1419⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5500 u91 91),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2919 57),(R Z6238 u77 77),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4054 u15 15) u87 87),Z7697,(R u78 Z704 78)⟩,⟨Z1582,(R (R Z4952 u15 15) u91 91),Z1582,Z1582⟩,⟨Z2256,(R (R (R Z5665 u48 48) u106 106) u112 112),Z2256,Z2256⟩,⟨(R u64 Z3071 64),Z6408,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3388,Z6569,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R Z4276 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1792,(R (R (R Z5177 u48 48) u86 86) u112 112),Z1792,Z1792⟩,⟨Z2606,Z5962,Z2606,Z2606⟩⟩,⟨⟨(R Z302 u15 15),Z3594,Z6904,(R Z302 u15 15)⟩,⟨Z1299,(R (R Z4442 u48 48) u112 112),Z1299,Z1299⟩,⟨Z1954,(R Z5376 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z6122,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3793,Z7483,(R Z540 u91 91)⟩,⟨Z1453,(R (R Z4651 u48 48) u112 112),Z1453,Z1453⟩,⟨(R u121 Z2126 121),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),Z6296,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z757 u77 77),(R (R Z4122 u86 86) u87 87),Z7759,(R Z757 u77 77)⟩,⟨Z1614,(R Z4991 u15 15),Z1614,Z1614⟩,⟨Z2308,(R (R Z5725 u48 48) u112 112),Z2308,Z2308⟩,⟨Z3105,Z6442,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3446,Z6608,(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),(R Z4318 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),(R (R Z5220 u87 87) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,Z6000,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z347 4),Z3649,Z7078,(R u4 Z347 4)⟩,⟨Z1328,(R (R Z4487 u48 48) u112 112),Z1328,Z1328⟩,⟨Z1975,Z5411,Z1975,Z1975⟩,⟨(R u117 Z2784 117),Z6158,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3837,Z7536,(R u68 Z574 68)⟩,⟨Z1501,Z4676,Z1501,Z1501⟩,⟨Z2161,(R Z5588 u106 106),Z2161,Z2161⟩,⟨(R u57 Z2954 57),Z6324,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z833,(R (R (R Z4161 u48 48) u86 86) u112 112),Z7812,Z833⟩,⟨Z1637,(R (R (R Z5039 u15 15) u48 48) u112 112),Z1637,Z1637⟩,⟨Z2356,(R (R (R Z5769 u48 48) u106 106) u112 112),Z2356,Z2356⟩,⟨(R Z3206 u128 128),Z6478,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3501,Z6654,(R u68 Z167 68)⟩,⟨Z1137,(R Z4362 u91 91),Z1137,Z1137⟩,⟨Z1865,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1865,Z1865⟩,⟨(R u120 Z2699 120),(R Z6038 u77 77),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3716,Z7243,(R u1 Z392 1)⟩,⟨Z1355,Z4536,Z1355,Z1355⟩,⟨Z2010,(R (R (R Z5457 u48 48) u91 91) u112 112),Z2010,Z2010⟩,⟨(R u120 Z2891 120),Z6198,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3877,Z7599,(R (R Z623 u14 14) u15 15)⟩,⟨(R u78 Z1538 78),Z4730,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2221,(R (R Z5618 u48 48) u112 112),Z2221,Z2221⟩,⟨(R u57 Z3012 57),Z6366,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z894,(R Z4198 u87 87),Z894,Z894⟩,⟨(R u65 Z1689 65),(R Z5087 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2440,(R (R Z5801 u48 48) u112 112),Z2440,Z2440⟩,⟨(R u64 Z3268 64),Z6512,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z6519,(R u1 Z9 1)⟩,⟨Z914,(R Z4208 u87 87),Z914,Z914⟩,⟨(R u65 Z1703 65),(R Z5102 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2445,(R (R Z5820 u48 48) u112 112),Z2445,Z2445⟩⟩,⟨⟨(R u68 Z172 68),Z3528,Z6664,(R u68 Z172 68)⟩,⟨Z1154,Z4372,Z1154,Z1154⟩,⟨(R u53 Z1885 53),(R Z5305 u87 87),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2705 120),Z6052,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3725,Z7261,(R u65 Z415 65)⟩,⟨Z1367,(R Z4560 u106 106),Z1367,Z1367⟩,⟨Z2025,(R Z5476 u91 91),Z2025,Z2025⟩,⟨(R u120 Z2901 120),Z6210,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u78 Z693 78),Z3882,Z7633,(R u78 Z693 78)⟩,⟨Z1553,(R (R (R (R Z4914 u15 15) u48 48) u86 86) u112 112),Z1553,Z1553⟩,⟨Z2233,(R (R Z5635 u48 48) u112 112),Z2233,Z2233⟩,⟨(R u121 Z3027 121),Z6376,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,Z6548,(R u65 Z28 65)⟩,⟨Z970,(R Z4250 u87 87),Z970,Z970⟩,⟨(R Z1763 u106 106),(R (R Z5148 u86 86) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5855,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z225 u77 77),Z3574,Z6796,(R Z225 u77 77)⟩,⟨(R u57 Z1242 57),Z4418,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1933,Z5344,Z1933,Z1933⟩,⟨(R u53 Z2735 53),Z6084,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3775,Z7434,(R u78 Z478 78)⟩,⟨Z1436,Z4609,Z1436,Z1436⟩,⟨(R u120 Z2068 120),Z5510,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2927 57),(R Z6254 u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z740,(R (R Z4064 u15 15) u91 91),Z7703,Z740⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z4967 u15 15),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨Z2276,(R (R Z5690 u48 48) u112 112),Z2276,Z2276⟩,⟨Z3088,Z6416,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3418,Z6580,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4288 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,(R Z5191 u86 86),Z1808,Z1808⟩,⟨Z2611,Z5978,Z2611,Z2611⟩⟩,⟨⟨(R Z328 u87 87),Z3629,Z6995,(R Z328 u87 87)⟩,⟨Z1310,Z4450,Z1310,Z1310⟩,⟨Z1963,Z5396,Z1963,Z1963⟩,⟨(R u117 Z2752 117),Z6132,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z546,Z3800,Z7499,Z546⟩,⟨Z1472,(R (R Z4662 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2140,(R (R Z5566 u48 48) u112 112),Z2140,Z2140⟩,⟨(R u121 Z2943 121),Z6305,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R Z4134 u86 86),Z7772,(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨(R u64 Z1619 64),(R Z5000 u15 15),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2320,(R (R Z5736 u48 48) u112 112),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6456,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3473,Z6618,(R u4 Z156 4)⟩,⟨Z1088,(R Z4336 u91 91),Z1088,Z1088⟩,⟨(R u4 Z1838 4),(R Z5234 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2669,Z6010,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z365 68),Z3682,Z7123,(R u68 Z365 68)⟩,⟨Z1337,Z4508,Z1337,Z1337⟩,⟨Z1983,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1983,Z1983⟩,⟨(R u53 Z2818 53),Z6176,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3858,Z7580,(R u68 Z586 68)⟩,⟨Z1509,Z4692,Z1509,Z1509⟩,⟨Z2195,(R Z5598 u106 106),Z2195,Z2195⟩,⟨(R u121 Z2976 121),Z6333,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4168 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1649,(R Z5046 u15 15),Z1649,Z1649⟩,⟨(R u78 Z2394 78),(R Z5778 u106 106),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u64 Z3221 64),Z6493,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3325,Z6526,(R u1 Z14 1)⟩,⟨Z922,(R Z4218 u87 87),Z922,Z922⟩,⟨Z1720,(R Z5114 u86 86),Z1720,Z1720⟩,⟨(R Z2449 u112 112),Z5837,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3536,Z6676,(R u1 Z176 1)⟩,⟨Z1184,Z4388,Z1184,Z1184⟩,⟨(R u117 Z1903 117),(R Z5319 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2710 120),Z6060,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3730,(R Z7353 u77 77),(R u65 Z428 65)⟩,⟨Z1398,(R (R (R Z4564 u48 48) u106 106) u112 112),Z1398,Z1398⟩,⟨Z2029,(R (R (R Z5488 u48 48) u91 91) u112 112),Z2029,Z2029⟩,⟨(R u120 Z2908 120),Z6218,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u78 Z697 78),Z3886,Z7648,(R u78 Z697 78)⟩,⟨Z1558,(R (R Z4929 u15 15) u87 87),Z1558,Z1558⟩,⟨Z2237,Z5642,Z2237,Z2237⟩,⟨(R u121 Z3039 121),Z6386,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,Z6553,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4258,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1773,(R (R (R Z5165 u48 48) u86 86) u112 112),Z1773,Z1773⟩,⟨Z2581,Z5868,Z2581,Z2581⟩⟩,⟨⟨(R Z249 u14 14),Z3582,Z6809,(R Z249 u14 14)⟩,⟨(R u121 Z1268 121),Z4426,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1942,(R (R Z5356 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u117 Z2739 117),Z6092,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3782,Z7441,(R Z515 u15 15)⟩,⟨(R Z1442 u91 91),Z4626,(R Z1442 u91 91),(R Z1442 u91 91)⟩,⟨(R u57 Z2086 57),Z5515,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),(R Z6270 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z750,(R Z4098 u15 15),Z7735,Z750⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z4976 u15 15),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R (R Z2291 u106 106) u112 112),Z5700,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3098,Z6426,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3425,Z6585,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z4296,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,(R Z5207 u87 87),Z1816,Z1816⟩,⟨Z2635,Z5986,Z2635,Z2635⟩⟩,⟨⟨Z334,Z3637,Z7009,Z334⟩,⟨Z1316,Z4464,Z1316,Z1316⟩,⟨Z1968,(R (R Z5401 u48 48) u112 112),Z1968,Z1968⟩,⟨(R u53 Z2760 53),Z6140,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3806,Z7515,(R u4 Z555 4)⟩,⟨Z1484,(R (R Z4667 u48 48) u112 112),Z1484,Z1484⟩,⟨Z2147,(R (R Z5571 u48 48) u112 112),Z2147,Z2147⟩,⟨(R u57 Z2947 57),Z6310,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4142 u86 86),Z7782,(R u78 Z786 78)⟩,⟨Z1623,(R (R (R (R Z5014 u15 15) u48 48) u106 106) u112 112),Z1623,Z1623⟩,⟨(R Z2344 u77 77),(R Z5753 u106 106),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3158,Z6464,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3488,Z6632,(R u68 Z160 68)⟩,⟨Z1098,(R (R (R Z4344 u48 48) u91 91) u112 112),Z1098,Z1098⟩,⟨(R u68 Z1854 68),(R Z5246 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,Z6018,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z372 68),Z3692,Z7193,(R u68 Z372 68)⟩,⟨Z1342,Z4512,Z1342,Z1342⟩,⟨Z1990,(R Z5434 u91 91),Z1990,Z1990⟩,⟨(R u53 Z2822 53),Z6186,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3864,Z7588,(R u68 Z592 68)⟩,⟨Z1518,Z4704,Z1518,Z1518⟩,⟨Z2210,(R Z5608 u106 106),Z2210,Z2210⟩,⟨Z2999,Z6340,Z2999,Z2999⟩⟩,⟨⟨Z869,(R Z4182 u86 86),Z869,Z869⟩,⟨(R Z1656 u128 128),(R (R Z5071 u86 86) u87 87),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2413,(R Z5788 u106 106),Z2413,Z2413⟩,⟨Z3257,Z6498,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3335,Z6537,(R u65 Z20 65)⟩,⟨Z940,(R (R (R Z4228 u48 48) u87 87) u112 112),Z940,Z940⟩,⟨Z1734,(R Z5121 u86 86),Z1734,Z1734⟩,⟨Z2453,(R (R Z5842 u48 48) u112 112),Z2453,Z2453⟩⟩,⟨⟨(R u1 Z186 1),Z3543,Z6689,(R u1 Z186 1)⟩,⟨(R Z1205 u56 56),(R (R Z4396 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u117 Z1911 117),(R Z5326 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2724 53),Z6068,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z456,Z3737,(R Z7366 u77 77),Z456⟩,⟨Z1410,(R Z4572 u106 106),Z1410,Z1410⟩,⟨(R Z2052 u48 48),(R (R (R Z5493 u48 48) u91 91) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2916 57),Z6226,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),Z3927,Z7692,(R u78 (R Z701 u77 77) 78)⟩,⟨Z1566,(R Z4944 u15 15),Z1566,Z1566⟩,⟨Z2241,(R (R Z5656 u48 48) u112 112),Z2241,Z2241⟩,⟨(R u64 Z3065 64),Z6402,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3384,Z6561,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z4266,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,(R (R (R Z5173 u48 48) u86 86) u112 112),Z1789,Z1789⟩,⟨Z2601,Z5954,Z2601,Z2601⟩⟩,⟨⟨(R u78 Z269 78),Z3589,Z6852,(R u78 Z269 78)⟩,⟨(R u121 Z1280 121),Z4436,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1950,Z5372,Z1950,Z1950⟩,⟨(R u117 Z2743 117),Z6112,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z523,Z3787,Z7456,Z523⟩,⟨Z1446,Z4648,Z1446,Z1446⟩,⟨(R u121 Z2121 121),Z5530,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),(R Z6282 u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z754 u77 77),(R Z4116 u15 15),Z7750,(R Z754 u77 77)⟩,⟨Z1611,(R Z4983 u15 15),Z1611,Z1611⟩,⟨Z2295,(R (R (R Z5710 u48 48) u106 106) u112 112),Z2295,Z2295⟩,⟨Z3102,Z6434,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3441,Z6602,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z4312,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),(R (R (R Z5212 u87 87) u91 91) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,Z5994,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z341 4),Z3644,Z7023,(R u4 Z341 4)⟩,⟨Z1322,(R Z4476 u106 106),Z1322,Z1322⟩,⟨Z1972,Z5407,Z1972,Z1972⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6148,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),Z3830,Z7527,(R u4 Z563 4)⟩,⟨(R Z1498 u77 77),(R (R Z4671 u48 48) u112 112),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2157,Z5579,Z2157,Z2157⟩,⟨(R u57 Z2951 57),Z6318,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z798 78),(R Z4154 u86 86),Z7788,(R u78 Z798 78)⟩,⟨Z1633,(R (R (R Z5029 u15 15) u48 48) u112 112),Z1633,Z1633⟩,⟨Z2348,(R (R (R Z5761 u48 48) u106 106) u112 112),Z2348,Z2348⟩,⟨(R u64 Z3174 64),Z6473,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3495,Z6642,(R u68 Z164 68)⟩,⟨Z1132,(R Z4352 u91 91),Z1132,Z1132⟩,⟨(R u68 Z1862 68),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2694,Z6032,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z379 68),Z3710,Z7221,(R u68 Z379 68)⟩,⟨Z1348,(R (R Z4525 u48 48) u112 112),Z1348,Z1348⟩,⟨Z2005,(R (R (R Z5447 u48 48) u91 91) u112 112),Z2005,Z2005⟩,⟨(R u117 Z2843 117),Z6193,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3874,Z7595,(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),Z4724,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2217,(R Z5612 u106 106),Z2217,Z2217⟩,⟨(R u57 Z3003 57),Z6361,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z885,(R Z4190 u87 87),Z885,Z885⟩,⟨(R u1 Z1663 1),(R (R (R Z5081 u48 48) u86 86) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z5797 u48 48) u112 112),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R Z3261 u128 128),Z6506,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z6542,(R u65 Z24 65)⟩,⟨(R Z966 u87 87),(R Z4242 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1750,(R (R (R Z5131 u48 48) u86 86) u112 112),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5850 u48 48) u112 112),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3563,Z6702,(R u65 Z207 65)⟩,⟨(R u120 Z1228 120),Z4404,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1919,Z5334,Z1919,Z1919⟩,⟨(R u53 Z2728 53),Z6076,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3753,Z7414,(R Z465 u14 14)⟩,⟨Z1420,(R Z4588 u106 106),Z1420,Z1420⟩,⟨(R u120 Z2059 120),(R Z5501 u91 91),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2920 57),(R Z6242 u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z736,(R (R Z4056 u15 15) u87 87),Z7698,Z736⟩,⟨Z1583,(R (R Z4954 u15 15) u91 91),Z1583,Z1583⟩,⟨(R Z2264 u48 48),(R (R Z5673 u48 48) u112 112),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3072,Z6409,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3390,Z6570,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4280,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,(R Z5182 u86 86),Z1799,Z1799⟩,⟨Z2607,(R Z5966 u77 77),Z2607,Z2607⟩⟩,⟨⟨(R Z303 u15 15),Z3595,Z6949,(R Z303 u15 15)⟩,⟨Z1300,(R (R Z4443 u48 48) u112 112),Z1300,Z1300⟩,⟨Z1957,(R Z5380 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2748 117),Z6125,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z541,Z3794,Z7490,Z541⟩,⟨Z1464,(R (R Z4652 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u121 Z2128 121),(R Z5548 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),Z6298,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z758,(R (R Z4124 u86 86) u87 87),Z7760,Z758⟩,⟨(R u64 Z1615 64),(R (R Z4992 u15 15) u106 106),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2313,Z5730,Z2313,Z2313⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6450,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3469,Z6610,(R u4 Z152 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4320 u91 91),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u4 Z1833 4),(R (R Z5221 u87 87) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,Z6002,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z351 4),Z3651,Z7085,(R u4 Z351 4)⟩,⟨Z1329,(R (R Z4488 u48 48) u112 112),Z1329,Z1329⟩,⟨Z1976,Z5416,Z1976,Z1976⟩,⟨(R u117 Z2785 117),Z6160,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3839,Z7542,(R u68 Z577 68)⟩,⟨Z1502,Z4682,Z1502,Z1502⟩,⟨Z2162,(R (R Z5591 u48 48) u112 112),Z2162,Z2162⟩,⟨(R u57 Z2955 57),Z6326,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4162 u48 48) u86 86) u112 112),Z7819,(R u65 Z840 65)⟩,⟨Z1638,(R (R (R Z5040 u15 15) u48 48) u112 112),Z1638,Z1638⟩,⟨Z2365,(R (R (R Z5771 u48 48) u106 106) u112 112),Z2365,Z2365⟩,⟨(R Z3207 u128 128),Z6480,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3503,Z6656,(R u68 Z168 68)⟩,⟨Z1139,(R Z4364 u91 91),Z1139,Z1139⟩,⟨Z1871,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1871,Z1871⟩,⟨Z2700,Z6042,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z395 1),Z3718,Z7244,(R u1 Z395 1)⟩,⟨Z1358,Z4548,Z1358,Z1358⟩,⟨Z2012,(R (R Z5465 u91 91) u106 106),Z2012,Z2012⟩,⟨(R u120 Z2892 120),Z6200,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u78 Z689 78),Z3878,Z7600,(R u78 Z689 78)⟩,⟨Z1539,Z4732,Z1539,Z1539⟩,⟨Z2222,(R (R Z5625 u48 48) u112 112),Z2222,Z2222⟩,⟨(R u57 Z3013 57),Z6368,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z899,(R Z4200 u87 87),Z899,Z899⟩,⟨(R u65 Z1692 65),(R (R Z5088 u86 86) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,Z5802,Z2441,Z2441⟩,⟨(R u64 Z3271 64),Z6513,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3319,Z6520,(R u1 Z11 1)⟩,⟨(R Z915 u86 86),(R Z4212 u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1706,(R (R (R Z5108 u48 48) u86 86) u112 112),Z1706,Z1706⟩,⟨Z2446,(R (R Z5821 u48 48) u112 112),Z2446,Z2446⟩⟩,⟨⟨(R u68 Z173 68),Z3530,Z6666,(R u68 Z173 68)⟩,⟨Z1155,Z4374,Z1155,Z1155⟩,⟨(R u53 Z1888 53),(R Z5311 u87 87),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2706,Z6054,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z421 65),Z3726,Z7287,(R u65 Z421 65)⟩,⟨Z1394,(R (R (R Z4561 u48 48) u106 106) u112 112),Z1394,Z1394⟩,⟨Z2026,(R Z5479 u91 91),Z2026,Z2026⟩,⟨(R u120 Z2904 120),Z6212,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u78 Z694 78),Z3883,Z7634,(R u78 Z694 78)⟩,⟨Z1554,(R (R Z4919 u15 15) u86 86),Z1554,Z1554⟩,⟨Z2234,(R (R Z5636 u48 48) u112 112),Z2234,Z2234⟩,⟨(R u121 Z3028 121),Z6378,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,Z6549,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4252 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5150 u48 48) u86 86) u106 106) u112 112),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5856,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z228,Z3575,Z6797,Z228⟩,⟨(R u57 Z1248 57),Z4420,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1935,(R (R Z5345 u48 48) u112 112),Z1935,Z1935⟩,⟨(R u53 Z2736 53),Z6086,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3776,Z7435,(R Z490 u106 106)⟩,⟨Z1438,Z4616,Z1438,Z1438⟩,⟨(R u120 Z2072 120),(R Z5511 u106 106),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2928 57),(R Z6258 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z741,(R Z4080 u15 15),Z7708,Z741⟩,⟨(R Z1602 u91 91),(R (R Z4969 u15 15) u106 106),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2278,(R (R Z5691 u48 48) u112 112),Z2278,Z2278⟩,⟨Z3092,Z6418,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3420,Z6581,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),Z4290,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,(R Z5192 u86 86),Z1813,Z1813⟩,⟨Z2622,Z5982,Z2622,Z2622⟩⟩,⟨⟨Z329,Z3632,Z6997,Z329⟩,⟨Z1311,Z4452,Z1311,Z1311⟩,⟨Z1964,(R (R Z5397 u48 48) u112 112),Z1964,Z1964⟩,⟨Z2753,Z6134,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z548 4),Z3801,Z7509,(R u4 Z548 4)⟩,⟨Z1473,(R (R Z4664 u48 48) u112 112),Z1473,Z1473⟩,⟨Z2141,(R (R Z5567 u48 48) u112 112),Z2141,Z2141⟩,⟨(R u121 Z2944 121),Z6306,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z4136 u86 86),Z7777,(R (R Z783 u15 15) u48 48)⟩,⟨Z1620,(R Z5001 u15 15),Z1620,Z1620⟩,⟨Z2322,(R (R Z5737 u48 48) u112 112),Z2322,Z2322⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6458,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3475,Z6620,(R u4 Z157 4)⟩,⟨Z1090,(R (R (R Z4341 u48 48) u91 91) u112 112),Z1090,Z1090⟩,⟨(R u68 Z1848 68),(R (R Z5237 u87 87) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z6012,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z366 68),Z3689,Z7124,(R u68 Z366 68)⟩,⟨Z1338,Z4509,Z1338,Z1338⟩,⟨Z1984,(R Z5429 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z6178,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3859,Z7582,(R u68 Z587 68)⟩,⟨Z1511,Z4698,Z1511,Z1511⟩,⟨Z2196,Z5599,Z2196,Z2196⟩,⟨(R u121 Z2977 121),Z6334,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4170 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1653,(R (R (R Z5058 u86 86) u87 87) u91 91),Z1653,Z1653⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5781 u106 106),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3228,Z6494,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,Z6533,(R u1 Z15 1)⟩,⟨Z928,(R Z4220 u87 87),Z928,Z928⟩,⟨Z1723,(R Z5115 u86 86),Z1723,Z1723⟩,⟨(R Z2450 u112 112),(R (R Z5838 u48 48) u112 112),(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3538,Z6678,(R u1 Z180 1)⟩,⟨Z1185,(R (R Z4393 u48 48) u112 112),Z1185,Z1185⟩,⟨(R u117 Z1905 117),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2716,Z6061,Z2716,Z2716⟩⟩,⟨⟨(R Z436 u77 77),Z3732,(R Z7358 u77 77),(R Z436 u77 77)⟩,⟨Z1401,(R Z4566 u106 106),Z1401,Z1401⟩,⟨Z2030,(R (R (R Z5489 u48 48) u91 91) u112 112),Z2030,Z2030⟩,⟨(R (R u120 Z2909 120) u128 128),Z6220,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u78 Z698 78),Z3887,Z7649,(R u78 Z698 78)⟩,⟨Z1560,(R (R (R (R Z4930 u15 15) u48 48) u87 87) u112 112),Z1560,Z1560⟩,⟨Z2238,Z5645,Z2238,Z2238⟩,⟨Z3052,Z6390,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,Z6554,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4260,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,(R Z5170 u86 86),Z1782,Z1782⟩,⟨Z2582,Z5872,Z2582,Z2582⟩⟩,⟨⟨(R Z250 u14 14),Z3583,Z6826,(R Z250 u14 14)⟩,⟨(R u121 Z1270 121),Z4428,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1945,Z5362,Z1945,Z1945⟩,⟨(R u117 Z2740 117),Z6094,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z517,Z3783,Z7444,Z517⟩,⟨(R Z1443 u91 91),Z4628,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u57 Z2089 57),Z5519,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2932 121),(R Z6274 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z751,(R Z4100 u15 15),Z7736,Z751⟩,⟨Z1606,(R Z4978 u15 15),Z1606,Z1606⟩,⟨(R Z2292 u106 106),Z5701,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3099 u128 128),Z6428,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3427,Z6589,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z4302,Z1023,Z1023⟩,⟨Z1817,(R (R Z5208 u87 87) u91 91),Z1817,Z1817⟩,⟨Z2639,Z5988,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z335 4),Z3639,Z7014,(R u4 Z335 4)⟩,⟨Z1317,Z4466,Z1317,Z1317⟩,⟨Z1969,(R (R Z5402 u48 48) u112 112),Z1969,Z1969⟩,⟨(R u53 Z2761 53),Z6142,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3808,Z7522,(R u4 Z557 4)⟩,⟨Z1495,(R (R Z4668 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2149,Z5572,Z2149,Z2149⟩,⟨(R u57 Z2948 57),Z6312,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z787 78),(R Z4144 u86 86),Z7783,(R u78 Z787 78)⟩,⟨(R u64 Z1624 64),(R (R Z5015 u15 15) u106 106),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2345 u77 77),(R (R (R Z5754 u48 48) u106 106) u112 112),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u64 Z3171 64),Z6466,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3489,Z6634,(R u68 Z161 68)⟩,⟨Z1100,(R Z4346 u91 91),Z1100,Z1100⟩,⟨(R u68 Z1857 68),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2691 u56 56),Z6020,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z373 68),Z3694,Z7198,(R u68 Z373 68)⟩,⟨Z1344,(R Z4516 u106 106),Z1344,Z1344⟩,⟨Z1995,(R (R (R Z5436 u48 48) u91 91) u112 112),Z1995,Z1995⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6188,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z595,Z3866,Z7589,Z595⟩,⟨Z1527,Z4706,Z1527,Z1527⟩,⟨Z2212,(R Z5609 u106 106),Z2212,Z2212⟩,⟨(R u57 Z3000 57),Z6342,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z875,(R Z4184 u86 86),Z875,Z875⟩,⟨(R Z1657 u128 128),(R (R Z5072 u86 86) u87 87),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2415,(R (R Z5789 u48 48) u112 112),Z2415,Z2415⟩,⟨(R Z3258 u128 128),Z6500,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,Z6538,(R u65 Z21 65)⟩,⟨Z941,(R Z4230 u87 87),Z941,Z941⟩,⟨Z1735,(R Z5125 u86 86),Z1735,Z1735⟩,⟨Z2507,(R (R Z5844 u48 48) u112 112),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z188 1),Z3546,Z6690,(R u1 Z188 1)⟩,⟨(R Z1207 u56 56),Z4398,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u117 Z1913 117),Z5327,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z6070,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3738,Z7401,(R Z461 u14 14)⟩,⟨Z1415,(R Z4578 u106 106),Z1415,Z1415⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5494 u91 91),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2917 57),(R Z6234 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),Z3954,Z7693,(R u78 (R Z702 u77 77) 78)⟩,⟨Z1568,(R (R (R Z4945 u15 15) u48 48) u112 112),Z1568,Z1568⟩,⟨Z2242,Z5662,Z2242,Z2242⟩,⟨(R u64 Z3069 64),Z6404,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3385,Z6562,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z4274 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1790,(R (R (R Z5175 u48 48) u86 86) u112 112),Z1790,Z1790⟩,⟨Z2602,Z5956,Z2602,Z2602⟩⟩,⟨⟨(R Z277 u86 86),Z3591,Z6853,(R Z277 u86 86)⟩,⟨(R Z1282 u91 91),Z4440,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z1951,(R Z5374 u106 106),Z1951,Z1951⟩,⟨(R u117 Z2744 117),Z6114,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z526,Z3789,Z7457,Z526⟩,⟨Z1447,(R (R Z4649 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u121 Z2123 121),Z5531,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),(R Z6286 u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z755 u77 77),(R Z4118 u15 15),Z7751,(R Z755 u77 77)⟩,⟨Z1612,(R (R (R Z4984 u15 15) u48 48) u112 112),Z1612,Z1612⟩,⟨Z2296,(R (R Z5718 u48 48) u112 112),Z2296,Z2296⟩,⟨(R Z3103 u128 128),Z6436,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3443,Z6604,(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z4314 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,Z5996,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),Z3645,Z7031,(R u4 Z345 4)⟩,⟨Z1325,(R (R Z4485 u48 48) u112 112),Z1325,Z1325⟩,⟨Z1973,Z5409,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6150,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),Z3833,Z7528,(R u4 Z564 4)⟩,⟨(R Z1499 u77 77),(R (R Z4672 u48 48) u112 112),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2158,Z5584,Z2158,Z2158⟩,⟨(R u57 Z2952 57),Z6320,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z809 u112 112),(R Z4158 u86 86),Z7791,(R Z809 u112 112)⟩,⟨Z1634,(R (R (R Z5036 u15 15) u48 48) u112 112),Z1634,Z1634⟩,⟨Z2353,(R Z5762 u106 106),Z2353,Z2353⟩,⟨Z3183,Z6474,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3498,Z6644,(R u68 Z165 68)⟩,⟨Z1134,(R Z4358 u91 91),Z1134,Z1134⟩,⟨(R u68 Z1863 68),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2697 120),Z6034,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z387,Z3712,Z7223,Z387⟩,⟨Z1349,(R (R Z4527 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2008,(R Z5449 u91 91),Z2008,Z2008⟩,⟨(R u117 Z2844 117),Z6194,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3875,Z7597,(R (R Z621 u14 14) u15 15)⟩,⟨Z1533,Z4726,Z1533,Z1533⟩,⟨Z2219,(R Z5614 u106 106),Z2219,Z2219⟩,⟨(R u57 Z3010 57),Z6362,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z887,(R Z4192 u87 87),Z887,Z887⟩,⟨(R u1 Z1677 1),(R Z5082 u86 86),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2438,(R (R Z5799 u48 48) u112 112),Z2438,Z2438⟩,⟨Z3263,Z6508,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z6544,(R u65 Z25 65)⟩,⟨(R Z967 u91 91),(R Z4244 u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1760 u106 106),(R Z5137 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5851 u48 48) u112 112),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3566,Z6721,(R u65 Z208 65)⟩,⟨(R (R Z1229 u86 86) u87 87),Z4410,(R (R Z1229 u86 86) u87 87),(R (R Z1229 u86 86) u87 87)⟩,⟨Z1924,Z5338,Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z6078,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3756,Z7423,(R Z466 u14 14)⟩,⟨Z1432,Z4592,Z1432,Z1432⟩,⟨Z2060,(R Z5507 u91 91),Z2060,Z2060⟩,⟨(R u57 Z2922 57),(R Z6246 u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z737,(R Z4058 u15 15),Z7699,Z737⟩,⟨Z1589,(R (R Z4955 u15 15) u91 91),Z1589,Z1589⟩,⟨Z2266,(R (R Z5680 u48 48) u112 112),Z2266,Z2266⟩,⟨Z3076,Z6410,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3412,Z6572,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4285 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1802,(R Z5185 u86 86),Z1802,Z1802⟩,⟨Z2608,Z5970,Z2608,Z2608⟩⟩,⟨⟨Z304,Z3596,Z6962,Z304⟩,⟨Z1302,(R (R Z4444 u48 48) u112 112),Z1302,Z1302⟩,⟨Z1959,(R (R Z5383 u48 48) u112 112),Z1959,Z1959⟩,⟨(R u117 Z2749 117),Z6126,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3795,Z7491,(R Z543 u91 91)⟩,⟨Z1469,(R (R Z4653 u48 48) u112 112),Z1469,Z1469⟩,⟨(R Z2131 u106 106),(R (R Z5552 u48 48) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2940 121),Z6300,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z4126 u86 86),Z7763,(R (R Z779 u14 14) u15 15)⟩,⟨(R u64 Z1616 64),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2316,(R (R Z5732 u48 48) u112 112),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6452,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3470,Z6612,(R u4 Z153 4)⟩,⟨Z1081,(R Z4322 u91 91),Z1081,Z1081⟩,⟨(R u4 Z1834 4),(R Z5222 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z6004,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z352 4),Z3671,Z7086,(R u4 Z352 4)⟩,⟨Z1330,Z4490,Z1330,Z1330⟩,⟨Z1977,Z5417,Z1977,Z1977⟩,⟨(R u117 Z2787 117),Z6162,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3840,Z7561,(R u68 Z580 68)⟩,⟨Z1504,Z4686,Z1504,Z1504⟩,⟨Z2189,Z5595,Z2189,Z2189⟩,⟨(R u57 Z2956 57),Z6328,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4163 u48 48) u86 86) u112 112),Z7827,(R u65 Z843 65)⟩,⟨Z1640,(R (R (R Z5041 u15 15) u48 48) u112 112),Z1640,Z1640⟩,⟨Z2382,(R (R (R Z5772 u48 48) u106 106) u112 112),Z2382,Z2382⟩,⟨(R Z3208 u128 128),Z6482,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3505,Z6658,(R u68 Z169 68)⟩,⟨Z1146,(R Z4366 u91 91),Z1146,Z1146⟩,⟨(R u53 Z1874 53),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2701,Z6044,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z396 1),Z3719,Z7253,(R u1 Z396 1)⟩,⟨Z1359,Z4552,Z1359,Z1359⟩,⟨Z2014,(R (R (R (R Z5466 u48 48) u91 91) u106 106) u112 112),Z2014,Z2014⟩,⟨(R u120 Z2895 120),Z6202,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 Z690 78),Z3879,Z7601,(R u78 Z690 78)⟩,⟨(R u78 Z1542 78),(R (R (R Z4904 u15 15) u86 86) u87 87),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2224,Z5630,Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z6370,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z905,(R Z4202 u87 87),Z905,Z905⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5095 u48 48) u86 86) u91 91) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2442,Z5816,Z2442,Z2442⟩,⟨(R u64 Z3277 64),Z6514,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42072 ok42072)
