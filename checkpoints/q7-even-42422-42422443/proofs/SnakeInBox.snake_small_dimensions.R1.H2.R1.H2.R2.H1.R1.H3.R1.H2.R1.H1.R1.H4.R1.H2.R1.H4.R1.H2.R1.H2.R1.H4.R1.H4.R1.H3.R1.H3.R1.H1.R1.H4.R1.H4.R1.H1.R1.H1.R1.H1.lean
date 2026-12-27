import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s29648 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 113263388508236) (lf 3825541157) (lf 3825541157)) (node (lf 11953832472922519257092) (lf 6493974566855176880140) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693645) (lf 1153049058962374692) (lf 7315693645) (lf 7315693645))) (node (node (lf 1384593) (lf 1105950) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 1080987067549089838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 1153012773601722382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389599349) (lf 17180622928) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879587985) (lf 810743599364210734) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 1022405086275698708) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568621101206) (lf 855765298430066708) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2089087)) (node (node (lf 52229017165839) (lf 1135039056419192944) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504365) (lf 1022418282294476848) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280644) (lf 846761398515499034) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277079))) (node (node (node (lf 1138823) (lf 3375461) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 139651802185806) (lf 3154485291) (lf 3154485291)) (node (lf 127008023109831) (lf 891789697402585100) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735143) (lf 1153030368069730352) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 14362001413) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1117004865827799116) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 8191210130727875624974) (lf 122609439662223) (lf 122609439662223)) (lf 8523800679)) (node (node (lf 10268876947) (lf 1116991671687872519) (lf 10268876947) (lf 10268876947)) (node (lf 12416508055) (lf 1022407285433204758) (lf 12416508055) (lf 12416508055)) (node (lf 15101272217) (lf 693636811356061718) (lf 15101272217) (lf 15101272217)) (lf 1148553160883421374)) (node (node (lf 158331889238032) (lf 16912449566) (lf 158331889238032) (lf 158331889238032)) (node (lf 1564735) (lf 855787289937690684) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 8560081971703559094304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211559))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 16643981412) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 6493929531958414721038) (lf 7047159881) (lf 7047159881)) (node (lf 9372026984762097385646) (lf 1153040264211398712) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7527046280383705464964) (lf 16912523388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030849681) (lf 1144046261780856944) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716465226540187664) (lf 6789077440436839301140) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 13872496543863466164280)) (node (node (lf 2214797335) (lf 1144026464464650316) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 1044959918455324698) (lf 1515577) (lf 1515577)) (node (lf 69825364353055) (lf 1153012774138593302) (lf 69825364353055) (lf 69825364353055)) (lf 9482770506747171700960)) (node (node (lf 55528894341157) (lf 102266258800686) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819341489) (lf 1044959921273897028) (lf 12819341489) (lf 12819341489)) (node (lf 136905372803241) (lf 8560181050895361425440) (lf 136905372803241) (lf 136905372803241)) (lf 3277113))) (node (node (node (lf 335889) (lf 3375485) (lf 335889) (lf 335889)) (node (lf 130304812884109) (lf 123159127375902) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 1153006176531857422) (lf 1679437) (lf 1679437)) (node (lf 1153054011597586608) (lf 1153043563148984382) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1187857) (lf 131950321729566) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 1022401787338113038) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 7010501419716539875348) (lf 52232775720983) (lf 52232775720983)) (lf 9445854497302006923448)) (node (node (lf 12416458905) (lf 1144031962157006934) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 846766896543399972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345490593) (lf 1153040261929697302) (lf 141302345490593) (lf 141302345490593)) (lf 3293453)) (node (node (lf 10847144904496058220550) (lf 12080414772) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17248493745) (lf 1044959923018727518) (lf 17248493745) (lf 17248493745)) (node (lf 1941731) (lf 828752496758816804) (lf 1941731) (lf 1941731)) (lf 3293509)))) (node (node (node (node (lf 286727) (lf 3227993) (lf 286727) (lf 286727)) (node (lf 7046897705) (lf 126457528238156) (lf 7046897705) (lf 7046897705)) (node (lf 13758963909) (lf 1153011673955860492) (lf 13758963909) (lf 13758963909)) (node (lf 7315497005) (lf 1153024869840420902) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646761) (lf 11678048302) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 1080987067951743028) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784583) (lf 1153018271159943182) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389566517) (lf 1153049062854688862) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127763) (lf 1035923580733145134) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 1022418280415428628) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882121) (lf 891794095449096212) (lf 66526426882121) (lf 66526426882121)) (lf 14093884496544902398014)) (node (node (lf 52228882915351) (lf 11543085086) (lf 52228882915351) (lf 52228882915351)) (node (lf 1423171021246464044) (lf 124806381666352) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 57731273252903) (lf 1153025968546758682) (lf 57731273252903) (lf 57731273252903)) (lf 3178785))) (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 131955757547606) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 140746884251660) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523735087) (lf 140749300269104) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624369291) (lf 1835143) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 8855401038958056620110) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071970524325265550) (lf 882783597659455502) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16712130791)) (node (node (lf 1237015) (lf 102263507681338) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 1022425977131155478) (lf 12819259543) (lf 12819259543)) (node (lf 9150593986187843141784) (lf 6493974572352735019030) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 141304358904033)) (node (node (lf 15100813457) (lf 102266124582956) (lf 15100813457) (lf 15100813457)) (node (lf 69823216607263) (lf 124807186874428) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273498665) (lf 8560118000500578123808) (lf 57731273498665) (lf 57731273498665)) (lf 3440941))) (node (node (node (lf 122887) (lf 3457393) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 136354877866086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270277) (lf 7305586271203111387150) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992464) (lf 882808886426894396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43432789811215) (lf 17046741118) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686381) (lf 1022413881831981068) (lf 16174686381) (lf 16174686381)) (node (lf 14564237461) (lf 1153003977911222292) (lf 14564237461) (lf 14564237461)) (lf 136905775456441)) (node (node (lf 3825410069) (lf 123159127842894) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 1022418281220735008) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321423) (lf 846759199492243478) (lf 15101321423) (lf 15101321423)) (lf 3416479)) (node (node (lf 99517145063587) (lf 15033810990) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819308705) (lf 124807858061382) (lf 12819308705) (lf 12819308705)) (node (lf 1117020816129196200) (lf 1044923081460154400) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391803))) (node (node (node (lf 598057) (lf 3473789) (lf 598057) (lf 598057)) (node (lf 8707709976289488486540) (lf 15033204766) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 7010483402019495477262) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 999906875724660804) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 783720902088310828) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 1022418280012775438) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 792714903646765076) (lf 52232641372183) (lf 52232641372183)) (lf 1007675)) (node (node (lf 1270031589404983306) (lf 131956428808304) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105016045559963) (lf 124805576261668) (lf 105016045559963) (lf 105016045559963)) (node (lf 1153045214564909216) (lf 6493974574551758274586) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244303)) (node (node (lf 11745435815) (lf 138550545711156) (lf 11745435815) (lf 11745435815)) (node (lf 1153025970829459632) (lf 7305550241306580729868) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 1958091) (lf 7969840206738331500580) (lf 1958091) (lf 1958091)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3178845) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 139651667968076) (lf 15637749927) (lf 15637749927)) (node (lf 56630687899719) (lf 828739302619283468) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980484301) (lf 999890383050244134) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812045835) (lf 12080701492) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221903) (lf 1080987068354396218) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104501263) (lf 1153022669206519822) (lf 52232104501263) (lf 52232104501263)) (lf 16712114357)) (node (node (lf 10403111059) (lf 1144009971790233646) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 1022425976996937748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549304248486395928) (lf 1153040261795479572) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 141304358953151)) (node (node (lf 34636696838159) (lf 13690830878) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399665325) (lf 140749300523056) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777095) (lf 1153049058291286042) (lf 131407277777095) (lf 131407277777095)) (lf 3326241))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1835108) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 1153049057351761932) (lf 5436416071) (lf 5436416071)) (node (lf 16175194319) (lf 846777890384609336) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017446539126980612) (lf 15436128358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 9371981930616901648462) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434573) (lf 999877188910710798) (lf 62127843434573) (lf 62127843434573)) (lf 17114783959)) (node (node (lf 84023517438318590189256710) (lf 927853682350473292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16577454231) (lf 1022405086678351898) (lf 16577454231) (lf 16577454231)) (node (lf 14899822746) (lf 7305631311597431685142) (lf 14899822746) (lf 14899822746)) (lf 17249050873)) (node (node (lf 2886000675) (lf 15033794604) (lf 2886000675) (lf 2886000675)) (node (lf 1564847) (lf 1044938474623098940) (lf 1564847) (lf 1564847)) (node (lf 66527500738601) (lf 1153024869437767712) (lf 66527500738601) (lf 66527500738601)) (lf 3309873))) (node (node (node (lf 1171591) (lf 3252619) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 138554572243056) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231115) (lf 5903651735997144842254) (lf 5302231115) (lf 5302231115)) (node (lf 132507057856689) (lf 1153040264479834172) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 81605370651179753903570950) (lf 102263507337246) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8855234388183685070992) (lf 1022425976460066828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14497120404) (lf 6051252713483388846100) (lf 14497120404) (lf 14497120404)) (lf 141303956185305)) (node (node (lf 5973155865) (lf 1144027563976278094) (lf 5973155865) (lf 5973155865)) (node (lf 16711622837) (lf 124805307826208) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862863) (lf 8560145016600784257046) (lf 140202833862863) (lf 140202833862863)) (lf 3227913)) (node (node (lf 774711505958748292) (lf 136351119769646) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17248542881) (lf 15234465872) (lf 17248542881) (lf 17248542881)) (node (lf 892971) (lf 8560289137286418513952) (lf 892971) (lf 892971)) (lf 3309885))) (node (node (node (lf 1253511) (lf 3408255) (lf 1253511) (lf 1253511)) (node (lf 26941189349415) (lf 1117019159478976542) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132727140365) (lf 8560009904213916385294) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023669) (lf 1153043563551637572) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 927836090164428844) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 78071970005006) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 8560117993903508357140) (lf 135804250415303) (lf 135804250415303)) (lf 114852565098911132447113276)) (node (node (lf 18144022454295) (lf 131948912345095) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911276699) (lf 1022413883576811558) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 720660608143589402) (lf 827491) (lf 827491)) (lf 3195157)) (node (node (lf 15503581351) (lf 117660227125306) (lf 15503581351) (lf 15503581351)) (node (lf 1153024871049330848) (lf 6051198665889813790732) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 1663147) (lf 1153025969217847332) (lf 1663147) (lf 1663147)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 126457662455886) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 1153024868095590412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 1153024870511509552) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 13690830855) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 8486430127586663841868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 8560136005003482988558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023543)) (node (node (lf 1220629) (lf 98964972798004) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 1044959918052671508) (lf 12416606359) (lf 12416606359)) (node (lf 14564384921) (lf 6493947550754970746902) (lf 14564384921) (lf 14564384921)) (lf 140203773386943)) (node (node (lf 1318945) (lf 819230) (lf 1318945) (lf 1318945)) (node (lf 16980091061) (lf 101161714188344) (lf 16980091061) (lf 16980091061)) (node (lf 135805189808295) (lf 1153011675298037792) (lf 135805189808295) (lf 135805189808295)) (lf 3260709))) (node (node (node (lf 172037) (lf 3391851) (lf 172037) (lf 172037)) (node (lf 6862972516324592599178) (lf 16913268860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 8559955861018387841038) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 1153025970560024632) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 16644087928) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 9372026971011221946454) (lf 11879702697) (lf 11879702697)) (node (lf 12396716465226540220488) (lf 140747018567694) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 2023639)) (node (node (lf 14429642899) (lf 1035940073407561804) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287270038) (lf 846761398985261082) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826911) (lf 8560009908611962896406) (lf 1826911) (lf 1826911)) (lf 141303956250849)) (node (node (lf 8338730055520019054755) (lf 136350985551916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 124807321092158) (lf 17114325179) (lf 17114325179)) (node (lf 108807751488355205487591464) (lf 7305793446681575456800) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522869))) (node (node (node (lf 204807) (lf 3449251) (lf 204807) (lf 204807)) (node (lf 103915728511117) (lf 139654889193596) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 7305604285601620901902) (lf 13758980235) (lf 13758980235)) (node (lf 9445818464107210014896) (lf 1153030369009254462) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 927820697673220230) (lf 117656670355486) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550840499) (lf 1044959917515800588) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 720657309608706068) (lf 1761367) (lf 1761367)) (lf 9445854497302812360920)) (node (node (lf 14563877015) (lf 1035945570965700694) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 1044959918857977888) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579599) (lf 1153030366324899862) (lf 140202699579599) (lf 140202699579599)) (lf 3178765)) (node (node (lf 1368103) (lf 112162266251316) (lf 1368103) (lf 1368103)) (node (lf 12685025441) (lf 124809066020952) (lf 12685025441) (lf 12685025441)) (node (lf 811051) (lf 1153012775078117412) (lf 811051) (lf 811051)) (lf 3178821))) (node (node (node (lf 1253509) (lf 1105925) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 1008919577906233390) (lf 34637904994319) (lf 34637904994319)) (node (lf 129756131049668) (lf 1153011674090078222) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023603) (lf 1153040265150922822) (lf 2023603) (lf 2023603))) (node (node (lf 10805715087) (lf 1080958477495304236) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025196665124454420) (lf 1044959917650018318) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 7969840197942238478356) (lf 135804653068439) (lf 135804653068439)) (lf 1153060609204256956)) (node (node (lf 18144022421519) (lf 1080990363332509798) (lf 18144022421519) (lf 18144022421519)) (node (lf 855787295844155546) (lf 124805710479398) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1892579) (lf 1153011674895384602) (lf 1892579) (lf 1892579)) (lf 3326229)) (node (node (lf 3288670247) (lf 131953878499386) (lf 3288670247) (lf 3288670247)) (node (lf 97322144410151951708749891) (lf 6936651388628737638412) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8389533805) (lf 1044925280483409956) (lf 8389533805) (lf 8389533805)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 155653) (lf 155653)) (node (lf 7046766629) (lf 117661435084876) (lf 7046766629) (lf 7046766629)) (node (lf 11953940559313576148996) (lf 720652911562194956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693613) (lf 6936768496512700645414) (lf 7315693613) (lf 7315693613))) (node (node (lf 1646737) (lf 11543814188) (lf 1646737) (lf 1646737)) (node (lf 91277957943849737030778894) (lf 1008918478797242420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 129756131000460) (lf 6936768483318561112078) (lf 129756131000460) (lf 129756131000460)) (node (lf 8121131109) (lf 1044957166320730192) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 837765197128482862) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 1022407285298987028) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270018969750) (lf 1153025968144105492) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 69826975096895)) (node (node (lf 52231030448159) (lf 1144046255673950320) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860085) (lf 846773493613166640) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 1153024869035114522) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293463))) (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 15034138710) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 1153030365653811212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927759) (lf 1044931877553176624) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 14362386518) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365801) (lf 1135019264605716556) (lf 26941189365801) (lf 26941189365801)) (node (lf 131406606491791) (lf 8560145012202737745934) (lf 131406606491791) (lf 131406606491791)) (lf 8523800663)) (node (node (lf 12147925139) (lf 1144013270325116980) (lf 12147925139) (lf 12147925139)) (node (lf 16577405095) (lf 846759199962005526) (lf 16577405095) (lf 16577405095)) (node (lf 16711885001) (lf 8191048005539336503318) (lf 16711885001) (lf 16711885001)) (lf 141304359002353)) (node (node (lf 1297054836638023696) (lf 17046683678) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 34638576082975) (lf 882808887701962812) (lf 34638576082975) (lf 34638576082975)) (node (lf 1908841) (lf 1153018272367902752) (lf 1908841) (lf 1908841)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3375473) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 16912449636) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 6789077437138304417806) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 140749837140024) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 16912449543) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686313) (lf 1022399588180606988) (lf 11879686313) (lf 11879686313)) (node (lf 12396716465226405969936) (lf 7010438369321756573716) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 13872496543863466033208)) (node (node (lf 3825410071) (lf 963883578881130574) (lf 3825410071) (lf 3825410071)) (node (lf 66524279119913) (lf 1022407286104293408) (lf 66524279119913) (lf 66524279119913)) (node (lf 1576312102153994270) (lf 1153018271696814102) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3162371)) (node (node (lf 88253503491431971867082756) (lf 112161863598126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819341473) (lf 140752723673156) (lf 12819341473) (lf 12819341473)) (node (lf 1117024664621465800) (lf 1153030366995988512) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3309881))) (node (node (node (lf 598033) (lf 3391869) (lf 598033) (lf 598033)) (node (lf 6936768500368374268044) (lf 1080977167783411742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140427) (lf 6493974567954688507918) (lf 51132727140427) (lf 51132727140427)) (node (lf 974965) (lf 1153049060707205182) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 131950455947294) (lf 1140973581) (lf 1140973581)) (node (lf 1466515) (lf 1022405085873045518) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 738671708118220820) (lf 48934106488855) (lf 48934106488855)) (lf 9445854496202495295672)) (node (node (lf 14563942553) (lf 15033475172) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 1022420480512458788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345441441) (lf 8560289131788860375062) (lf 141302345441441) (lf 141302345441441)) (lf 3326221)) (node (node (lf 10847144907794660253702) (lf 126455917625396) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17248493729) (lf 140753059471464) (lf 17248493729) (lf 17248493729)) (node (lf 1941707) (lf 1153022670682914852) (lf 1941707) (lf 1941707)) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3277145) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 131955086458956) (lf 11342766245) (lf 11342766245)) (node (lf 918844288368394372) (lf 1153012773467504652) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980517101) (lf 1153025969352065062) (lf 16980517101) (lf 16980517101))) (node (node (lf 7379454317793767374980) (lf 12080021509) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 1008918479199895610) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 7010591488410552565774) (lf 44535523106831) (lf 44535523106831)) (lf 7852564533)) (node (node (lf 10134659219) (lf 1080959577006932014) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 846758100450377748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882073) (lf 999880487445594132) (lf 66526426882073) (lf 66526426882073)) (lf 14093884496544365527102)) (node (node (lf 34636696870927) (lf 11677319198) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 1044959919931719728) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 999883785980477466) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 136353804124246) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489704943750) (lf 1153040261258608652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 1153043562209460272) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 819205) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 1080987069696573518) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071978770998050958) (lf 8191237152325639897102) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712130775)) (node (node (lf 47830836387863) (lf 1080966174076698682) (lf 47830836387863) (lf 47830836387863)) (node (lf 12013854871) (lf 124804636737558) (lf 12013854871) (lf 12013854871)) (node (lf 14966939803) (lf 6789122477532624715798) (lf 14966939803) (lf 14966939803)) (lf 17249067249)) (node (node (lf 123156108083344) (lf 112161729380396) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564859) (lf 972880880249536572) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 1153022670414479392) (lf 66528037642343) (lf 66528037642343)) (lf 3457325))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 138553901154406) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012101) (lf 675618014800035854) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992432) (lf 1153029269363392572) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43432789794827) (lf 17046683655) (lf 43432789794827) (lf 43432789794827)) (node (lf 132503030833297) (lf 1022418279878557708) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443449493) (lf 7305604288900155785236) (lf 16443449493) (lf 16443449493)) (lf 141303956283609)) (node (node (lf 5972893717) (lf 1035941172919189582) (lf 5972893717) (lf 5972893717)) (node (lf 1405189058262794264) (lf 846764697520144416) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17114603743) (lf 8191201127926667378710) (lf 17114603743) (lf 17114603743)) (lf 3383707)) (node (node (lf 99517413499043) (lf 11677761582) (lf 99517413499043) (lf 99517413499043)) (node (lf 17248542905) (lf 1022439174492110918) (lf 17248542905) (lf 17248542905)) (node (lf 9150666052579047833768) (lf 140748226428960) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440955))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709974640019669132) (lf 131956428636190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458688525) (lf 7305631307199385174030) (lf 51132458688525) (lf 51132458688525)) (node (lf 974899) (lf 1044942872669454404) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 810742499852582956) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286643) (lf 846754801915494414) (lf 33538930286643) (lf 33538930286643)) (node (lf 122610110881991) (lf 1153018271562596372) (lf 122610110881991) (lf 122610110881991)) (lf 2072701)) (node (node (lf 12550627475) (lf 139653010202750) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 124805576359972) (lf 103916399648939) (lf 103916399648939)) (node (lf 140752589668512) (lf 6789122479731647971354) (lf 140752589668512) (lf 140752589668512)) (lf 3260687)) (node (node (lf 11745419427) (lf 139650057355316) (lf 11745419427) (lf 11745419427)) (node (lf 1153025970829459616) (lf 639588118269378572) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1958059) (lf 846766896073637924) (lf 1958059) (lf 1958059)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3195229) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 117661569302606) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 1153022669072302092) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484269) (lf 140748629082150) (lf 16980484269) (lf 16980484269))) (node (node (lf 2885787659) (lf 12482723845) (lf 2885787659) (lf 2885787659)) (node (lf 105015105872015) (lf 9372026955618059157562) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 846754800640425998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2072821)) (node (node (lf 12013723795) (lf 837768495663366196) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 81370504888340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 1153043560330412052) (lf 15101272279) (lf 15101272279)) (lf 141304358887647)) (node (node (lf 52228882882575) (lf 13825064990) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021045) (lf 846777891659677752) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407277777063) (lf 6789140497428692369440) (lf 131407277777063) (lf 131407277777063)) (lf 3178789))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 15436873830) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 5534689832924518449166) (lf 5973286983) (lf 5973286983)) (node (lf 16175194287) (lf 846777891189915704) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797121270329483268) (lf 15436144742) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914660876304) (lf 9372026966613175435342) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523155985) (lf 1044913185855504398) (lf 44535523155985) (lf 44535523155985)) (lf 2089207)) (node (node (lf 10256777027746147745798) (lf 963882479369502796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577257623) (lf 1022407285701640218) (lf 16577257623) (lf 16577257623)) (node (lf 1654938) (lf 720658409120333846) (lf 1654938) (lf 1654938)) (lf 141304224686305)) (node (node (lf 11208532131) (lf 11543543852) (lf 11208532131) (lf 11208532131)) (node (lf 2089151) (lf 140750105632828) (lf 2089151) (lf 2089151)) (node (lf 66528037642281) (lf 8191210140623480274976) (lf 66528037642281) (lf 66528037642281)) (lf 3375413))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 139654083887216) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 6493947546356924235790) (lf 13893214411) (lf 13893214411)) (node (lf 141303419347121) (lf 140750105575484) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 81605370723237347941498886) (lf 112159112134686) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 124803965648908) (lf 1466419) (lf 1466419)) (node (lf 16376332436) (lf 6493974571253223391252) (lf 16376332436) (lf 16376332436)) (lf 141303956185273)) (node (node (lf 10268893333) (lf 1144027564110495822) (lf 10268893333) (lf 10268893333)) (node (lf 1515689) (lf 1022435873407041568) (lf 1515689) (lf 1515689)) (node (lf 14967038159) (lf 1153025968278323222) (lf 14967038159) (lf 14967038159)) (lf 3260681)) (node (node (lf 810740302977712260) (lf 138550143057966) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12685090993) (lf 124809468690512) (lf 12685090993) (lf 12685090993)) (node (lf 909411) (lf 1153043561135718432) (lf 909411) (lf 909411)) (lf 3350935))) (node (node (node (lf 1384583) (lf 3441023) (lf 1384583) (lf 1384583)) (node (lf 26941189349391) (lf 1144046255204073502) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132458639373) (lf 1153009475066789902) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007267) (lf 1153049061109858372) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 963864887183458348) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 124804099866638) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1153022669609173012) (lf 119311441649815) (lf 119311441649815)) (lf 141304224719037)) (node (node (lf 18144022454287) (lf 136348368306276) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911211163) (lf 846767996055027750) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 8191075029336124031002) (lf 843875) (lf 843875)) (lf 3227925)) (node (node (lf 8486285992611741450374) (lf 15033909306) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1597507) (lf 6936642381429482881036) (lf 1597507) (lf 1597507)) (node (lf 1071986468854513834) (lf 882795692287361060) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3440975)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 131955220676686) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768159698950) (lf 1153025967607234572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523751535) (lf 855780691592855600) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 13691314252) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 9150512914241415659596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439695047) (lf 1153024868229808142) (lf 122609439695047) (lf 122609439695047)) (lf 8523817079)) (node (node (lf 1243006692703223812) (lf 98962757812231) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12819308711) (lf 140752723279892) (lf 12819308711) (lf 12819308711)) (node (lf 136904298930391) (lf 6789095455934860443670) (lf 136904298930391) (lf 136904298930391)) (lf 1153061708850118878)) (node (node (lf 1297054836638023696) (lf 15435874334) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 16980091053) (lf 124806918438968) (lf 16980091053) (lf 16980091053)) (node (lf 9076870068535266394310) (lf 1153012774809681952) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309861))) (node (node (node (lf 303109) (lf 3441003) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 17047486590) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 1153002877996924942) (lf 7047028805) (lf 7047028805)) (node (lf 17114718415) (lf 882806687403638840) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552868493) (lf 16643981319) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849705) (lf 126458870415460) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396576851988690042896) (lf 1153043559927758862) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2039929)) (node (node (lf 963853893275631750) (lf 1080976069681348684) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107986675349635222) (lf 1022424877887946778) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364418639) (lf 1153009475603660822) (lf 69825364418639) (lf 69825364418639)) (lf 17249018097)) (node (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 1022425980218163268) (lf 140200551866543) (lf 140200551866543)) (node (lf 136905372803303) (lf 882793493264105504) (lf 136905372803303) (lf 136905372803303)) (lf 3178809))) (node (node (node (lf 335879) (lf 3473785) (lf 335879) (lf 335879)) (node (lf 103915460010125) (lf 837768490630152222) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695947) (lf 693632413309550606) (lf 1695947) (lf 1695947)) (node (lf 1085498367919587504) (lf 1044939574134571070) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7600842263877932630150) (lf 117656804573214) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170915) (lf 140752723214348) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587207) (lf 8560009907512451268628) (lf 48934106587207) (lf 48934106587207)) (lf 9445854497302812360888)) (node (node (lf 10805780629) (lf 1080981567239487574) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 140752723378208) (lf 1531963) (lf 1531963)) (node (lf 1144037465621446862) (lf 999881586957221910) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3195149)) (node (node (lf 56628003282983) (lf 113261777895476) (lf 56628003282983) (lf 56628003282983)) (node (lf 17248526513) (lf 1044959922616074328) (lf 17248526513) (lf 17248526513)) (node (lf 614443) (lf 1153018272636338212) (lf 614443) (lf 614443)) (lf 3195205))) (node (node (node (lf 1384581) (lf 98965106622469) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 8486430111093989425198) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713499443340) (lf 6936723447322287325198) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859763) (lf 1153043563685855302) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 1116987274514333740) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 140752723230734) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 846758099980615700) (lf 135804116066455) (lf 135804116066455)) (lf 140754468896956)) (node (node (lf 34636831121431) (lf 1080990361923141639) (lf 34636831121431) (lf 34636831121431)) (node (lf 846779546229620890) (lf 1022435873809694758) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859779) (lf 792718202181648410) (lf 1859779) (lf 1859779)) (lf 3162391)) (node (node (lf 3825541159) (lf 136351925076026) (lf 3825541159) (lf 3825541159)) (node (lf 13356277955) (lf 675616915288408076) (lf 13356277955) (lf 13356277955)) (node (lf 7584194637) (lf 140748494864420) (lf 7584194637) (lf 7584194637)) (lf 3244369))))) (node (node (node (node (node (lf 90119) (lf 3178841) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 15034056780) (lf 3825606697) (lf 3825606697)) (node (lf 11953940561512800755716) (lf 1153009474932572172) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8389501005) (lf 1153018272770555942) (lf 8389501005) (lf 8389501005))) (node (node (lf 1384601) (lf 11543830572) (lf 1384601) (lf 1384601)) (node (lf 97318524510375) (lf 1008919578308886580) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 792711605111881742) (lf 1695823) (lf 1695823)) (node (lf 8121131061) (lf 140752387293264) (lf 8121131061) (lf 8121131061))) (node (node (lf 1543675923) (lf 918829990421299246) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1022408384810631188) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 882786896194338836) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14093884496544902529118)) (node (node (lf 17044242358287) (lf 1144046255808168048) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860077) (lf 1022425978875985968) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076771388835266596) (lf 855768596964950042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162395))) (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 14362116182) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 999876089399083020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 140749300170800) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 14362001415) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 8855473095452583051340) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770998051014) (lf 1153025967741452302) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7986798679)) (node (node (lf 12147957909) (lf 918836587491065914) (lf 12147957909) (lf 12147957909)) (node (lf 16577405079) (lf 1022420479572934678) (lf 16577405079) (lf 16577405079)) (node (lf 16711884953) (lf 8559982887014198624278) (lf 16711884953) (lf 16711884953)) (lf 17249067261)) (node (node (lf 158331889188880) (lf 95669054717996) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216705583) (lf 891816086956720188) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243941) (lf 6936804522011184791584) (lf 62129454243941) (lf 62129454243941)) (lf 3309863))) (node (node (node (lf 1613957) (lf 3408241) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 17046683748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270279) (lf 6936651389728249266190) (lf 14564270279) (lf 14564270279)) (node (lf 62129856913457) (lf 1153043562746331192) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828891648401540) (lf 16912539772) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833321) (lf 1022405085738827788) (lf 132503030833321) (lf 132503030833321)) (node (lf 1522263958621798418) (lf 675621313334919188) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 141303956299993)) (node (node (lf 5972893719) (lf 963883579015348302) (lf 5972893719) (lf 5972893719)) (node (lf 66524279119897) (lf 1022408385615937568) (lf 66524279119897) (lf 66524279119897)) (node (lf 1576329145188204574) (lf 828744800177422358) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3195139)) (node (node (lf 88255274378863047984037892) (lf 113261375242286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248542909) (lf 124807857963078) (lf 17248542909) (lf 17248542909)) (node (lf 1117024664621465768) (lf 87967104892960) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3326265))) (node (node (node (lf 335897) (lf 3416479) (lf 335897) (lf 335897)) (node (lf 8707709976289488486564) (lf 123159664312350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 6789122473134578204686) (lf 44535388921869) (lf 44535388921869)) (node (lf 958563) (lf 891820483728162884) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 139646903238686) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 1022407284896333838) (lf 12550824099) (lf 12550824099)) (node (lf 65426915254295) (lf 1153011674492731412) (lf 65426915254295) (lf 65426915254295)) (lf 1024123)) (node (node (lf 14564139161) (lf 15033491556) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 1022425978070679588) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140752589668568) (lf 1153043560464629782) (lf 140752589668568) (lf 140752589668568)) (lf 3162383)) (node (node (lf 10847144907794593103878) (lf 131953475846196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17248428193) (lf 5903597691702104670220) (lf 17248428193) (lf 17248428193)) (node (lf 1941675) (lf 7010609514903689986084) (lf 1941675) (lf 1941675)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3293529) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 136353133035596) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 792710505600253964) (lf 1630279) (lf 1630279)) (node (lf 16175177933) (lf 882796791798988838) (lf 16175177933) (lf 16175177933))) (node (node (lf 1138699) (lf 12080685108) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 1008919578711539770) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232238784527) (lf 828740402130911246) (lf 52232238784527) (lf 52232238784527)) (lf 16980582645)) (node (node (lf 10403094675) (lf 1116988374025961518) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 1022420479438716948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205854838808) (lf 1044916484390387732) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 115457101795695841518534718)) (node (node (lf 52228882915343) (lf 12080021534) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107373) (lf 140749300326448) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 140747823775770) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 138552827412566) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 140746884349964) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 1153049059767681072) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 1089636) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 1135030265225117774) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978770998018190) (lf 1153029266276384782) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2040055)) (node (node (lf 47830836371475) (lf 1116994971095728186) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819161239) (lf 124804636835862) (lf 12819161239) (lf 12819161239)) (node (lf 1818826) (lf 6936696430122569564182) (lf 1818826) (lf 1818826)) (lf 17249067233)) (node (node (lf 1335331) (lf 113261241024556) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 103360737542204) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 846764697050382368) (lf 66528037642341) (lf 66528037642341)) (lf 3522861))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 139653412798566) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638143177) (lf 8191029986742780477454) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 1153030368875036732) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43433863667727) (lf 17046757502) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 846753702403866636) (lf 16174686377) (lf 16174686377)) (node (lf 16443285653) (lf 693635711844433940) (lf 16443285653) (lf 16443285653)) (lf 136905641238745)) (node (node (lf 3825475609) (lf 1080977169192976462) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 1022424878290599968) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025162959) (lf 1153024868766679062) (lf 123710025162959) (lf 123710025162959)) (lf 3178761)) (node (node (lf 99517413531813) (lf 126455514972206) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819243169) (lf 1044959921408114758) (lf 12819243169) (lf 12819243169)) (node (lf 1117024664621220008) (lf 1153040262600785952) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473723))) (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 126450683117598) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140421) (lf 720654011073822734) (lf 51132727140421) (lf 51132727140421)) (node (lf 811059) (lf 140750642348100) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 837764097616855084) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 1022424877082640398) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 7010591491709087449108) (lf 135804653084887) (lf 135804653084887)) (lf 14020088513050675347548)) (node (node (lf 12550627467) (lf 126452763508836) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 1044959919126413348) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564909216) (lf 7010483408616565243930) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3326223)) (node (node (lf 127005338427555) (lf 112162668904506) (lf 127005338427555) (lf 127005338427555)) (node (lf 1153025970829394080) (lf 8190993956846249820172) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 1859787) (lf 8560136017098110894116) (lf 1859787) (lf 1859787)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3244381) (lf 548883) (lf 548883)) (node (lf 12416524453) (lf 15034073166) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 7305757406889440149516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906480301) (lf 1153049059096592422) (lf 15906480301) (lf 15906480301))) (node (node (lf 5033271307) (lf 12482723847) (lf 5033271307) (lf 5033271307)) (node (lf 7010555477762724118670) (lf 1008919579919499340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364581849158054887438) (lf 846754801445732366) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16980549813)) (node (node (lf 12013756563) (lf 918833288956182580) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 124804502519828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 1153049057888632852) (lf 14564384969) (lf 14564384969)) (lf 141304358756543)) (node (node (lf 52231030431767) (lf 14362001438) (lf 52231030431767) (lf 52231030431767)) (node (lf 139100906021037) (lf 1022420481854636088) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608413863) (lf 6936714450018637217824) (lf 128108608413863) (lf 128108608413863)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 16107962480) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 7010429358823966933006) (lf 7047028807) (lf 7047028807)) (node (lf 17114718439) (lf 8560136028093227171896) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743115) (lf 16107217008) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702701) (lf 9372081009808703979598) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434513) (lf 140747018469390) (lf 62127843434513) (lf 62127843434513)) (lf 16577781975)) (node (node (lf 10256777031044749778950) (lf 123158993608780) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 855785096216887446) (lf 1022408385213284378) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14899822746) (lf 7969714098252183502870) (lf 14899822746) (lf 14899822746)) (lf 17249050865)) (node (node (lf 11476967587) (lf 126455380754476) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 140752723607612) (lf 17114325167) (lf 17114325167)) (node (lf 108807456308923179341512744) (lf 8560145022098342395936) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 138555109113976) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 6789095451536813932558) (lf 13758980291) (lf 13758980291)) (node (lf 141303419314353) (lf 1153043563014766652) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113811198697611) (lf 113258623778846) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959857203) (lf 1022435872064864268) (lf 3959857203) (lf 3959857203)) (node (lf 134154915709076) (lf 6789122476433113088020) (lf 134154915709076) (lf 134154915709076)) (lf 141303956054201)) (node (node (lf 10805780631) (lf 123159664713814) (lf 10805780631) (lf 10805780631)) (node (lf 1515673) (lf 124805307924512) (lf 1515673) (lf 1515673)) (node (lf 17114587351) (lf 1153029266813255702) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 810742502000967812) (lf 139649654702126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12685090977) (lf 127558583386192) (lf 12685090977) (lf 12685090977)) (node (lf 909355) (lf 1153049058693939232) (lf 909355) (lf 909355)) (lf 3547567))) (node (node (node (lf 1646727) (lf 3473791) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 1008918478260371500) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 738668409583337486) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 1044943972181082182) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 94566926286892) (lf 5436219409) (lf 5436219409)) (node (lf 64325524299797) (lf 1022435872199081998) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415255) (lf 7010609506107596963860) (lf 135804250415255) (lf 135804250415255)) (lf 141304224653501)) (node (node (lf 34636831121435) (lf 136347495727111) (lf 34636831121435) (lf 34636831121435)) (node (lf 855787295844221098) (lf 1022425978204897318) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 811075) (lf 8560009910810986151962) (lf 811075) (lf 811075)) (lf 3277077)) (node (node (lf 1384489) (lf 12483067962) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 666609716033650700) (lf 4765294659) (lf 4765294659)) (node (lf 1941613) (lf 891802891542118436) (lf 1941613) (lf 1941613)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 136353267253326) (lf 15637881001) (lf 15637881001)) (node (lf 127007486173379) (lf 882782498147827724) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211023) (lf 1153025970023153712) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 13825515598) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 1035940071327170636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 7231979438893234110478) (lf 122609439694991) (lf 122609439694991)) (lf 8121147495)) (node (node (lf 10182836929063844724740) (lf 1080962875541815348) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308695) (lf 1022401787874983958) (lf 12819308695) (lf 12819308695)) (node (lf 15101272265) (lf 7010456384819777716246) (lf 15101272265) (lf 15101272265)) (lf 1153061708850118846)) (node (node (lf 1297054836638023696) (lf 16107044894) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 139100905971885) (lf 124806918537272) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266394278) (lf 6789194540624220913696) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326245))) (node (node (node (lf 565253) (lf 3457387) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 15435874404) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 5682272792713718054926) (lf 5973352521) (lf 5973352521)) (node (lf 17114718383) (lf 999900278654894136) (lf 17114718383) (lf 17114718383))) (node (node (lf 774698310208405636) (lf 16644104312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702673) (lf 131956428636260) (lf 11879702673) (lf 11879702673)) (node (lf 101553901283135817486237712) (lf 1153049057485979662) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 66527500640313)) (node (node (lf 1253401) (lf 1117004866700378188) (lf 1253401) (lf 1253401)) (node (lf 1107989974287171734) (lf 1022425977399590938) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232641437727) (lf 738672807629848598) (lf 52232641437727) (lf 52232641437727)) (lf 17249018081)) (node (node (lf 29140078370853) (lf 139649520484396) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 124807723745348) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404873) (lf 1153029267484344352) (lf 132506789404873) (lf 132506789404873)) (lf 3211577))) (node (node (node (lf 204805) (lf 3187075) (lf 204805) (lf 204805)) (node (lf 130304812884133) (lf 1080966172666970142) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663171) (lf 8191048001141289992206) (lf 1663171) (lf 1663171)) (node (lf 1153054011731837104) (lf 140750239694910) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 927837190414786694) (lf 15033475102) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12148170899) (lf 1022398488803180558) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 1153009475469443092) (lf 48934106587159) (lf 48934106587159)) (lf 9445854497302812229816)) (node (node (lf 12416393365) (lf 1117010364258517078) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 1022408385884373028) (lf 34638710399003) (lf 34638710399003)) (node (lf 141302345490649) (lf 1044917583902015510) (lf 141302345490649) (lf 141302345490649)) (lf 3244301)) (node (node (lf 10846892702916925472774) (lf 117659824472116) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 17248526497) (lf 127558583386204) (lf 17248526497) (lf 17248526497)) (node (lf 109412288176133264657432618) (lf 6936804524210208047140) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3227973))) (node (node (node (lf 1646725) (lf 245765) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 8855364992568851546158) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 747675608838094862) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 135256306630834) (lf 1153049061244076102) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 10805715085) (lf 1135001673023848492) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 1022399588717477908) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568621101254) (lf 8560136008302017871892) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 140754468831420)) (node (node (lf 52229017165847) (lf 1117019160351539302) (lf 52229017165847) (lf 52229017165847)) (node (lf 855786745484361882) (lf 124805710577702) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859747) (lf 1153018271965249562) (lf 1859747) (lf 1859747)) (lf 3211543)) (node (node (lf 7046766631) (lf 138550948364346) (lf 7046766631) (lf 7046766631)) (node (lf 13624729795) (lf 1153003977374351372) (lf 13624729795) (lf 13624729795)) (node (lf 7584194605) (lf 1153040262869221412) (lf 7584194605) (lf 7584194605)) (lf 3260753))))) (node (node (node (node (node (lf 155655) (lf 3211609) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 13691027532) (lf 7046832169) (lf 7046832169)) (node (lf 13758931139) (lf 738667310071709708) (lf 13758931139) (lf 13758931139)) (node (lf 8389500973) (lf 1153022670817132582) (lf 8389500973) (lf 8389500973))) (node (node (lf 1646745) (lf 11678031918) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 8486430114392524308532) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523139655) (lf 8560081961807954444302) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389566565) (lf 140753058463824) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812111379) (lf 95666437914670) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 1022413882368851988) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1153029266679037972) (lf 1777753) (lf 1777753)) (lf 14093884496544902529086)) (node (node (lf 34636696870935) (lf 1135043454465704056) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570810925) (lf 124806381568048) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 8191210137324945391642) (lf 1892455) (lf 1892455)) (lf 3277083))) (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 126458199326806) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 1044912086343876620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735119) (lf 1153040263674527792) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 14362402902) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 9150621000632472748108) (lf 62125695688745) (lf 62125695688745)) (node (lf 999912930287337614) (lf 7305793436785970806798) (lf 999912930287337614) (lf 999912930287337614)) (lf 17114800375)) (node (node (lf 810731505810817156) (lf 963872583764852794) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819259559) (lf 1022424877619511318) (lf 12819259559) (lf 12819259559)) (node (lf 136904298930377) (lf 1153006177068728342) (lf 136904298930377) (lf 136904298930377)) (lf 17249067257)) (node (node (lf 15100813465) (lf 98967589650476) (lf 15100813465) (lf 15100813465)) (node (lf 69823216705567) (lf 103360737443900) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500755045) (lf 828750297735561248) (lf 66527500755045) (lf 66527500755045)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 131956831289446) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 7010438366023221690382) (lf 15638012103) (lf 15638012103)) (node (lf 62129454063665) (lf 1153025970828460092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 17046683653) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 1022407284762116108) (lf 11879686289) (lf 11879686289)) (node (lf 16443449541) (lf 8559964871516177481748) (lf 16443449541) (lf 16443449541)) (lf 136905775456473)) (node (node (lf 2214797333) (lf 123159127826510) (lf 2214797333) (lf 2214797333)) (node (lf 1405154423310975000) (lf 1022413883174158368) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101321431) (lf 1153022669743390742) (lf 15101321431) (lf 15101321431)) (lf 3260675)) (node (node (lf 88255274414891845003001860) (lf 117659421818926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819308721) (lf 1022435875957178438) (lf 12819308721) (lf 12819308721)) (node (lf 1080992019110232232) (lf 999887084515360800) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359035))) (node (node (node (lf 598041) (lf 3441021) (lf 598041) (lf 598041)) (node (lf 8707655931444491223180) (lf 1080981565829988382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688581) (lf 6936696425724523053070) (lf 51132458688581) (lf 51132458688581)) (node (lf 958515) (lf 8191246189211708604484) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 139647037456414) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 1022413881966198798) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 1153012774004375572) (lf 47834326425623) (lf 47834326425623)) (lf 1040507)) (node (node (lf 1269787) (lf 126458870669414) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 90166597910564) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709958062240) (lf 1153049058022850582) (lf 123709958062240) (lf 123709958062240)) (lf 3211535)) (node (node (lf 11342766243) (lf 136351522422836) (lf 11342766243) (lf 11342766243)) (node (lf 855787295642878112) (lf 7010402336126691033100) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1958115) (lf 846766895268331556) (lf 1958115) (lf 1958115)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3342681) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 138552156323916) (lf 12416524455) (lf 12416524455)) (node (lf 56629748359235) (lf 1153018271025725452) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177901) (lf 1153029267886997542) (lf 16175177901) (lf 16175177901))) (node (node (lf 1006739467) (lf 12080021511) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 8855364999165921312826) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104534087) (lf 8560117990604973473806) (lf 52232104534087) (lf 52232104534087)) (lf 2040053)) (node (node (lf 12013707411) (lf 1135002772535476270) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1022424877485293588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900403601495359512) (lf 140747421122580) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304358953183)) (node (node (lf 52231030431771) (lf 12482723870) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091067) (lf 140752723509296) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563297027211302) (lf 1153043560733065242) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 139652339056726) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 1153043559793541132) (lf 4899528773) (lf 4899528773)) (node (lf 17114734831) (lf 7010609525898806263864) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797105876965343236) (lf 1106020) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215841098488869093392) (lf 8855473096552094679118) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092016033906830) (lf 1153030365788028942) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114783975)) (node (node (lf 10256524826167014998022) (lf 1144016568860000314) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16577454247) (lf 1044959918186889238) (lf 16577454247) (lf 16577454247)) (node (lf 1818778) (lf 7010483406417541988374) (lf 1818778) (lf 1818778)) (lf 141304224751841)) (node (node (lf 2617548835) (lf 117659287601196) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 999902478013808700) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227497) (lf 8191201133424225517600) (lf 62129454227497) (lf 62129454227497)) (lf 3457327))) (node (node (node (lf 581639) (lf 3473779) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 136355548954736) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1153003977508569102) (lf 1663051) (lf 1663051)) (node (lf 132507192074417) (lf 140750105477180) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81604190059559036492267526) (lf 95666437472286) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174686353) (lf 1022424876948422668) (lf 16174686353) (lf 16174686353)) (node (lf 16376332484) (lf 8559982885914686996500) (lf 16376332484) (lf 16376332484)) (lf 136905641238713)) (node (node (lf 5972959257) (lf 1117005966212005966) (lf 5972959257) (lf 5972959257)) (node (lf 1515701) (lf 1022425977802244128) (lf 1515701) (lf 1515701)) (node (lf 140202833862871) (lf 8191210135125922136086) (lf 140202833862871) (lf 140202833862871)) (lf 3211529)) (node (node (lf 6641602578041397330052) (lf 131953073193006) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248542897) (lf 124809065988176) (lf 17248542897) (lf 17248542897)) (node (lf 909421) (lf 140748226527264) (lf 909421) (lf 909421)) (lf 3522875))) (node (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 136347495727134) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 8191075022739054264334) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 140750642446404) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 918828890909671468) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 1022425976594284558) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 828743700665794580) (lf 122610110881943) (lf 122610110881943)) (lf 14020088513050675347516)) (node (node (lf 102264984453258) (lf 131950321729636) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 140752723410980) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589619360) (lf 7305631313796454940698) (lf 140752589619360) (lf 140752589619360)) (lf 3178773)) (node (node (lf 15503515811) (lf 113262180548666) (lf 15503515811) (lf 15503515811)) (node (lf 1153025970560958624) (lf 1152999579327774732) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1859755) (lf 1153024869706203172) (lf 1859755) (lf 1859755)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 13825245262) (lf 15637749925) (lf 15637749925)) (node (lf 98531217785703672605851654) (lf 7969840193544191967244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399170220) (lf 1153022671488221232) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1812062219) (lf 12483354682) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 927853680135880780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 8191201123528620867598) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007221)) (node (node (lf 801725406134829203) (lf 927840488345157684) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819308723) (lf 1022439171136667668) (lf 12819308723) (lf 12819308723)) (node (lf 16711885015) (lf 5903651740395191353366) (lf 16711885015) (lf 16711885015)) (lf 140204310257855)) (node (node (lf 52231030431759) (lf 1835038) (lf 52231030431759) (lf 52231030431759)) (node (lf 12685058221) (lf 1022425979412856888) (lf 12685058221) (lf 12685058221)) (node (lf 131407143297191) (lf 738678305187987488) (lf 131407143297191) (lf 131407143297191)) (lf 3227941))) (node (node (node (lf 106501) (lf 3359083) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 16644833400) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 666610815545278478) (lf 5436416069) (lf 5436416069)) (node (lf 16040911055) (lf 1153024871048380472) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787531) (lf 16107233392) (lf 112709673787531) (lf 112709673787531)) (node (lf 132503030849709) (lf 1080987070233444438) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 1153040261392826382) (lf 62127843418129) (lf 62127843418129)) (lf 2023655)) (node (node (lf 14429659287) (lf 112159112331340) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287270054) (lf 1022418280818081818) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 23354646604) (lf 8191075027137100775446) (lf 23354646604) (lf 23354646604)) (lf 17249050849)) (node (node (lf 12013838499) (lf 131952938975276) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 104460249071678) (lf 12819325103) (lf 12819325103)) (node (lf 108807751456828358694338600) (lf 1153025968949411872) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 139654620758136) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679563) (lf 7010456380421731205134) (lf 1679563) (lf 1679563)) (node (lf 1153054011731837160) (lf 1153049060572987452) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 783705509597364358) (lf 113258757996574) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482931) (lf 124803965747212) (lf 1482931) (lf 1482931)) (node (lf 16376168596) (lf 6936696429023057936404) (lf 16376168596) (lf 16376168596)) (lf 136904835801273)) (node (node (lf 12416393367) (lf 117656670470230) (lf 12416393367) (lf 12416393367)) (node (lf 2039993) (lf 1022439171941974048) (lf 2039993) (lf 2039993)) (node (lf 17114587343) (lf 891795194960723990) (lf 17114587343) (lf 17114587343)) (lf 3326217)) (node (node (lf 810742502202318980) (lf 102266661453876) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 17248526521) (lf 17181728848) (lf 17248526521) (lf 17248526521)) (node (lf 811083) (lf 747687703466000420) (lf 811083) (lf 811083)) (lf 3457347))) (node (node (node (lf 1187973) (lf 3539327) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 1008918478394589230) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 8560027918612425900046) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 140750776565830) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 1035922481221517356) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 124804099964942) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 846758099175309332) (lf 122609976533143) (lf 122609976533143)) (lf 140754468897004)) (node (node (lf 52229017165851) (lf 139646903238756) (lf 52229017165851) (lf 52229017165851)) (node (lf 855787295844221082) (lf 91266109538342) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 811043) (lf 1153009475872096282) (lf 811043) (lf 811043)) (lf 3293461)) (node (node (lf 2751782949) (lf 126456320278586) (lf 2751782949) (lf 2751782949)) (node (lf 5570617411) (lf 1153002877862707212) (lf 5570617411) (lf 5570617411)) (node (lf 7584194661) (lf 999889283538616356) (lf 7584194661) (lf 7584194661)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 138552290541646) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 1153029266142167052) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584210991) (lf 1153029268558086192) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 13825531982) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1080976068271964236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491847) (lf 855761999895183374) (lf 131406606491847) (lf 131406606491847)) (lf 8121147479)) (node (node (lf 1243022086067363844) (lf 1116991672560844852) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16577454265) (lf 1022405086409916438) (lf 16577454265) (lf 16577454265)) (node (lf 16711950553) (lf 7305604289999667413014) (lf 16711950553) (lf 16711950553)) (lf 1153061708849987774)) (node (node (lf 158331889238040) (lf 16643981342) (lf 158331889238040) (lf 158331889238040)) (node (lf 1135011022429913260) (lf 1044959920468590648) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8781695141208057757862) (lf 792721500716531744) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3539307) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 16107044964) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 5903633721598635327502) (lf 7047094345) (lf 7047094345)) (node (lf 16040714415) (lf 1044936275599687736) (lf 16040714415) (lf 16040714415))) (node (node (lf 918813498284261508) (lf 16912449541) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686383) (lf 1080990369439416422) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226540220432) (lf 5903633724897170210836) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 13872496543863466164312)) (node (node (lf 1677910037) (lf 1135019265209892940) (lf 1677910037) (lf 1677910037)) (node (lf 1107989973884518550) (lf 124804905173018) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364418591) (lf 1153011674626949142) (lf 69825364418591) (lf 69825364418591)) (lf 17248952545)) (node (node (lf 55528894308389) (lf 98967723868206) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819341497) (lf 124807723843652) (lf 12819341497) (lf 12819341497)) (node (lf 136905372803273) (lf 891800692518862880) (lf 136905372803273) (lf 136905372803273)) (lf 3227961))) (node (node (node (lf 204817) (lf 3219847) (lf 204817) (lf 204817)) (node (lf 130303739076749) (lf 123158993141790) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 8559982882616152113166) (lf 1663115) (lf 1663115)) (node (lf 1153054011731804336) (lf 8560289153779092930622) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 927837190347636870) (lf 8926298142) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1532083) (lf 1022399588314824718) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 6789140490831622602772) (lf 52232775721031) (lf 52232775721031)) (lf 9187586568371679461560)) (node (node (lf 14563877013) (lf 1144031962022789206) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 1022418281489170468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025179297) (lf 140747555340310) (lf 123710025179297) (lf 123710025179297)) (lf 3260685)) (node (node (lf 88859811084653856798556166) (lf 15033860148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12416589985) (lf 17181728860) (lf 12416589985) (lf 12416589985)) (node (lf 1958125) (lf 7010591500505180471332) (lf 1958125) (lf 1958125)) (lf 3260741))) (node (node (node (lf 1253521) (lf 245767) (lf 1253521) (lf 1253521)) (node (lf 91277957880799342247591950) (lf 9371873826633658515502) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 129756131049612) (lf 8560036925811680657422) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007157) (lf 127550328897616) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 1144008872278605868) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 1022401787740766228) (lf 103915996995733) (lf 103915996995733)) (node (lf 999917878962077846) (lf 1153024868632461332) (lf 999917878962077846) (lf 999917878962077846)) (lf 139104597409980)) (node (node (lf 34636831121423) (lf 1144040758115811430) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 1044959919260631078) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1153022670011826202) (lf 57731139018789) (lf 57731139018789)) (lf 3227927)) (node (node (lf 3288670245) (lf 139650460008506) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 1153006176397639692) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 1153043561404153892) (lf 8389501029) (lf 8389501029)) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p29648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc7ab896d0b76401c32c81d9054209f2792c6310cb919662dd862d0cb125060e08dda8e0f1bbc79287068feb212c3fa49118bfe15c434486e5007e01144978f311222089416a835f089e1f1c437882110c216043788467090225023a5c74b0f8d3d663728f590ddd3cc64978911044a0b541af86251e61209e17b87b7904e212c3db5017807e010c15b822704cd1ea641288590f513fee3488ffaa02b17ac32e4fe9887a3fa27fdc04100860b5c7fd501383ee2dfa7f4cfe900d540460358fe90165403e1ab83ab066d4036317871ca01700fc02186590bd6099a804c68f2001401e316859ca00b010402284d6a00718cc15f8658a0030d5c35686da905b20b442c87f29fff0b7c19b4ffd9096209a7fdc35706211d96024885d0eca03427fcc6210b153fde3fe88410f1d1d46428875100d53f06400819d0fa61e42260c4c11f8201aa7fac82510b2219a404c851101214427f9c28903e53f467e98fd10db93fc6402877b90ba1dea7e8c1611fa13fbe0ce8fdb9fb61dfa7f6c8070ee3217c3b84feb887214427f4cfd50e9d3f9e40488511fcb1e340d24f15820a04c23adcf150eb53f8e0298055067d213642c884d0cdd3f8642888089fbf1e247eec85d0ec93f6e428878c9fb30d5c36e4fd78ff23f5642f875a9fa7058c7e8c10101153f3e0298055067523ae1c2838311d53f361ab86da9f971d6c42f877c9f93149436e496592c625940454fc78a221d4e035875310153f067e087509f8b10f40a7851109863f0e4048fc190a21fea3cbc8510f2d3efe0b2808a9f7b0b3c166808a9f77088c1c283629f730adc319829a9f6f0cfc19b811102ae04ea7dac1ff03853ece1fd84ce9f631abc31a871c9f5f1f543e74fad856a0a5a7d5c2b5053520be425882e9f53152c2964f318bba3cc43e64fa78d660ecc38e4fa58a8e14b27d1c4210b351c1e43687c70dce1c1c335835e9f433b2c4304f9f8c960a8414b47f190de1fc2799c5731e653e7635086210e093e6e07d80d89f3317b42994f9784623d1a7cac4130b153e4e33a82e5099e101c01a4f9184620eb41c78ea69f1f182c39a86f89f1b13dc19f4f8b9d5a3d1a797c2df1e5d3e26225808a9d6f3ab41bd853305ca0b9c75b4ec58df61bf433a8ec48f0b21743c24f878f1e3e163a9806a9f071e343dfc8510f7d3e0640687c3903e1f0a7bfc60d0cad3df630d87049ef718cc32e483d907a17727bcc6930df53d6e307845b1eb53dde29685f106e93dd6358871a90c70df417282e71d6e14d23a4c74910c53dce258864c8e971d2c43086ee9ee319d4269470b8dce1c2a11bc23702da0dea7b7c083010e06aa7b6c4211d153dae313870a9ed3115c2964f6784563a9a78dc06b1e360d327b2c1eb1e9d3d8e34984d29ec318447474f5f8d7214127aec3b90b893d6e31885f29eb33ce47abc6e70d421884383458f8ae6163a7a8c60b1ea13d562bc857d03e53d461c78f50906f1d2c41b85dc9ea71774430886f106d3d4639a86930df13ade22f8eb69e9f02a40b58eb788ba00d222cc2df1d6d115622c845500693d362d2858c9e973cdc4394f498af615f401a4f4787560b7c1be4f458d4614ec3824f438c221bf27a0c86310ca211279fce9110853be630a8ef89e7b186c79dc6e70e0d3ce6792886c9e6f21644164f35844a09f241cc8390bb93cce209858e9e63212c41e4f2f8bd63ada796c5550a593cae2f4852c9e5314e429647058dce1c12793c6930ded3c9643788609e47212c3d74f2181be0374014807f02753c7e35683570dbd3c761a5806b1e371f043a9c8410ea53c66171867c8b270fec212428d80aa164c14681f2862b010c10581b303a50c2e1858675062902f601f825901793c5e3b88f1590be1e2a789c0eb03353c46087867c9e1f0b641ba4f0d8d7204ea785c2d706713c2602082d705c6049a745c6b71d153c1e2b0865c9b5313b433e4d9d9b5236741048da09b5308141038da89e0b01040ae808a8b2f15e42cb85f29e0706cc0e84f018d2e0c3a77fc05707fa114c2114db99b7210c42178dba9b7336fc21b8db89dfb18342e3449b89360ff42114efb888611e277cc22b0be53bde22985f28003004400084009deb0154107808a9de704340934ef1840a0d1a1b9c16f06e63bbe29585f29ddb04340ae81269dd7089c30a8ee988ae17ca773c057088e022a772cdd50c8e372a771c3cb078e368a770c25b1dad3b7e0868305024d3b7676b80bf1db718541324ed986d205ba76bc03f01793b561e483df07c638723cac85f0f291f9642e87e49da71a9c768c63d076a1c72767c51f0ad13b362a48eb0895f18fc2574ecb90de1f1a0f3c2e106a6079c19b4ec987361bfa763c5f10a690de6115838d06f13a6e2b8868b0c063a6a762c5e506e93b0e30986931d830e6c37c4ebf85b20c4a75ec6b90cf93aee1ac830e9d730b7c33e4eb787560dd275ac68d1d671cc437d4eb188b614b274bc5531d2d3abe1bd8ead8be214ca755c4570a653aa63448607070e1bba753c2df06e93a9637387090e16198c2e786ee9d4721c43e4c8650f913a3622d8e8c9d430b541af4e9f85be3a7611883749d3707042c24e998eca21743fb4e9788b614d274ac5dd10e220e643288389d271a0430286ee9d2321bc4364e8f8d261bfa746c5530a593a2e2bc863903e216822e2c6b30e41170e2e180890b89) (ReplayFast.packedGroup 6 0x1abc222844d0b35413e31a86af0b42166c10885cca09b05c46a9504b9b96370c2458c72a0930444786504788021f8c03550458d061602821c7fd10a5410620484cea07f37346e184e31a7540f61a0830ca077028406b50398d1e148c36e50378e92215281ac21d0b8d40ce3d8874ea0630574093502f8142037a816cf11024d40ae3a787b1056140a610481fb10b1409e3a28766a0471a44187501182661dec3a3500f81423e6a7fdc0a101b13fe6088816e9fe7114c2524fc58a3e1b8215ec2bd0572022a1b3c2d506cd3eee30286ec9f6f184437b4fb589d614a27cacc7302f6313a7c9c21303ad3c8610d85c69e2b0b1c161808a85671d3c3d882b29dc708941b34edf81f6037276ec2211049129e2f484a69db30fec213412b825604b43a1874685cf0b9c7c944c1809e1302750c0372021029602880a491ff0b8c47f486f9fc63eda432c03f1db9217e0798fc490bb1a947ca48598ae63fea42bc6e91d4121460258f14909f15cc7fc47b38c1e1eca425c60f2045212602a8ff290830b7c807483f8dd23eea41ec03b1f6920ee0298f20906b057476f483387923b8a415c09b1db10d8e37483628b0315c42c0458b8ae6162a0e2c03b0389071e01d81c6838700ec0e14401807a1002201c03d080502c601b80b0815b00dc05640af806e02ba059c037016504ce02581328263012c0984135809604d2097c04b025d047601c811c819f012406740d38092034a068c04901a1077e02681de83c301340f041dd809a07720f2c04d03c9047e01c811e880b00f420241e3809a078a08dc0390235105e02784168833013c20c4415809e105220dc04f08351c2637387088b1b15cc2c6482390ca208a3fec86f1055005e42080168fbf21043ef479990821e623afc8410ebd1dae420876a8fd721043fe47e990821faa3eec8510fb91e8e42887a28eff21443bf477390a21dca3eac8510fd11ee63ea87b88f5b1f543d64825909620f21fcc84b07f1207e42588489033216442b47b590b21ed2409c85910491f4e3e988188fc71f4c3f1480f8fa620d2401c7d3101d20063e988008fdf1f4c3f747db903e20ca3e8c81f0fa11ec640f87b08f4b207c3d2479b903e1e6a3a2c85f0e891f5e42f88128f3f217c3ed44c590ba13123a1c85d0e851d5e42e879e8cdf213c33745dd907e17723aac83b0bb9131640184c487f31f5c1fc406b8eae01aa3a7c75500d51d363a7806a8e8f1d3403540178e8e005a3a2c745002d3d3630c85731e993dae3738f6a86bf1ba41af43678dd20d9a1b0c6e906c10d9637483648ddb1b9437646f18dca1bc2749c6e51d251c36373870c8b0715c42c145858ae216127d1c0511f450b2e30782ca9f3701447cd50078af2401a80cc60d20313ee61138fb8a043155c7584f0d80a63c32146c20d051902f607f80bc8b27015c2c94f458c4e3d1224dc05709353c0e1058f029ddb01047764ef380823bca0f9c05503e5109e02b84268857015c215442580ae1092211c057084510a602b842883a3010c0e840c3807e030a05fc03f017d06e62be81b8824f010409340db80a2036a06fc05101bd16862bc85a08277014c09d40dd80a2037206bc05101ad036602880d8818300fc06040c5807e03122cfc5790b3d16762bc859c8b3715e42cd41cf8086073a0ebc04303ad074e02181d283ab010c0ea440b808a102a754c6e51d5123b602188eca02f183c80b4f5580aa3d52769c7271da5407e120823d18111d0e3a18016898310c426040a581ae028c05285f2a03b109c2bd867ca01717bc33e4ffb8c4216327e4c6730cee1b627d1c0a501b13dee11883b705351f3e2bc81f10f9d3d6630181c1048925fe35586310af216ec7d149778afa17bc0e98266925f1a3c7e442cb85963c92494cca504ee382a371c6ab0d1e145c36e46e18dc219c4371492382b2055c36e49118d1e19f247fcfe3005e04440f9833e91db01cc01281d291d31a3c29186d88e971b943a548b19d222082036c06d0f5f0afc7bd406d9ff6230481087c700da407c3d789011232244c49185ff0d0e0894383c3a50e0d1ebe46090210f8e01b43d7835704760e7c80e47af910e407c81087af11620e941d188e49163407c49783a911a11ebe80f902111fe1ebc458406d9182408403687c7807e010c1bf87b311d6244c1c388ec8f670b24136406d87424084474860700da240448c891304421a1c1d989230e0f18a432cc6e50e0d01b61d086e500da241c4948ea10f8e21bc4308ea880db1ab4344860707421b940e0806d12060b54111835f0f8e21bc34787b280db070400c807700da035c1ab801d008601ec4888def03e60f0432c4911808631e480e83c11bb209dc6ed48e9a042244444683a1204222c41d087ae91631a2437288e911da23d475085ff0e951ebe810803f00860b2413386590bde221c35686e511621ebc49448b1916217fc3448f5890db21bc4368f56922324441d9892292230e841d988ff92ee23fc164900b0cb2168c488897ea04301b403d801d20411ece2b888210f66160c17b85a306821b6a812c6870bfe1bbe37286eea0470b241158266a0431ab416f900f03e616ec804501f8d4e40323d5c84b0f5540760208043203737bc67f82f11c6d406601f804509053cc631884ac9d43089475047cf8b761aa480347af8c52089416a835f0f9a1f3c42587d50f5e)) (q (ReplayFast.packedGroup 6 0x147c4e885ab0d7d47968f285a5139547961ff8eb30b02272a8f1c6b723b215e475c51d9a3b227248ef91e19d9a27128efc541131547762d686bea3b70bb42c151d993921ee44e991d90c361c1443887490cea0eac83889a51d521a5c4df51d98d361a3c4e850bf871e42fc74751d786fe11628eac3b31f61474e1ff8580a3a31cec2dd9000a39f21cc40c86bea39b08ac1c68458a3970e5c18651c98a8e14ba8e3c1f3066d215642a8582a38b151c7b451c38f72274a8e0c6b9067141a622d9068a37f1d7405651bd90aa1afa8ddc6bf2086162a3dcc6930f7146e679d85d506bd1ee639b87b8a36f1b0440c88468f731ee44e791b58c163c9a8d9c62f1ee91ee637d8fb7138617ec3dc89d11d660dfc79385e30c2626944e585ad071e27041118399137e0b540e0858310423b2c1b291b182ce14ca8c4d0e71e751c6e2a5871aa11f085c0eb47b98e5e147c79386fb0bc217d4309837f134a272c84789bf0382133c4e58eb307fe1614269882902321ee417c82d3231146be225840aa347104c7a2853b10ea1fd4249518d8d6644ba759d1a3231a274c4e5868b137e19fc1cc8eb2a35b088c1af51ab844626928d4c5a3234f0a8432551a3a34627428d2c6b70cf9468e34189ca8d9b186c34d85ad0d9a3cea8d0c26504d60b1c05f519f8ae2272a8cec45d081540f643a88731ffa20642c186c1037640f28cdc6790619464e8c98874a333151c27e48239046211287dd0fb10e5465e2d6858310aa1b028cac5ad0b0121564118854a327207c32551918d120e0c377518f9e7e1c128c6c6871395462e22b8478a3131ab433e46cd9e7e1922363c6cd0d8e19f28c3c1852229436621384231dfe43628c2c1130cf9452e04c80f71dae02fc88480d708a618fc8a551838fde1db28c0c153024e1a5c7868f090cf945fe11781ed22fb18e414b517b82de422c06b5179a2de1d1a894c1592251120e082811c88fb177c2f4847c88f7120c2f1847a9f8303cc7e084baa2ef04748bac3470f861dda8a4c42f07ea046c8a48400a2e716240ef517181e61fec25d8485221145be3ab81dd04de035a8b6c03701de1d1a8b5c0eb006e012c08291698e9a1dc408d51678bca17c423f516582c203e47c45163805e00ac0b751619faa02c411d81d69fcf01a403280611fce143277ec6d70b913bde22385951dfa3bdc21244ad87ea1002253c4a70959457e31a8720a2bb10043f18762a2b7172c8acc0850a51455e03f8528a2ab04bc00981dca2a71acc38f5151888e10a28a7c67109a545362ef85e908fd452e30a9098a2931f8c3bc514782c614a2744c6471d11451636b85ca8ecb025c3b25143886a1d428a0c2d721f944fe35b863903e2167289ec5e30be2099219ec2010076012c0a18f84866b0cf433c8334a27706bc02f80610f4a1f0c3cd81e10692169c0e351398a521a3c354867ca26f131c33e5135822a19f2899c105023544c608d90db10a144be16b867c836f06dc0e9512d8602049a3b0c06700c601a40e1879b0eee1d84895c11d001a02b2894c4f30275449e19283190cf94496195867ca247433c08d51218d72140288fc107023544763b5881ca2370e6c7475119813602fa88bc1e10eae1e4a88ac08f01a202bc889cfd50ecd444608e90db0261443e1718034a21b023c06944bf897e1da2885c1690f0a1d62884c09901ee0362883c67b0cee0cea882c6690cda440e79d91019d460d7a87fc21303a543f635683369f1301147c450fb90321b0287cc66b06bd43de084812ea1eb039c0728d9ea1e7025c06850f181e603a463144bf8efe04ba25cc4b900c612fa877c6b70b4143b631482250cb12dee5e38b7b0b122f6a875c6a11eae3d2c42750e9844a0a0276cc4431db1439e40c8872a1cb06bc0e150e384aa074275ec2df1d7943863568910a1bf03e406e50dd823a436e3b8877ca1b318dc2f950d781ee031286ac6290e19434e0c28c68a1a30b7c19c4eaf85be3aba867c75f0ee943367f88132a1971a6c38443958c260e5437c50c98d5a4242863c1f1067d4316088813aa0470d4481150c38d660ee438e439387261be2847c6ad211d430634b867c9d83184c76050bf871e42f62f28458884318dc35a84210b3542ee22685cca17307043458582a16f0ea438450af875242ba85ac34f21670b5c78050b18706215a857c6290e15408e16b9022a12f1ab484b5071871a41c2856c6950df142ae2d18582a1531b0c1a08338a14f1acc76850a58d3a2132851c69507321be2850c2e103e5427e1ab86e2a13b0b5c1a8830ca137089c14d5099844e17ca84bc68f1fb1402e16c900b1e1d41a631b9068a11b1a24303908ca12b026401a50798c7a41e2845c3ad2115424e35590918d22423e1ac86dca11b0e1c3784edd8c563b72844c2a12111422e1189066a113033431582809f0f3e1c0cd4ebb8d223aea843c5f104d1421607e847ca107020404281aaa103101c267507f85b20c3a83ec3cf0e4141ee12e85f2a0f30ed439050778ee21d3283ac3930dfd41ce31f85f285cf3aac0b682e6a0e308ac1ba506f8146037a836c22b20cd41ae0e58264a0d31084252506787163c3a832c52d0bc63c9a831c6af0c6a1c6a830c5a30b35417e1d68e9ca0bb168c206859aa0b73ce437750598c72166a82bc1b7039d185e30b85f2a0ab0fec21150538dde3e841b050518c6a) (ReplayFast.packedGroup 6 0x1004938c79f0fcd49be31d872085231a043774287850e0a442f9526d810a021c2ca85caa4d7112c2e6526982b213bc09d52678e9e49963e18346a4c7013421a85890e9e49863d281e0a43f05040848171243d497e0838fed8296046c7f6850ca4bb12747d1525b84020d1a92cc4a10845495e2508ffaa4ab145c34784d4a26304fc08281892261494e86d811aa4a3067478b811aa49f110c2509054a49b00f421c8f84a497025c06752499346263c1d2898aa24b138c5974b9581d602ca5afd22d22492c365868b5f172a0bcc584524781ca2bca922c64716a1490e1a8921c950f1624543523585de052408e5013827e2f06082812e954f16945534b6da46a2f0421b8bd496bb2d748098b6ca4830bcc872523f8eea046a91ec0f70132035a90fd21f03353b2630986731d9109ae021803f04d548de7c286bd246d48ee0759239812202b287fc57d21fd2d8e07a80e715e52c365b18b0d05da2c0a5b1c2ef05e22d8a91bc7c106912d7610181fd16b948d621f843b177948ce07580f315a52afe55f8a36a4631d443a6875d22571dc4895522f9412169c503522d804201bc05f522b860a48725bfc09901b52dc65b88b8b03f22dfa5b8c20703fa2dc2905c445241548a63c08130a44f48245f146cd8bee1b32904c579241148560988ff19fe21432904d209242a48962d585ad1479488e0718f84a3f7054c8fd52218eb6067290fc7890ef604ba90ec57d23fd2afe2bc8a330b4e28c255ecabd157616b455f4abd8b4e16ac55e4b37966e2ccc1788afea437013c0258b28a43302fc0148126a42f47dc7cc52158af2484e52385a7147d48462be920f842e074a906c7db0e9d482e2bc857b09d6109a446c88d1122022a7e7c6770cf63f3a8fbc04123ed48262bc92079482293c2d28a48a40b01ac3f18404a4073bcc7cc50338af201d403985c6855f40cc1575201862a0a5a8ffc21503a547e65a48b4305e22c028fbc10d224b026c7a4501d8af225d604380850b8d248630d869b1e7513ee02584fb189d1d4e3a9850c92371d3c3e18ef08dc70bc42ccc127187513ee0268c8115f6013c65784fb0b3244940278caf009a320427d8595197a16648fb8afb0cea0c8418a8c9118f2248465b9137099632b48fc8c3a89f747dc0268c81009e32bc0298afb06660cac1908c91123613cc27d86e3196e0c5480e8c79124232f248dcc91009a32040278caf1db232b44ba868f062a31e480e8cbd124215fc65b891b099647f280ec21123fd25d60278caf1db232440268c81203a11142239039196e0c5465e8cad12ea31e28ffc4470b91248634789750d7a32b449084cd23fb0bc461d51fb8216049a8fbc697009a320457d91f692eb1af42bf8974a3f30bc42bf891a89f713ec33e51f7866644928f7cf0d2249476661d82f11921475e0d981cea32b1a4c7db50c381fe3b5a701c27b1c050dd6172823506e90b9e1738eaaa17b185413542e7803e0b6433a82e7080e135c797c15f1de53ade341919493a71a9c8f746f98c1a198607e847e872b03e481d421fa3b2273c10f8395138e1be44ea86610a7e262a330c66113a60e544e3821f1d661a8c29685f108b6115c4e289c30c4e18148eb87b892ff115c29846f98c5e3d722b6c23707be1b8228dc51b0bd2178c2b6865d0cae069c75b4395a3b2273c4e4821f0a261cfc2b24393842a075a10fd1d9139e42f41ca8697043e274c3058392843f087c4e390c313aa0e5437c89d10d360b64797897f23ed424e16c90c09e5f087c4e390c313aa0e5437c89d10d2e1a6c29c8f9d0e1227341d086b50716402a4bfc38b07291be610f89c7217a0e54335c51721250e564df90bd2186275410f89c723b2273c79789d113960e544d2866b13a6182c346838f0df119ae30181c10d5614e47598ea9070e21a443388611ffa1ed474885831f3a168c4e6862d12fe166c4e284eb0c4e1b843dc83410cd60bda1cacf2f13a242f48ec89cf0c1e0e548fd89cc872b42f479789d1072a274c2ff822b2186275429c91d9139e3acc3108f9d0d421ee443a887106fe3ff43a491f8872b1a341ca51fb8c5a16ec32b51f99d5226943078eb30bfe0b2413290ab846e06ec8554f2f8cc2274c79790c313aa1a6c10f89c70a721c143138553138947de8f989cd0d2e3acc4e591f58bfe169c81e51f38af21ad486050bda3b2273c39f89c89e5f21c43a48ea9239a26923c3c76b0f0d3ade2df8fbc8f73416c3824661a3b23d444e7465f9f7a08de33085df0cbd087e4e487b913a61b948ec89cf1d66221c444854b0a9227544e286271e8a21d4438882f0e9208dc4e184510c0a1bbc1bf8eb70a5605ac0b68f491e5e42f410f91f2a17b0dfc85e51f3a3b2273c8cfc73f0cad087e41785a310ba273431685f3043e467c4124237a3b2273c39f87b913a6115c30682370cc219742d1862d139a21762b9885c846f47644e7860d1d660b3c16489a50c0e3aa437789bf06fe0b6411b8ed708fd430e8ec89cf0e5647644e7862f218547c60aa813aa3df0ebc8f551ed8aaa1c828f5c7270e3947664e491d913aa0ee48ec91e713a947a631d85c4a3cf152c8f2c5c50a963caa8f1c7fd10c1477e434881f0c9147664e48ecd23b13f963a88fe49d731ab475c51d993921ee44e985f923b227148ef91e3139a1a847ce887510e63ff440c91e723ca133a8f3ceb30a0e))) (q (q (ReplayFast.packedGroup 6 0x4dde2ef85e908f136b630f864a992b32546d681791a913a7e1db8e9ea6eb01ac40084baa6e7015c20f8034a6e3056409d517d83e245f2863c6b7218d4dbe13492ab21354db61b68532a6d70a5c7cd829ea6d300b406c536783e60cd2821c69d0c3216ac2c690430d814a6e238929a90c73b1c43153658136030a9b1c83710854d8610e84470b994d7e164860f0cb9466e338919aa0d708a4835423d9ffa207c2c1823d0c954d760f886b7227e0cdc2d183410d8146a631c829723521672787c2311e1d4d6e81780df01460dea9acc5ff0d0e160a9abc45f00694d5622e852c9df3115c77c53538bee16b47fe881f1d6e11b432453518c621524255534f8b5a4d3687d8920a327186c2fb89210b5a464a7cfc639227e07c42d18f9ea697416c856c8610baa42b29a4ce8b227e4d1e2238422a68b3aa479c90aea36f46dc32542f787020bda9a1c38704420a947548f5926831eb4435505ba0b63cea99fc5f90d121a6c49085ad10ea21cc4388ffd10321d242c186c105da1bba99ed1911f4242c28d6c2d5070246b217bc2d504460d7c3e687cb0f561ed434581c11eb20bdc150834107d104ae025812a800f051c0034f8182a23e0228dc73d0a353bde1088ef69d2b1b9c74a529181064a4299dc20124c94ce60a092aea53703bc94d5139a41644e2947c42f251d498e0fe9262a4a3051c9285177829245da996c151265912fe0c284be9fdf04247f74545812e15128d2cf5523494b7e34d92dea54303ac950518781c6461a8b5c14122d546060859180a347189c8d1515b889a456a882c5d3220925de2f08976a64f086c993531d88824c72989c1492625472e1a791caa50703a4941527b81d249ea977c45d25dd49060fb924096bf00fc5af5331828e046a88ac0e32229459610e9164a2e707f48b94efd889a3bf28a2c21d22890fe62ba83f8a603085c99a431f82a60c7a935c21724d543960fb90e49d6f17dc75b514186a2450242ec62310b94436071910ca1c7084c87150f581d243d2878c0f521e140a6350902890b31a8442c4851827e2142427c6a1109d2126106884890831ab44204835808220d24e0c21f138146d607b93308e5f1cbc98047338e6646d293bc09924ed13ee02484fa96ff03dc5bf515f8d5e457a82ac44320a9164e22185929e07010c7814e958ae63a547ab530b85ba4c2a856cecb06bd0e761ce90ac8b9f173c2e891029f1b3a2c0f88f8c9f7f08647df459f8c72167a99bc213039d4cd622585c8a52319c494884cf09e20a72999c4cd0cf94cc604c91090c7e035a997cffb0c7e40ea996c6bd06954cae02581450ea14ca60d781c4a64f194412b82d0a64b178c2555323820e052c08d532182a21d4298fc60f0cb54c760a886bd0a214c6e01e87dd0ea2002e0058400a63303fc973531781f640ea98ace9909754c4e178811ea6231dd408e512ba09e170a059c1732495018e033877100c608ec84782e9023d018e7ea821700ce018c216912b01660ba423081d30066102a987c5df0bd60992986c0a9014e17ca05bc0b700694c2e16d8034a61300cc0e853078a6a4c160b58034a60703ec05251cb85ae472a980c68d1f6d4bfe26884cf0d2e3bca25fd281021212fa8abcfdd0ef60344006812e853b020c8ab4295853a17ac14a52fd8ae6186441b52fb90ee1c2a97cc2b507d14bde16c838b1d754b7696e8478a5eb47344d8500d87664032971c2df07564b8a979c0f91ff54bc61a78f0aa5df00b401892ed82de14ca975c67506714ba607e92e781363b5a972c60d04363e2423c52e386ae0ce2970c5f923214b7e34087b8a5bb185476b847aa5b70f8c36f4bc1820a2f02899c13f22654b66786867ca53f13dc09d529ba536122494f500d8e564032945c4232516109a96bc47125ab023c07180aea5a7093c2f941dd835e0772968c03d086e3e12910d221015d4b3e222808aa507025c94152cd89424422965c4610975496e3f7806aa27311140b184eb0abe44e4213426d85e2496a131c2630bca09b2964c6b70b914b1e0b19274a34b00bc0f982e323494b1607e80bea58703f476b511d8ce20c94187454581d21234068911d0a894b06077846f015d4afe04880aea57b051c0be92ae8ab31ac42ac926ea53f1fec3fc87d51faa4a7c929c43108293fbe0a081711fde04c25e0c13f24a62f0295dc08f01c6034295cd18502754ade0cd8f8306954ad619483310cf94ace2228422a5631e2c0d252af820a4942956c46d08014aae04c80f7017d0c7e085813a862f0c7c18b867ca5533da488c52a7842e3b9a950cfd50f3e4a82952c4bb0ff61fdc3ee8fdd0802004406852a38996449a473c52d015205ba472c8e711ca022a950c47308024a7e00880aea287013c8a1529d8036008c04543078032008404542fb860e0bec33e529b8862122425d512b9faa44aa94cc015001a11cc8ae80aea52f11cc0575295801a02ba949c1270d1e3c42948c6ab0d52109a947c04f07ea411a946c21d0b914a2e31b859ca513051c88f430386063bb204ec09d013e17ca943c4ef24f1001e01c81a50f161e343b88751000e046a7c0c5111f020d328ebc20b23ad4a163c6819aa507122c0685281830a43ca8b4c03922d149fe01c814b087a45a293ec9f513c20e0c521527b811e11bc058527982b2431293bc0f71dad49d601f80fd011549ce21783f5082a) (ReplayFast.packedGroup 6 0x18a49fb53898b5a4e22a4cc6310949525e93287829dbb180c76e54958c5a1cfc7bf51998ce246627c1c14d034a3e0c1a3535188b64d42a49c62d29015246845821ea1cf1a6c9ff90e723b9523e3518a2a9e733ce4385548d87460d8aa45c3a50e1520e61108838a1570b24855948aa1f31c2c38485d521f142be43a90aea917183c987865c8f331e643e04a718b4a29c2a44c34f07d1521e30d870aa90b169442e4e3d879638f29d5d3ab0c91520e3968ed0a9031cfc9af547f8cea19c49c746518ca217ca9ecc04f009a4f62a3ec72d214d51ee2fc858d23c61bb2a3cc3a51e6943ee34d90fb27fd29fe30e861f14fd246e07a891aa41b147c34786dc8b7348342dc4ff981423fe2a3bc72d28e151d630d853f0d461c12a39c445084d08be0f5822f052d51c62a59152a8df0ecc2ac546d814205baa35c60b0e6a3c9a9eec2c927b951a686791329ed715047b551538766454aa33ccbb02f23592a32c6a31ef9518e39d9096a8c30d5c35686dca8bf1a6c3824f8f87363e3a88dc613223545563bf87a322a9517604780cea8b7096498c54598892011402880fb1f7d515e297856728ab056c779545388a611e2839c23120e55146306865ca7b704148b4532d8c064f6a806c67b20191516104932c85cf06342a24027804e0b9aa0ac6a328294f561d893d4a7b31a849ec4aa38bf22a8a85cc603217145960289164a28b11348a250a38c16428a8bcc04d22f147d634391f4a07b1a0c81e48278c0642e40e088269d1f184c747544f828e45a28d5c22523554eee35793baa89b152c7b4544b8af218b432d809d0592430a34ac69507321bea851c735214546ce2d68a448e531ca42a791b2a22304148885449844a0d7a7b9c5fb1ee5511e29694458bc63a3aa21c3fb0815510631884a8a87f186c324543d8c4e325a775c5790c723baaa1dc6050bfe281a8e9c65b08f2168c8e9543982ca0f9a90ac1452429507e34b84cf09a61024a0f543789a6135c28e840aa8271cfca0954358366483aa19c5710c0250aaa18c40b09ad50be0b38eaaa85b1cdc7a1542b8dd218a41128824a8531cdc7bc54278dd2088c2fe8824a84b3adc8ee83ff0a0e133a8eec68323b908f6341823ca847112426b5421843a08da77ec21d1df9507e092808aa6df089c9b7541d87fe135a1cec6130739506e1138633056e0a5aa0cc5010d6a164aa0bc5ab10b9400e305873520055056313853b0e19504e30687aea823092c12b85f2a81f117c05f540d8c1e1ebaa05c5cf20b5502631f9098847b16b411e5373a6e616827d5c63d1f55501e2fc86eca7db01fc168505da7da24820d0c4510c924174249419f833e017c0d041ed845e07b2a02c22527d546f62d691bd1d6d500e3748223192f114464b54018b56162a9ffc69b1ef94ff62bc85c317c51ea63d48f58a7f7026c96242f985aa0be29fcc3a512411ede0e090b90f6e0be29fbc3a91e754fd61d391aca2070e94314822522054fce1b293f19d9620829f7c2d7069e0cda8f6c1d920853cb68f685e91e594fb643887c923594fae3158451106d4fa60cc83ee9fb73f6c09a53e78bd609a29f2c62925bd4f8e3078266a7c3117429a5357a6aa4d5c29653df8c4e150438253dd8c1e09a27bac2c90c1e3ee41138f74a7b7169c85c53d98c42163a383c3850446181c383534b85aa173c9a59190a7af3a7c1ba81f2957716b455d491b840a246a9eac227056a45f29e9c5f710494f460839176a79f0e8c99e53cd81f203629e5c101041a0b42806c6731e060c32541c6b32019030e0618a82a21f0b848874f75a21209a2544cf2d0bd23dd2542ce511cae1af471b426b8be2117422f826b0069030e54484b11509027e0619365013e14ca391c60b0e461bda9e4c63d23d949be2ab926ea3db1ac48f64e958c423a529e3c6291e754f167488920a00f1adc80353c3841607ca8dcc61b0bf2416a882c6331dd51f2e3e58873237117662ec91048163023c07180b0a78305b40b58f48a72f4c349cb4f758aaa3dd29dfce551936064c6a653bd86de17ca86ec1d90b193a76082813f21b90eee1dd8e9ca77718d42cd50998c263b2484c4f659eca4daa9dcc60d276f115c23f50a58ae642929dac7730ff54ece04e80c2a76317b433e53afa61619f28d4c5a30d2107b60f691a88d231ab434883510dbd4eb621f8750a75712242c553a98b4644fa9d3c05500ae16829d2c5f104cd4e0630c9380a747282c8e28a289faf3f5c25d53a1836607ca2c6c6190b561a742c6539f81a23f7e7ef819ca44302440759220a1bb4374097539d8b561a74360537f85be4dfa9cdc5a30dbd4e6630e864a8a63116c2a48530a72f44d40b7509d8d2242729cac69d0b154e4e2b9862310494e4630e9388a71f07c419b538b8b5a4e2a9b0d13f26c23a2a14dc31b05354e3604380850b994e2e2fe85831052204c3d68847048a1754325538989621922411c8230c911d564098754a70f18d4357859ca70b1d448b85383808600fc1314ee98c7a0ef42e2446588ca19324bfc54b12fd36be016803102dd2a8e2fd85f71545352e3068ee89a5b0dfc74f40c181fe030264bc6091049319e6338d2d032636ba622cc971a9606046224c9782fa05e464b4f738c3a3dca9c0c5ab0c954dfe1dc837d0bd63d729bec81f0c99465e2fb9196a6f717dc2d68eb71046192a9bcc0ff0189)) (q (ReplayFast.packedGroup 6 0x540c5df8b1f142e286444f91f729562c04081813f167611242058461226645a43ba81f50b521fac5ac84bd0c86171aa81c0e9158a023c2388fd7015d539610882988ecb03a406385e70bda15e42c98ed9090a12ac25d84f70fee54143b2529d97c6517c5eb51b18bce178432d83e50cad4216022857b010e0214038807f02c6102ca0f90849e0f03f402286770bce17842bc844b167619540ad81ab1e0e40d4a6785c2a10b19cc20484d302b64a740934bd38ac22f7a5e5cbd309162f2a7e8c15521892efe029811129552ef60b181aa96bf15ec3398b5f0816134c2f685e10abe058ca97847e8cab040433b85790ce6086c79094e90caa3f4403881ab07be533a5afc673275d2d3636885c2967719cc2694b2782b606aa587c48d09222f12567c5ed159e14b2576d11301592b3ea8c8b0f17762cec086950315da532c84285ed0bc2157c9438b4d08f22c9c0bc8b5f159d2eee2f691b0959f2b3ca818aed29962efc9058bbd29ca2eec2459114aa070144a8c9503161d3fbe2718feeaa6740d490655318cee014c02b8502a12b014484a434983f60d22842d085169a546458785ed0a66548c576810d2a4a19cc4cb8179164e49a42675085aa322c3c2f685332a462bb45df95250bce1784339815b099e06ac90580fd210a2eec2548bbd29ca122c500552f81fa06aaa96c3d50cee19cc1ee86dcaa07540c7cc4abd8af22af2a95c10b1e9148be2bc922eaa53042c934552785d247ea37fc6730dfe0f7437b55258bda14b2a91c0512a05548607c81aaa95715f42bd803f29553d56106828b1ea9547e3c687bf04db0524136551d811e02b2a8dc28f2075546608c95178ce6135a9e0c0f3033943fe02681fd0e990c3e33d867327820c3c87f55158f760d1aa89c0990179544639e9000aa1f169c2d28a4eaa1b05e45705505aa0a542e0b8817315bd54263258f411f59541e2bc873d0e7e170aa82cb1f030a2b8aa81c0410afa15ec050810d006954064f594ff94b20e0c4ff54fd8a3e3f22a7bd4f7178953d6a7a8b4ea9f712142c954f9843217b42f0867308fe134c07f8f04a9ef2f542c48b78a9eb2d142c48b5897872f8c5e1857f16dd53ce369821d0cee15e433990351fa2538aa78c9bd29df27fc1c28a58a9db1eb412453f1a1724fc48d654eb889a53a610d8662a9cf15f49d854e5959e11c45de53358af2087499a54e38bce178432d86d30cb953865628b47047e2d0aa4fd49f0d81537e10881f2a9bb113433154db886245a25b5c0830102198a56bcb8916d608fc56b4f7b857e3deaa6cc39707e1535e2bc857b09e6109aa6ac6bd1e39441e33b867b0af215f419c8849220d534e1789176a9a300ec1008fe4a99f1cf490654cd81e23e0a558c6190c3a2ac2a65c673099d532607b808a971f2dbc5c7823f15b5531e1088f54a98b15e4a61c0830102171aa2fc647171d515e33b867b051e0a2c19b53c18afa094c9d8c21303a149165ac9245168d4ebe22484d2a74f11342e3532594ae29142d38a4ca0171a5c805471f8a9e1c7a953ca4d14ae16ac52951e5828e066a7bdc6331ef547262ef9324a3330e1c44645bf8b7e1704045502782de00ac9ab4ebd996a39ee2488e7695833a1473d848b19752ade39a86f6955718c402b805108a612a2554c451234529ae313945e94cf18d435793a694c718c42f1865694bb18c422d865b260612a241cc6071071260e02192a691c700c42114863823a004c0e3450594ba2aac29c886314c628d447185410d721414766852d26aa25349d78a8e8a0b014c02b850491c723844718a6314ba14e416f86b913063af49e093b0930714e453189831469298e5558a5d10c6298c55b853f14d5298e52e8aab10c63b344c2c9850a7e14ec531498594ce1504554486390c629cc8138ab890c72b0429c886313071a5c54748639306261429c83ab1d7a4f044314a8f8a5a144c8cc8a8f09a1409e29e8ac11d9a2aca549d02701a129765488aab15263b3452e51998a26515a547c513239247148ce808708863bcc8cc84d294bb2a3c2a08a5c95570ecc79685391556530c29e91e5156d530e29c91e514d52aaea61853923d22aaaa61c53923c9530614380a4a73f023c9cf52cf80ae4b3aa5fc63b076617127c6c2df03e23e5c8638f8d066e52f60ab90c4a9770e64a1454b9870a088c1d294b78c521962a5ac73729670e3c7bc548d870e1ee2938d2710831522630893b6a7a73d5c7a588588e1b0e5ca4446a58d4614fc38646678cce1bba311c6a50c454ebe34b85ed08be4eba9d8d3b10a6907be0f790ee9ea715c49e9474b8ae217fc7a9902486cb1d2c1b25101844a5232331c5790b91196632c86630cce4402331cf3b0cc619627d6c5f90ddd16762d0859d07fa4d1a7a3c2271f593b1e7638f46a9630b7c34b834f07160c32a57cd4d02f2326a799d1fb0671188e3118f32a95b084419a4fad8c7a3eb2a55c09b006942b61d385410e19173e2e7940b215a1bbaa54c69700860104188436382ce0d8aa53c72d22a54bc61d992f09db708ac1c88edaa94b32446a381791b55445e0d7911721c9528e2d3885ca80b15c4a028843271146ee34f84130c4646ea9c4c61d27113b762b88edca80b1ba4a024239836a08e2a50c60d2315527e81b8290a3ab1cb48ea549da11627ba48dc91b0c95526e1d3838520b546ee2d391baa7ef) (ReplayFast.packedGroup 6 0x252457dd1f70a652be601d8fe495eb05cc9414949979e01cc028805720662aac3318af5178e122c4a489718e7215ba3cbc85f167e2f147f78b2a8da7013c0268b748cc300ec01b8ac6816705cc7ef80b28b7303cc923430f95ba2c4458a829989163f02107c03900762c0a08ecbdb224a2f3207bc67b0cee0ce2069c0d305322b3c2f680f70a5a15848cf40f78af6020c33040d38532034c5678ae3041e03dc369933481ef2b3c14c80d315c603dc107844b0ce6047433186d109a504765a48b01029215ec225840b00a201142f685e10afa085c5a191f908fe026401a8103023a4cec3bb40f78af6083c225840b00a201142f685e10afa13245a98b5108fe10f407b8099006a042c0908123163e3e24908814503ea084410d8b43168a2d1c01d81af01ea45e2107cb59061e2d0c101803b00a201145a8843f041e13245a985b9168e49145ad80f512e21e5c9958b1f02163d2404c94e106422d14a9390e492e303d43fd8b550986118423892ab158916e61078b5100a201142be857b0b7203bc5628099006a042c1f091068b730c3c5a18f55168a06bc07d820f09922d4c5ac8b51087e080c01d8051008a15f42bd85b9158a026401a810b163e05148bc45b9968a01342648b5316b22d4421f8b43040600ec2dc8f85101625c498e8b4892e32d645a18b45007616e40d782191e0a110c9318b4e8b7313245a9815116920864782844329ea10242bc8b5508e22822107cb5916a210fc580820f158a03bc2dc89710292052c5a4945916a525c61878b431eaa2d140d7804d16b2080c01d874d0ee225c488f8b3092e33d545a280fb014245e22dcc20f061e179c2f785e1248a196ca708267136d083e5808051008a179c2f0857d0af603dc04c8035020616e40a4814b16922d4c224945908162d1c922865b041d16e6028857b0afa011404c803502062c045a88b59061e2d0c339897101ea2d1c7aa8b45035e48f4137828f12f62be408e876f0eae45cc2dc8b4e95f30f848fc497b9eaa19dc33d833e92e32d641878b4304062d4421f897100a215ec2be8045013200d40819169160125c6339804f00962d3c58f85b98886535c269430f96b2014402285e70bda17842bc857d0af62d4421f8af9169208245878b01061e4ebc01c8149168e491432d847f01ea03dc04c803502062d6c5a985b90d7645a44bd950f12e116e62248b51168e03d49228b59087e01142bc8afb0a2e149476c808b169e082c02794f50b712d6e5a48b590cee19cc28386bd0dbe2bea587cb5515f22d245ac8b510cee17b42f0857d0ce613245a986df0d7a2bec8718ac508fe11c45064afb8bce1784922865b149d2be610a922b1676291e02880450bda17842bd844902ca102ca64847e8533034c14c8b5a841f11845a88b59087e15e407a84c30ff61dcc08d9133027a052458f808b1692535c10794f5148d1986330840a91d3517c5f146618bda17843304299959e0a6426493af0bce17b42f0857908fe1be42af85131db2129457c46f981fa2ef214ccacf05321be42bd844b0816011433b85790ce623a436e903529e62aac44f4299890a17b42f0829909924ebc23f8af9a2122bea14cc6770af219cc14c86f911d21b7481a83df29c523a62f385e10af2170ca74865c8df3179c2f08bba85333dbc2f385e10532112c5dd4299890a17b42f085790af6102c2b2847f11d23c1c2e1920922122be2069cacf01a60a6456785ed0bc215ec5af815b0df2102c23f80fd03561be45af84c90af212142c98b0f179615844748b851e0f19dc2bc953329f923a62b085e10bda15ec205847f0bce3c1c32b46f996be13242bc84850b26112c37c88e923624822474c6770ce64b6c4744b5f8af212142c98b0f16be2f2a5c2c5c324121be65ea848b179912f609f9110853315e42428593169e122c5a840d3959e034c14c8b4f0af6110c20584610af2164c02b80c70bce17b43398b510956482c5a9843d097a134c8fb8765166112f62f685e108fd0a660638acf097a17b42f380c709522b3c7e48299210a2b3c22585790b8e227c2bd840b0bda1be47c44299818e179c2f7821b04222e145ba829904ee27127e4c0c70bce17b42f08579097a12a45e68a192956285a5e9c75f01592eee32b8fc9244d12f62f385ed0af2164c2558ed90af6110c205854d0bc219848cf40d3818e2b3c2f385ed0af2103425e8b5101a612a45ea8a19142e16948d88a1a95b704fc9ed465587ca2b6a069c40d01a6038c22580c70bce17b42548ad3210a227c93a821b04222f4c5c3827716f1034e20680c717761954069808f17a5034e063840d0caa2eec2bd844b0816118406987671faa02bc5e9519fa10a06aa5e9c44b0bce17b42f784a915a6227c84289c529ca49d232ac44b008a19525ddc44b008a09bca638b7904ee19545c345a988664c8225ec4bd16aa12f456785a92a4a421407e8bd3035516a656784bd0bda10342f380c7095215e450c8a170bce17b42f0857b08fe4214205808308962f742d28a1b233e06aa25ec40d08622b3c5dd85a909794ebe2bd8673275e102a2d4c5ed081a179c06384a9159e17842bc857b142e28642d4847f08162804225847115b252ae2d285a71436287450a87390cad16a62f685330bda10342f380c70952227c8fb8acf0bda2d7c29644bd8bda179c06384a901d201242bc857b1662)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc22485e70bc215e4321865d0da24c042e48073010a07d410884b90b261b4c3ff87730ea2245c2188b9b26262da248bc2b116ca4c4c5cb47ff8f1a1ec63c880d30562051c0d24791822e034c3b6c0f301e22e1a25cc0d30562051c08b8acf016e13249d78461090a1db43c687fb09722e1c07881a48edb2b3c05b85ed0892179c18784a50aba1d967468528861f1dcc2f08acf016e13249d785ed08fe034c1588147008a179c90584ab01323d24081811a8563045c56780b709924ebc230844901a615e458380f10562164c76c920b29ae121428b8b1715fa05f40a0830f0b86190c58a81a31fee12e2187cacf016e15e41588ed90a2e144c2648a37022e179c2f08b190cb62af2158cacf016e13249d7846101a6045c58380f116222c54218830f098620043c887ff0f6217842f6847f033e0694032814105622bf41378bbf15fe05cc91e8adc861f045c56780b709922c1c2bc86430c8e2c6c5a68b18822f2b3c05b84c9275e17b42f0811708fd0a665f092bd165d083e86792be822f0c3ca2d80ff0afa438c56780b70992112406980450cf6083c07985b9162a2da459f805101323d54a2c92891e922de45cd8777022e0bc40ac808b043644ec5ea420f861e516c56780b709924ebc23080d303320a6458a8aff041e2b740b989170eda3f744008789033a019c25d876509162c4248bc0d302e62b3c05b84c90af22bd487994fb1621083e2be90e3159e02dc264829916062c54187945b041e4ebc230844901a6011433d805101323d54a2c8f49160a2c2408b804d03ee0534a6b8b1108624e1214cc0ff159e02dc14c809928b2515c06b4299861e516c07f857d21c62b3c05b844901a6011414c8fbf122e25245048b1d0afa438c56780b7099203fc02284491f7e0c3ca2d8b37167e19ec33983110bce17b42bc815929ae022c254821b041a2cd459e8b4109162a1a504c10702e649424a4c0d3028e2b3c05b844915d22b845798ae515be0804a6b8aef009e10c408e491781a604a448b429981a6051c029805714120a6448bc10524a2542ca864299959e02dc26493af08c2034c5948adf163a10c414c430f81fe15f48718acf016e112426480d3008a179c2f6867b0ce60c4c187894928b23efc2dc805300ae12a45048ac716522b7c5908b2509160bcc48b4ac781a62b0e0a3885f90be44ca504c0d30b722bcc5958179267125c62188f8492ab10d47c24949959e02dc18780d3028e15f487184c9161a047c3bb87c31292018407983471735252656780b7061e034c0a3857d21c6132458688bb823e217e3b892b0861f2b3c05b84c90afa438c10780ff0892034c0228b1501e60c3c029815929ae3efc0458b11161207d40278431029a3f92187cacf016e132457e910701a6050456780b709922c5407f93af08c2112402294591f7e2b7402b8179162210c418746df8afa2dc48718b5c8cc303eca8d41218e9a3f5495f411d820e45a205ec21d1f1102de05b80d303322b3c2f685e10af215ec23f840b089602f408e8bdb17b22b542388a051412281c917856f0b4a283439c8a0a823b034c05e8acf0af6178405b85ed08fe102c216814f023a14347f0878d01a603cc0d2411d81a602f4567857b0bc202dc2f6847f0816110c225842d0112021c9d784d902420c7c08e41218bc217b423f86770ce6048410482030cc2217c36f8b9d08e248bc506485fa4562d745b284e306422c82330cac724562b2a090c5e10bda11fc42f857d024200dc330922b03a62b2c17486bd1f01217e027921b10be47ec34888ba8243053c07985ed0e9a3f54090853290bf2f245688471245d0486a91812117922b4496b8aee8243136427190c515862cb496b8ade817b2b3c2bd85e1016e17b423f840b0886112c21693af01a62f3c5698bd5178a053c01b80eb009e048405e8752824308241018b9b24562da205ec4d909c60c7c59540b781a62b3c0228673016e038407980f10b722e1c02880991e92217c2698bd500a2011404c8f49255619dc3398121081202f4a7c86df2411217e59d821b02423e2205bc673016e134a14cc173053102de05b80d31f322efc8fb922d08c254c402b80550af222cc45788a716f653dc08e85a70b4a217a162c0532a5502f601480450bce17bc2f0857d0cb60b1405e90e3218610248d042c58052008c2f385e10cb6430c07f82c5011502de567867708962cec05b808502ba4074331873b125d1ede34587b6816f2b3c59d8579016e015c2c98ed923ee3a5a3cbc43d09763f0c28640b781a625240a7857b159e112c2058461016e2f1421e879703ea084410b8b7516ca013457c40b7929215ec567844b0816118459d80d3033219dc2bc80b71602198c2e38797167e2efc8fb85031656138c4b88954960310cc027814f00e607d410b91f7166600ec3a984d909c60c7c58e40b7929202dc59d47978af2198c2e386bb0c86217a05bc1670866013c069814f0af62b3c225840b08c201142bc857d16022c3c33185c70d76190c3cb8053021602dc7c44b0f83ea085c57c8b68960310cc02780d3029e15ec567844b081611842bc8b010c86130c42f87fb0d763f842e493010a1a07d426c84e30ea20c7c01d8b20960310cc027814f0af2171c2e181f5042e1aec288880510163f847ee8f8522e22bd401d8ae4929315ec567844b08162cec06981990bda) (ReplayFast.packedGroup 6 0x7403d873b00da1834482868f0e0e474449281f3108123d61d290b091e7006c48586290dce00fc02291cd0c2a24ac11283a521621f34412844f090123c640f943e91d71a5c1ac86da90a7186c325476584620edc8be401b9592006a36cc04b15b5182635485bb0db1180639f8f248037006c257cacb1181006e47888530c12401433f8697003618044308e910eca254c76684ae8c033aa43778385122512be562823b0dce12bc31384511e8a249c4ab822311d61d2a257cac500f201dc00f807b00fa12bc9a48f9d1295006e5628601200a19fc33a867110a623c4304869b0eca01e4020801b008a0eb482f837f0dde219c40c84d112a604ec28390a8916b3d1443a881f0a76401433f86270c0a1ee41bf938305423dcc45a48f195962b14300869b0eca010400f804500fa23ec319901711fa23d43408ecd11e213444b589530a0e23cc2118f4523762b7483088f691f72b14300869b0eca23ec47c88f50b5a3b3456e88f112a63d1447948fb807e010c1138951056a099c2f1801b00324bb2300c9730c022b2c4c3460190a618043b28461158a1a1c498901711f6254c4ae86a30082007c7669437129e1a5c313853b291a247a498c76512a625744b58853158a007c03d807d149e1734766894f0846114425891a320b225f2429c03f008a214c23d893c90a7214c56a893690a71d9401f804508f62b1434d89670a0e144c498885310c2477449d90170e6623bc49f8ea9128a2452498c933158a3a447a28ecd1261259e020804509a1258e0259010928f00fc0228c311ce611bc743476592c622e43b2894715c2259c9d48ac50d3601e403b807b00fa2b7a570cac50d3601e403b807b00fa169c56fcadd095e29aa56ec6830082011443988190d7e141c268486f9f2e0b7c7b681f10d6e21ba4b6c5ab12d92b5601f804508f52b4629c8f68959f1a0417982f1293d2b1656288c895970104022869309ad1d9603c8041008a01f43b284d095930114020868f09ad2b1656283b51da601e4020804500fa4f2429484d0958f19d426b4951871a2542562c96b29052af60c681851a6d2a1e6378189187d296e6c982f31b4925ae0208045128719c426b48e59ada434c69748dd8406236621d916a91ab023c0718aed28b91ea685c83810f5112be257808b0a723ba44a188e511aa116c79448d591aa14ec46e895311b1258635c895f8d2e44ba4a8c2b52705250e257808b0a723ba44a18eb112d615044a34943895e022c29c8ee91d9a250c4a8853d12a6257a4a1c53f0a82250c4a9c041008a144c268494585ae0d3ca5448d7874e0b541c1940a895f14e4774805100ae235c4a284af12a5251629c8ee911ae258447248db80aa01442f885e9053d235e52d8a87128a236c29d88d6928b14fc2a08944950f015c02985391ebd296e02b80510a7212be22d84ae92c3015c02985390a7a3d7c4b04a47a5aa122c7eb4a098886510a4bdc0370092488a4a4c6072935245e10688e9879a0cd2432c4cb0cf91ffe10294cc8e371c6c4f947b185e233f238dc7b113fe1cb4338854b1e561c6a3d8c7b10d1e27ea3c9c5ad0c3617fc34d87931ef91ec63d8873f13ea1a4c4fe85ff0d361a5c4eb867f131e3b344f7862727be150443a92df1ffa0dfc1c390ab13511ec634989fd13ea1a5c4eb867f13f2263c3d88ecd13dd1ec62d6861b0bfe1a6c9ef85410f2721d496f90fb1ffa476a3c8c7911cd2122c73347918922123473246ff8bc21bfa1bdc023024d0c3e25c8791061e1e4c2f085ed016e0ffc070837b005211e405f437b82b619ec2be867306f6049c3d890e307b20c323c9c791061e1e4c1bd83df0f632d8c57380e9170d1e4e9158791061e03842f7802907aa0f7c43247919f320b145a882c501c203a407a8ae3168e546c4bd437b807e15f42bd9094861f0dec07680ef058a2d441878b868edb17b42f084808cab201428645b9816e0ffca65459389c204240c49214897302dc1ff951686f72b4c07a8ac9058a1954562430f87be441a162d2330eda03cc07085ef0cf615f4339803f21c616e4a898b6900a202647aa8ba916f20c3c2c98b3f06f612e4162811d06262c545dc82f306ba05d452d45938afa438c5b491f7162a490411d931889731db42dc8f5501c219dc33d833f01320472187c0f30afa1db48718b690b723d545bc81af01321e4c03080e122dd0ac63ca829b8f7a0d1a14cc1af00c2498208ec28f01ad045e1fa841481a702dc1ff85ed0ce62bec26b40b7822e2b3c05b84c9275e17b42f0847f0f2212e414c80d317aa2e2c08e8205173d034e14c81170536034c104820717010a6e5678579087e10d43d88bc50f1a015c187859281a71e44158800701a50a662f084b90f222b3c05b84c9275e17b423f88e905361ffc08ec299009e10c408e429b822e02dc56785e70bde15e42be81f516e2291c14d81f2823b034c1588147023a2b6c5a08bbf165d1ffe3ff85e70bc2045c25c865b24110a661588acf016e11240698bcd2416535c14c48e98ffe179c2f081170972196c9048bd48fff02dc36a8bd7016e178436a851f0bce045c25c865b11d228d225cc0b7159e12e436b933489731e4456780b7089215e425c85c30b8e145c0fa82171db21ffc06982b1028e0694003878b08621dc448b47ff85622e6c5b4951f0f6112e63c880d30562051c01c8117159e)) (q (ReplayFast.packedGroup 6 0x10a422284ce87230444415431385b247ca139c0830102172a138c69f0c3a104c2d5858b105a124a0d0c33521420ce206dc68f09a501f629d90e680f7187440f87f50962068203cc69707220c3203bc69705ba0c4a036d1c5223101162588a8c80870da4088833e808308c414b403f8c26098c13481b503a5007e2de8656803b00f42378437208d00664a280188037036c65e4019803e01b403c8acb00360104021827104e601147d8807d00ee00644878905121217e401f890d0d3a34545678e00803301f400e807b003609c403680451f6207cc06d801880fb09c403680451f62220c03d807d0b8d036e731827b1c2901de138806d008a3ec4139801f11061f1c03b803f12fa16944b9403f808a00fc03640779272169449b4019808a006403b801b115a036c651801d00f6006c138806d008a3ec40f9801900ee22b406d80790082010c63f8c77187209d417982f1190e32641e98c8e88fb03341d18ca2808b0ecc036403f807e011423e888684e7011401f801f110611ec49d427180da1cb43a5801f915a227400d888304e2242c258861d1596243c302845100da01e400e804300f609cc29c801f092a21a43fa881f0926192420685a30f224eec0f989090b12375a00fc88300da01e40208043008a01ec03e8df31a0a0bc41798e3b1c9212bc00f83d71f62171a00fc06d008a01e40218df3008234141788e3b05e6392425788ad1cd6007c1eb8fb0803f006c00e801f008a01ec03e81f3084a242470685891cc912be02287151cd909ce00d888304e2242c258806d00f201040218045095e09cc8af86ed1be6341417883cb1c751bb6378806d04e6457c00d888304e2242c258861d1596243c3028077115a006406d807900861254434881f0c92168c3c8938718ea0cb469e8193119d125630286890dde1bb423984948f23006c45a46f180da09cc8af84af0036220c138890b096201e402080431a1637dc1788e3c84e7006c4418271121612c430e8acb121e181403c868900ee01f4456801901b6010401f801d003e010c022807b03e610944848791117209cc2488c251a1637dc70884730de109ce00d888304e2242c258861d1596243c30280790d1201dc456801901b601040218c75186e09cc63e86f185e61bc42c491de91732b2c00d890f0c0a1a24020803f008630846848df508e60bcc3788869103e192445ac57f120d12be00d888304e2242c258807d115a01b400f9063084a12bc73d8e84895f006c00c8077115a036c65a427180da220c13888b512d212bc1d088b90a9601dc03e88ad00da006400d80db007e007c022915f084a1e442378bed09122fa2257c271110622d456589810c0a01e499e892b095e01b400c8077003622b406d83af007e011464e846f17cd22d6138807900ee22b400c801b01b6010445a88c1196a30dc17982f119260f5c64648c184e222e644184ae916b220c03b88ad0032006c06d804318ea12be06688e084e312bc25885fb00f2010402180450dca1a2413886ef0dda12542398df305e6341224ac041007e010c5fa82f3180d09ce01f8045195211cc5f54271896217ec315845100ee22b403680190036036c03c801d00f621a443087f5103e193432485a304e61254578840d27d64eec13881f318f909ce25885fb0082010c13c827304ee4fac5bb8bb716262d9c18d82f1173122b6810806c914717e49e748878d4e47aa441ca8300db01b446442439c32303c1218dda909717dca0247c78f8e25b23d6c7ad1c6a0bcc67847918f2232a46558489194d20a634b918c8f8f16b42d3897880db2b2c03647b38d2e3afa03cc07900ee01ec03e888c80db01b446047b185aa440a3d6c2ed0f611c1e1c185dd874a23da036c5dd00da190c375870100f201dc03d807d0f5a2b243a085cd128e1c1c51b47ad8bba1d2e56a89348e0f16b44b245dd80da01e403b807b00fa401433f86970d1e254c766888d113a228c45688b90a761e4a036c70712d21c1c036895312b501b600d8707121601b437386a31d9a25344b788b508a23d1447c8edd10e911ae1c386050ae207042358e9b0bba423443487ab0f6620922eec46708e653b42ee446b870e18144108829102620dc3d68867049211ac8464707910e1c1c4418945008201143a589191d52218474887c70d361a8c4b9925512ad1f1e9fb88de8e9701e403b807b00fa4664110862900da1b9c03c807700f601f4812874b10d23ff43e384691d3622323e3d02510d21eac03682210c0a01e403b807b00fa09240e0888c8f6711a41244707928a183c036860511a2221c38387b306b61f1c87647b3807e010c425837f0f65212e38388870c522344036860520b61a6c35186a11096249c4ae895905be15e4870484b808200fc02180451096495449648878036221a468c01b11a20e941d388ce91a3006c01f804311a2212c48148d1875223ec468406d803600fc021806d128a23cc80c8905122a23bc48083a511f9240649b85ff0036241401f8043267a23f6425892491f700fc021884a91e72514036893b123a23e44b785ff0ae223ca47bc225296d01b64a2806c91a70e1432c406d80da23dc75488611d22006c56a893d120a1a6c9fb88d291ef181c00d807900ee01ec03e8901123e24543148ad123324b7a036c06d0e0f1a1c344891880db01b43568357299e25a2036c6eb0036) (ReplayFast.packedGroup 6 0x35425e2c57d0cf607441884955809e25521a6c43b0db1002e01e834d0f7a1f043cf800b1f092efe2209236977705ec61a4bb9829245d408f4bb799b61b6469c4ba98c1a514a5cfc17117812e6e29484d910a22e6686d9132972f111427981590a512e2e01e9046970f1dec8094b85886e0fd4570411789164a0c8c18116818309540604b819c0e07e470b4b7b85de0bcc6ef4b79829a53425bbc20927592dd62d693f096d334746b6817918ad2d9e5b3818b02ea061c61f4b6791ca05cc0b88c46957b2a1c55e817102ee3132543cb67157a2a1a5b3cc511a2e064c6b948c1886212244604b65a8d202b225fc145097d2d8e5b18b65185a11b460f4b6588de11c47374b639cda30a42398e8096bf32242458e2096bb2b042468489195d2d6e10082051bb52d4e21b80048487090c4a5d01f12952d363a8876925752d2644b83851189199e1c282230c0e199c1af4b458d2e15e435b912e91a7088c4694b438c0e52e25a0c5f11f5120460a284e30a1d1e1600780ac800311b421b80ef09761fec3fc87dd1faa000494b41698a6e205440887dd0f0a10040088168967f06d40e74b3d8cea133a59dc3f525592cde2f685e709512cd601480d690c705241788862966700e49184b31a61246ba595c0f924b212849b4445583660a3402a844b1e06504422a919c8ab34ba4086815b1de641b4544433fa30a47c2021ce9f1f2e0b7c11883bd0d6618f419b833f052e0a7c021815701f615647fd4b298d2e41d255ec17315792c8604293ec8e63314c6b481791a3106e610881b88d1b1cc475a83990d1a1ab48008b210d1a3c9c2f084cf09ae14949494b259e4e178c2994b219d6a1cc48ca91af071e4bba58fc43d0a212c7607d808a963303e407d83ee962f014c02a8334962b3a8ca434a8180aa08440454a7b8c3e187430c8a7a94f32a042588a78962728142588a1496231aa42e34a91810602241684a8b952201160228a8a961f35f46c686471b212c36691817918b915b66f28e2f05e233d2293d1411e060d4222ec45d08be00d216dc2db03a100660d481a70ada0064293865e8adb06a40d380190ad92c268fe8c78960f08147f24b0586fe50a2581c7370df50d4616b835106212c062d290b895ff1a7c79b8819214a162c26d86be95fb1a0c40988190b061b040dd834106192bee9be88748e3f18e411883b703e23e5c38f936b01420a7a57cc43908052bd62d181d910b12bcea1184d2847f08fc91d4aef820e534a3c8c79125092ba6082923495cf03e492b44658bf6207c232882495cb03bc95f48d5831623522e8c3830ba1154e2a990688ab3156409d4ae393ea0e145214ae1a58211bc8ae48db821206140b448b184623e5c1db88db11612b7e1c5900a95bb0b5c1864adb81c63f7c48a4ad5874a4352567c38f1e852b2e0a892669593082c9d047358c161cd432e4ac587363d82547c2a50f512a361528dac85f31a2417c4a89813605ba53fc85d1e963d124c3c5a32a21260636b83f092fb1cf428f909685f300ec01c838305f125e63968a888b7f0bbc8bb4019803216fa4bbc019259d25ce00c90268cbf006432f49718032507a4b7c01926e525b600c910e92d700649ab496980324c2a4b3c019260d146e00c851a857b006415e4965803225da4aec0191e29256e00c8fbc92b300647a74455803211524abc0191e91254e00c8ef492a300647734035803200d2045c0190115253e1d5816e929b09a4116822b02dd252e60c823f1bdd251ea0e80b6928b188c7a59414927f3ce47d646358c7a18d40f9493d9f2a06440bf8d3a9277050c0974939828a138c2458796926f12340c984bb1d324aea11ec6030479237e08688de9193013c464474b82c61d2a235c6e508d516a602785a890731b9441c49358a8e2a3a499c5f7271124c634191ba90571cfca0647b78c061eda053c0a710551ea611187a8925b05540d5459d8bd21672495c6272159249e0fb9116924b1a04a3d48f78d0623da241c13f0905221e0c1888690df041c91a4117885e045a03cc2d900f1047607d811c8e3f0edc43741dd83ee0772358c6b10e3d247e35992f0923b0ed47a349198c3629fa48ac0e328b923be1da88ee92271a5c83f490f8d2e472a186c6970619243634b920e921705740af86e0921318348e949078d2e47d2482c69720790dce986837292071a0c9c549018dce50f2413c68b104d23f634191bc84d7178c13548fb8d06465a47cc69b269923de34d934e91e700f494748ef844e3eaa470c019089a086c7e9400588de4c6c3ae80af000a004400e48df82b63bcc845816e91a31a5c18a48cf84aa4c62464c0f312e123060c9813f020a13a420a9228917322e46db8dd3032e31ca45cc8b91cc205fc65d48b98306060465248b5870e27aa2e8c7490f920b548c885d106bd22c600c816d0bd2116c7b248ad9e12219244ed3ff11623ada259c05700a6145c35585028193114425980c9092d221e0288053110705fc0bd8c4c905b3fcc25391b5229920ae00c823526091fa616b90e084bb093412e87c7894612742f9479184ea07e48aa43118d2e0c423a5cf6f0a51048601b81208167039405946f18292547c78944158ed61fa4068801108290bee1fa842f080507be10a82fb241e1734946862d03dd1bb621b803d01e605343a645bd806e038c3a344af81d603cc61444959db2))) (q (q (ReplayFast.packedGroup 6 0x39fc73a8e6b028e4a6423991488b8b1cb4294844912860934321915b04c201144b2874b0c860a74954915b09721c042e282e785ce23644cb45c58a52022414e88ef0b892596378896507a21c82536ca9d12c90986297864314da41441304a6d87ca0a84321872d053a456c1268a6d153b0ffc51b8a31146618649bd4a6d928629b4807896494db026c38885e920f925965f2847b1626047c7418dc9184e343473a8cb3028e0604248939e8e234b7405f45c5a27a4c3c09d85c50052044c38880bf226e4b72498c99b133226544c98931133d23be09d802f1052074a46ec5e3210d1bc62ef93e684c3413c9aa842284a316b42d58a9c808b2aec2ae870f053a011426584c902be14a40448397024e00a478885e10bda11e405f83db12c9011655d855d053a1c4c25c804504c2094404e85f30857115c05f411f8c86047a1c6cc2517f501161cd8044823f489490340458c860e3402280c3a0a24bbc08f40459576157438a87130c860f741eb83db0186011414e838d22b6304475588ef11ca2f3c5b4424d888a10a2022c38d072e0a743218ffb11de01148288daf023f108c8274045853a3fec25c864322b636bc295842b155a0114126907a808b08ec0228c71176e300c46e811f14da1bc2601cbeb1806367a638c4490815030e55d855d07b60e5c9438ca9018614ca173ca8714da35d46e48c7105ce3742663c15f20592aee396829d157632fe954852e95770e5c55d815f1de614ba55dc72d072e0f5c1ed83c515762bcc294808502b20686359915f20f2068255dc6710e42177c2f58267062a32a419a4ab188da23ca556c61508fd21562fb868310aa4772545c61b156129de1dc90d088fb2b1c19c425f84be4b4a061c5e3274901165518643008a2aec0618a8b14ee11f49e78aac99570bbc5dc4c378da230da654c1590a5202240e9802f0275296e52d8cd119aa0bb466b4ca3a3ca3c5c9444bf599462fd467b82f11bcd329e0a4916899472fd417782ed19c5327e1788bb898ff1eb46f64c759c36367c0ba8d7a989b1a247d64c2d829a4ada5facde119de0bcc7184bf183a606dc6514beb97d62fc2534cbe102f605e464f423f94d22edc3c5878f1faa1dc463a8c2d18fe2fd411f8ce2986733646d38d971ae208145774c2d840a07fc66f4bfb97f632fc0a18cd4980730b46dc8dbf1b7637146018da71a660fd423982050286411a616c04f0096355a608d25d0a65030e32180c2980f11342e6912b010a332a30bc3ff016e467430b4c01a2664c4c69e4beb81e22faa5f8cbeb01ea32a208fcbe5185a047c60346f191ba343461386f11bf12ede01c803b006e2fc2538c6430b8636745388bb701da31346014bcf8c86170c5368c331956333c90f8cc691b32af446c8bcf0c8e31425b4c04514da372225bcd9d176e12dc6544a719b3a30446cf8ca7180129be6388b691a7129b65388a6f0b5629b2665c4451f6933066ae817b1cb52da60c88db491cb2da44724a718b5a29c262fcccd17823482534c141029a3512425c6b3034101160228a7714d228dc52f884b14c12a465488b210a512f3e5e78c5e995747943c5877122664a246924c75a51244cc6904c5198a205c40bb8d5a987b060461e4c519b1605f46904c3381e203cc7114b6781e230ca472c8e516ce31440c88d16989b03d46264c119822336262bcbb718ea334a2dec5bd186523f651b8a650d3e28dc47e8a68984b051c62b4be182823f6c0cd4bb7976e36fc6998cd917c237225dbc647176d16f607a8c248093012404780370ea216f43ae82a5015932a60768c02976f2edc2188dc0994f03bc63a4ca38afa19f2608ccd30c8e336a46ecd4519de38fc71d8de111ba3042603c14d180d15fe01d857f08764812603cd3d19c6301c6f98df900960414075843b041245a208fc2f1023d16f62de8fdd2219327650483fb21b1324e8b787ba991f0154106808a94b7296c17782f11b29322e645817b188532366448d7d030a350a643d0c51af932166d18c8902f2350a629cda302e2350a49ec179178116be49e8ca51b6e05e46a9400588de4b04002875d0b5e1f742024bbf84122efa626c0f31576368261cc0ef01e6301255dcabb146d30760798c4c95c310dc5704bfb8292051c09f8d2a91b330e438a8c52869b10dc201411f829a047c3ba875f069a02b40478cb31952312c10488d8869b309c60e834d17f52c760288b1c869b08241a64b6996ce2da40bf817b187931fe66688c9199531f66068e87086a39da606c43f086239f254ac21304320c2a25bc4b7096a2a525f5cbeb01d603cc6064beb980203bc6cf4be597d631f407780e917c931f660180e318d92fae07580f301ca2faa63bcd7718e6061469d48eb8d5a23aa63acd9f1b4234a421f86d898bb32d40bc8d5e98af05340a08cc098a72af43984c4d81ca32d2619d0f521e2321255dc5ab157522ee0a388ba9797121482a4bbb97962eec6194c3996ce1cc261bc44d0a5130d62fc86812a1130b666c8cc502f230da614cd8d1b9605c46af4a7999b233340ba8d0094ef190c53c8a76984b039c6364c2180ae110c0454c1f82f234825f6cd0d1d064af46ae4be997f634f411f8d208f2305043c84aed95da4aea5f3c10502652f8621a86d897b7415426b4bd99ace05e465e4bcf830205e46b1479182f61e425e5c17902fe330a5e3c17902fe) (ReplayFast.packedGroup 6 0x26ca0ebc2db03ad15462a88d771a7606246e945518aa205c40bb8d6494ef2a9c5504943830205f462748fd96ba3af4560471d8cea0cea38cc0e901ea32220d0cd3b1ba6064c6394045808a06848a94717991238ac0cb8e1c8d4f03b40778e248d1708040fd8dd88aaf051c0a68cf28aa3349c0be8d8e83431a2c0d0815f021a314c2a881270992155c2a584c901360a7429587108aaf1a9c4a3909315111546629894303410936a578db0834309340d08557221111de5e28d668343152c6128457034212e414e824d0d16154438b871917f64b9c30a8479098e11da2a8c1a1184a011434592870a0e1c741ff844914ee16bc47e424d8d1609340228aad0aa2309a556c68b049a068414e85571ff509362a581a10c86301c2ab824c92632f646ea424d8342314c22b868b18964a1c3218aad08f611241268643053a29b4022850718ba2da460f893098bb01142d7864322b6047c6b38bc11a29316e3499436980344cc6008d44800f31f40038a7098a7152c612c1a1053a1a2c6259287008a30941da903b0aae2fd2612c68b03420a746259287008a155c7fd8c249897157c3a54c419a8605ec70e4c37980a373c2388dca984f429c8174c258b5e265a60fc47d17b232143238bf098230a4c8174c0381ca03ac5f7484b98060faa0d0c1a10d1601141d986d7250e3ec4a56884a85cb0b9401a4c03a8b60fba5fdcef925cd0db604d836d02dd2fd64cb8b1317e331746e54bbb977638b24a1c4c908f51a2e755868a8e3b4ddc4a1871c97db3ec44254bdb8c2a09a25e7c141029a351a5e3cd671a862f163238d5e977738142c48e2096cf191c73145bd96ce16f2389c713177605cc60f4bbb98b605c46254bb786ae0ecc4254b69876a0b4259bccb51b1a06146af4b1d851e3b7a563c47d161e05c4614870f0c8e359a54eca9d1aee34ec0c38db69577132c17f484ba14e212a54eca9d1b1205ec6934a9d82ea4132548c07500e214a2538ca7119d5127624e94c094ef157c8a34a719a2a191c6874a6f82e63292345c54b0d16011414e85570e96304458989971b9629bc6c6425984b24de2537c17319691cc663b873118c205e469348d9842e415a398c17302e2313a38ac7310e2a05cc0b88c408f5b328c6bd471598c6061469447139a6631b40c28d708e1f314c6be468b87660114353871d0bd214ca23ecee51b4506868048045876601148f48557008905962d289b4808b1cb40b280450e4e0a740628f69008a0594393855d053a03149738eaa82cb068418f891f02c90dae0b88d8483431cb40b290b50e4e29b40b2804507ae2f14414416582ca132c0af8ef30a5e057c779870f1f32331a0b2c1a11ed21eb4321872d0e4e0a7439281a1008a141c38a870f08ae3aac25c847b180e4a1c7fd8449226e14a4126816506d624c408f8a6f178e2eec4ef8c9905de322a1b5d36d073d093682a904e83431cb41d9868b06d61c9c321915f14e209340d0816507c214a4216844911b106861b586430d160684393804507ce3ba454841a18e4e0dac53680450e4a0f141eb839f034249e49bf436b86d61c54022847d16261c4c1f38f9317ea277a389c72714da0a740b283e1186e14a44bb842d0892414446c447d8e1e1c54393829d228e0f8c496844908f9185e7fd8c1086d70f5c0228725073e1c3c53b80450e4a0e7c38a864306d62b1c756837c86d712e4389870f089244dc1b58616928f17842f6847885b70b6c7804477928e135c23b939685b70b6c1854a7ba3ae415c19b4a6192d23c0252fca5f0962298231ac1b30c6929de9438a7694e31b448ad4a6d8112456217fc86505fe331a47fc21b1639011647f94bf008925ce4ef8a39070627ca4b2ca5513f60e0c4f348ff8aae0112477d20b166d1eb62b1868b8e4e1d2a022c72700890de613185c5096d0b9e0a68f1a84c300ac0e940c3a6aa3da4a18404584c21574022829d0e1e1c5406184cb0992057c294808905ce0de434583e7125a247a345c30505fa21942f085ef04c90de60938bf10052098c89e871085cf190c130855d180e030c0af8ccb2776132c022870f0e2a141c1f282b51dbe0b9c75585331f32178c2f8845f096e4682173c31f1de60434295906d15122ab408f89311626330453740c384c21574022871501860b9c8289147287214a2173c2610aba1d2c12680c30c8609842ae8c07008a0a74389870f0e2a0f9c0b28529011210b422488d9158e41c4884909b0f5a23fc54440c3856a3b7c130855d0c86011474782b505860f841f282a1180e1c3c38a82e706f2030c2838a7b0d162394498468b853a014c0ac808b08922b1c7808ca9023e1a2a3d6ceab281e14ca345c8ef0bee192c42388130f5a1a0c34589e68f5b160c3d689de91df278493e8c7e85cf190c94382e720a2413c9758bda85cf0b0c15a928710950986130815f0e5a14a403a852f1de6043417383af12e517162f085ef04d112de0af8f11225a2192173d06d12e50986321872d053a011413082e720a2413c2948bdb20aa108c0428697005a00cc1fe81d30e22098a173c2610c861cb414e804522b609342e2816502c60564173910911ba2fac556811f11de29c2173c4b725521c0417344b791ba29b45f58aad096e047c477cb1317d91716126872d0c86456c1308529085a11242e291090e96236623d8beb023e2c4c6e48c271a1a)) (q (ReplayFast.packedGroup 6 0x2fd2659c52312b932a62f185e90cad298e5319440954f2a9c70e4ca3807241dc4374ca183f608147024c999806038c6394c8b836a243263fc44724da2a025f9c039006e2fca63ec215039d31de46e86f11d9242640524c75844e4802638c091012e2fba4a9c953251531be07a82051d4131b66508d87030a353a38ec6ad0e3a1b72635c44b1501319e0a2814b19851b3e13a81f9055d1b2636786c90cf9236e6bb8c73031636da3c3c8db0f0e4a02576c08f15d9318e840803498bf32846a781791b65317639d909098b7134c08688e698b321cc40c88751ffa509262ac5ad1209314e34185ad0c364ffc87d88750682207c8d383e698930d3c0e58adc987b241c619cb451465307e35692e286cb1a2416a8364980f09543794c018412450a5fac3a51dc52faea22853297d33aac04f4bbf93fa27a41c089ba972f27e45288385136d2e1e091845c963319c49754b0f8bf217f44dd48b594b222d44de4b0d821a47345444ad393ca29441c189f8958f07c419a4abd82a22efa55bc3a9150f3a7c10f4a79970e1e22538d2490be70e9c1d489c08a57424433c8eba8473181c295409d8be6027411c435586aa0d4c0454a69870a0e1c4eb4a5f8862499a3d6c2d50f5925ae34784ce92871f243a48666845308a401a49298d0e1ee242fc999133e169c4cd485198de064469b47218bc617a432e460b8c162ada37ac0b708e611b456946cb9a3631540bc8d6a887702dc21d842f179917367d792fa858305bc47242bb85760b0404545a19d462b52295c5ff13650a1e7d1828683cf4b548898914800f3a3400383c107b60f4c0f38b191f363b7c15c830683cf001c0f383c107b20f6c26c85a109de14aa2d0c8b9132d0c1e28a8519060d14ae2d78a5f1b96357c60e8a68871b039490f41e78a2a001c0f380511dbe146415e41e79ed213ac2778461000e0f041ec83db07a613642d78eab28b62f9423d84c9071a14ac0f38c528a572f940f3904a89af19d419b44779e82313222fc92904ea09e4640440b8816117c0c3818b189d117e63081911a4d102e6528d53030a36221c8c3f5085e10620f3c19b0f121e2c3bd8fd507224b540f38c4e87232fdc4288bfc86db1f9420c436b86d631ac69881851add0dae1b58c5902f2347a1b5c17302e2312211fcabd150e2c340be8c3c8423214420a878083cf1e243c5877b1faa4a5409840f78282066a003c64301ee001c2bc929d0a2e170a003c6430a2e001c0f390832175079e00385170c86079c108823f1ed2446404090ba847f14bc108c4ed03ce001c22685170c8608fc1b6809b226e14ac2e680810e21068626b81a083cf001c22685170c8608441b5805309ea14bc08888e712d60da40f385cc86d703dc28b800704222fac3218e8d1ed20dac2658c5c86d72c4c62d8dca8423001c226851701ee190c27784ed09d608fc74685cd0b8602041088ffb0b4245345fa423f81ee13bc755836b132d001e00386f9047e13bc003840b0a5e4d94088839106da41c4544423f88be001c28c85150a2e03dc276823f06da452c4328c1f08ed001e28b86cb172e13bc07b8007177a03e425388fd1429001e28b86cb172e13bc07b847d17d6301c51b8997047e060c088918111ce001c1b485b31cc51b2e07b86cb07862ef407c8bc70dea301c4cb8193032a329237acbc709b213b455d82ff14e11b2e365845f81ee11f4603845f132d1b2e5f584ed01ee11f45e381411576217c53844d79286519a22fc17d178d102e2778f68847f08fc4cb436b98523a3458942ffa2661dbc3bd8be6847f11f45878ac702ee13bc60340f7847e19dc2f3851707ae0f1417f872109de03da17fc4b9078a0f5c32186770cf61d041cc8f32847f145c32183dd07ae0f1479687410d961bd41cd8399071e4bbc28a823f05fe3cbc631840b09ad0bfe74685330a5e3aac2f4845f09de13b46d493b311ca0bfc06c8b13010229e463a9057180230cc3ba875f17d205ec1b5423f8a2e0f7432183d7078a3cb43a086cb0dea0e6c1cc838f0a2a08fc79784d718be318e1b693651b523da262fd2ef08174edc205423f9d1a14cc2978eab0bd213b452f93b305fe08fa62ec2ff0d6a170a5a9c0ef16a524fe30d893e948f10c45234c45988a319a55ec16715792046219881080331cec00c4a8d8bfa2a3248bc353122d312e1db8f8c86db04541b648ef91de31725f3c13f17cd2e6e0ad952e9663085c598463583ee4ca2105c20b0c69241e34e8906803b03bc00e412181d60482523c0ef148d235e34488d68f271a143c9496f8d6a25ba5b3c36907dd2c566cd8d4102f232023d6c3a70f592a9e5b38e5c8f5b2c541b0447794e22e6c29c84ef1a8629c46038b9b09de11da11fcbeb0f5a13ac277823f211e2a9c6258c5e847f0e34619823f0335309e6898c271c8931762f685e70955316e7428d0f257a357a46dc09711b5315e34786da98a731cc88a8c049897328c90f8cc4984f0bc46ff4c258a5e3b34979420f81de083a603ce851d1238aa5fdd19518b52f662ad8bc588b614ca53bc43f0b6d208e41185828b3f41642cf8f03233509461288a7696d3442491e92ab24ee114ca044b5d9e7a2b0679f8852955b177c2f282968de7084c0eb46cb8de61b2c3a0445d88ba14ca553cd9d18ad1eb66cf87ad19d12a868c7864c867317dc2fe89b285b73c2419c416582ca) (ReplayFast.packedGroup 6 0x12128c0ef126d07460748938839b1c9c5db40d38c0e234a062c20110c502de1008aee813f02dc0e691b1013d02de04f86ff01a6027c0e884b90b72031405b83ff0bda251c296874b1736155437a874104a1074604f85e70bc207345ee8bdf07ca196c0629208839b034c2dc809f04d22ef2069c0d3016e0ffc4a340d3861a027c05b85e70bc216e42b180d30cae074412840d3818a073204fc0c50af2027c02a80570ca2034ca7a88b281a7027c062857901a622bc45e85a71165034e04f8053061e0314328805700aa02dc1ff8b2f179a050406984610eda1b7c47940d3813e031417385b915221364069865100de008405b80bf15b211cc44d40d3818a194402b843b00a60c3c02a8047016e00f45968b7d17922f740a081fd07ea16241b68746813f02dc1ff809f01a61db204fc09f04ee034c37a837a813f09dc17380b7013e2f542368a04813f17140628579013e170a13bc5b90972057c13b82e705b62f7213bcb55058a031405b803d07fe15e4a7585c304d211342528b890c864a3454081f5042e2e745be814d009a15ec159902b095a2b5c137827717522dfa2bdc0b7086e2f42256cb7d009a2e2405b803d056640ac11d8ad721ae09da252c0c529b90dee91780c514190946062825127f90b9e2dc85790af60dec2be830d016e0ffc4a385b9018a179c2f685e10af20b9c5ac8b51169e11b412886570aba12945ab848915322a5c2d38a9a84a303142bc8251153e543c55242e7aa4a0b142be830d016e16e42ae81d10bce178432b80b707fe2db44a380c50af22f8c5eb8251018a02dc2bc846d05ce2a7c55287fb2a1e1f742568bcc8afb03142dc81cda9d60732186c5b9061a54921bdc51328e50c362ae8bde85cf11b4261409f9f3202dc1ff89470bce027c88c80ff04d24c7a16dc0c5157d09a60628b6a84cb0f4416d425993ee26d41c28a4a839b03142f385e10af2170ca83865c818b16e40e686d51f9e03120e6c0c5039a3f3a0e8c46d17ad07360628071004609641ea8359243a224409386d2818b16e412c86770ce60b9c36d85b90a3e0dec17385e104b2058c2f7857d0a4612e40628269039a420c0e841cd8cf60c3490140c5816e0ffc4a381630bda17bc2f080fd0e2203149638d170052073413246db87ca238436d42e784b20f7c17346d7840a2b2a1bdc2590cee19cc36b837b07ba1b6a36bc6d704b2179c2f086d111c21974a62825902c6147c0d546d7aa5a096213bcb8916fa09dc57b437b87aa09661ab8fcf04b1097e038837a84b3097c1ab867b04b21b5c18694e70b7212e40af8cb28daf12e48fd825f06ae441a369cbb516360bcc5b7425f816e0ffc4a3825e85cf1b5436b94e3253a490c05b83ff178628fa12fc5b904be1b442bc857b0a2e51cc21d85250a4612e412c86d50e7a1aec33d857d168e23bc174830d0246073480681d116e21b4c04080c505ce171637a8a0485cf02dc01e82e6839b17140e6922d011602d44ab48ef897209642be88ef03aa074c68b85c491df16e412f84b904b21b5447742e796aa0b9c5ce48ef9f32057c33d8d2a84bf097c33b86731f99097e12c89810b71096605b83ff128e097c1ed84b90cee19cc12c8b8f0db509662bc85b904be12e412c815f089a3c845ef86f51136256a12fc25f0b7229d425c85170e4e17b47cc852d2a4623ba53aca750cee19cc36d84b9171f0c0c7cc4a75816e0ffc4a3825f0af216e42f385e10da219749d39033042e12e45ef92170dea17bc2f08267171e29d2477c8ef0ab534c60848171025d2d1e1628b5101ea2d1a695c30d1de5097e28f873d0cee19cc7ec409d84be0272694cf0b15ba0cd435b93c28cc70d3c56e465180ea01cc331464f8c9e1942650c143029a34ea621c14d18852e066508b8091b7236c0bf817518c1349666481791875319608082d09887050c0a88d348d971b2c6218c65030a34aa621c17302e2310a691d1a523dd348639085329a3f00ac0e74d1d846e18b42e44d1b840a07fc6ee4d1989b2156a68bc081010a4862689c10d1511001e00380449a1f04045934c838d720cea212cefb084909861318c7504c2035a46ec13b005e044c8e344a98de22374254427984f2320a686c69b23121b0a685c62d261e4ddc98082369807300c64c8c0492c707ec0a18962850318a41404d0988be3874702827b191134162f2901499f3140c50484ce8aff1654a6f4203840615fa663c4ed198d09e613a827899db05440a48cf8997f03f465f4ce18ce2140263fc02b1dad31ee32384c284e731fc2ca827296f72dec67082ed19d909e613c8c7a9a03085c0e74cfd8b22190267bc43d0ea5143e21e850e9907380c64142498382180c124453582ce14d22e6c3a50b9a512267ac53927fd33c63498f8e904717dc4114cef8066109a674c61d0b564eaa625c6b7189511fe306847e99c71cdc76142478bfa0a94110824690ab16b442a47af8e7e1eba66fc6810d7d336e0ec914091d7168c4754cd98d364f1a2c5c8611d223e74434881f105e1a842c58489287d335e35690c9115a408a188c73d0d520d64906420b84160c4236ec727212d19e633c86dc99ab03a498a90f299a716b485c4cd1837652c2667ce511a9a138472a4ccd8d5218e403dc5fb00f5332e0f893ee998b16ac61a4cc3a34a0cd242bd403136516861d285a110ad2b5656a8cc19d46))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4a117ce270866497a090c32d170100b6712831f19d600e406f813b02ae018c7138b2f01e610f4117802d024213ec644817f1c3a0cb45c08fe48243389c21e80f302ae385c18f8ceb007201fc0428087165e035c06c848509423884745804f09820ccc090820916b638b446889230b911306710804f1d1609bc713843d1c0a2e043a784c10f4a190c0f18975177508be06f813b00fe014c4af8e1d02ea05fc6be8c8901424cbc81d822f0069257e0318e27087a037c09d8157063e2cbc1968e0517020134090c0f319d600e47f240df80c6389c59781111afa05cc0ba8c891c3a2d4406f84a11c4a388421e804f063a0cc470b810b19d6040c017895f22d207d40e98b5a81bf04446be8173191206640858ceb020600a40318e2701be389421e812109b23fb2090d0a70ade156a031cb2f168e2d3c0318e1d1c2e4a1c93484ef1afa00c4081810b065a05cc6758e05170232240268b5116aa44249598c0f1c423894218812108e238a25aac4a11c4a38842188ca696a303cc7124063968e38745a781591c5606040bb8c891afa0444824912906520cb4432876d181e03ac6758b811c2e303c01c8e21009e2cbc0d28fe50f16547c21a842f1bb638b40318e1e969f2d1c18e8e1c968f05d40c18d7d250e38aa597c14f029a05040a38e271c2e350c58fc93919d50cf63b68c888423389404281551a86058c713815b19d6058409e80fd19121c6421e833d1c422d7c2718211191a4fec23081d0867b389c675843d0e3200e470b8d4309f60cf46ed8b2f0ede2c7c3bd8461223232348094b2f89062ba41748e191dc2096c68f4b1f887a385c3ba87790fd63e1440184c31702082458f86431c5a1aec139433d820a0cf417893108db332244ea8ceb27f6118407e8d430e3206ac2af8e27087a074471085b1827e041436c811b03ea1dd43bc895118421f7c4018e2d1c3e10142d88fea93ab4fec9748615013651540868b9b11be1a5c1cb855f1d9a087c8358c63113e0334440421d843a254232eccb9195a32d421b8b3a857718cc15d865c93a306a40d3808a939f0f5475349cd86ae1ab439c920c8033006428f873906ae014c02a871c939711c491049c98a4214744ad492f925e40e44ad492392462a5a122c60716364d0412244e78d720cda26dc4e709b635824e3ce7909ba35624e2c38b08b1270e24b87f5215d27061c087b0937f1864662420b923e1acc1d98fa727de0b5c1a7831f04152696340869b2371252634d8c55124120fe85a8a5d123d1c961d183a913fd18ee4ad865c8bbf18ec7d3451b8e4a3e9c2ef8f26843f2724a3b898b043e271c4ea853f13820e9c8e18eb30a36273ca3a893f10ea0e141c18ffd134a26fc34b890f0376272c9ac85a30b5a54444e8451b931627044ea83a7043e271c41f81670a622714a0a8875105e146c10f89c71316270431386a323863acc4a489a4907f47844c589c1074e087c4e391c3282a21d4438882f0f9220fc4d2851b92fa27444e594a32926273210fc98b2386087c4e08eb3238a270c3028947137e0b541c1897913aa29c428d89cf127e414c2a081670a62271228dc97913aa470c4e08947137e0e0c8e289c30c0a151c4c588891d9a14b44e2851b0a82189c96f89d0965b0d3c6944ad78e760d6456b4b1b8c0e1bba37dc6930e6e1bdc2f186fb0a4242fc1cc92ef0a663bcc5fd4aab895a28bc34f8a5694eb1c64077923d181d20b6354939a8bd73aa47fa8cd288a7114c41684ab23923bec2f58a7526ed08b6229847f0e7e114c306863115563c947bf80ff25ca14840d3856e845308b41144af78b722efa20ac0e909161052576d2b31c991546576855084cf2b2419d40b592da06dc05a82668caf168c307865695df4f144214aeda076068256ccdaf27c12b5e16494d88c9f2d9c1f8409f813e193a560c09f1a452afe04f93bc9577027c6634aa5813e40b2456c09f11592a7e04f8cd68d93027c3644a9b813e3d6a4afc09f12bd2a6604f8aba813b027c04e4a97813e4ae224ec09f093929d604f8c9c896f027c25b4a69813e3bba19fc09f067d115604f845484bb027c12e4a5d813e46023e3c09f0f8d260604f907292c3027ca0841ef813e07ba4abc09f224d219604f8864928f027c4b04939813e4a8a49bc09f21c1244e04f8a5c9223027c88248f3813e4c0a477c09f1a95236e04f8ef891a7027c999489b813e44d218bc09f062d218e04f92d89053027c86047e9813e46123c8c09f23dd1db604f914a8e8f027c86c4727813e20a2363c09f0d8d1bfe04f8ef6814b027c05246f5813e244236fc09f1e311b6e04f8da886e7027c1b9467d813e19f2369c5f9287d19ee34e8ce88cf30b5c64145018272140233bc1d90d723ffa339c8611d2221a441791a90cb73d5c42c83a119b519462fc8605141517be16b935c8bdb027c3f445e78f3209b22f0c38b1225173629f8f45132517163038605135516e653489a90706269a2c4c9f1070627722bec0ef0f2d15e634e85788af72b047ce42879dbe027c07d82868af31864a0044b9814245ea256c69b291d129631b8ac888e7027c95a443b813e3ae21bdc5410a7e284a1b6c61b0c4e286a1b2c6750cf10d261d088da861f10fc63d430d87060d92173c6290b990946238825085b702ac64c42c581c62bb2159c143069109de078879084d30e5c6244005886e) (ReplayFast.packedGroup 6 0x13dc471409584c61bc463a409381c600dc7f492d6800b02540028e27029604a46754005812a024c6d1814d1c2e00146a18147163d024e2af852f012a00146a18a5d19d6052c7138513000a350c7e880931b4502560f18da3012a078c6d1802d01be389c71480051a8638942b589cb09de303c0f9848502b204ec884803125662d7a0f9c1e31b4600b47148e2527821e247ee89cb181e03cc879833c83c7037c713851301be389c2af80051a8606fe7e8852e81bf00146a180df14ba33aa094c00514ba350a06fc5070ade141c2b280051a8604a401c89571c4a10f40df8d7d2646041c92f876f0ee2037c26c8757181e0c748f8802f0642381402681e322d243fc0fb8e2d121a376a0f1ce0500c229d438c826f155a442496681dd03c61f1c6ed8c8b177506fe71280051a8604a4a5e81f30a9a080a094c507000a350c09493231afa06fc7e885650a9a07cc7128203a5e61c620f9c0051a863f4426c8155022238a494f854d1c4a4bcc5af879703df118423881f2837f141c2b741378f1a0d0c40441298ee21e2c09b8da316a204a209bc137000a350c70b80df181e1de440187750072389421e850d09b247c43b684fb1f0a2e045ad88d106661b7a09bc0df181e38943b68718825300b40ce40df8ef2200c3ba875f0a0e38a40028d431c4a15bc21e847102aa143457284d9190d017e1048954802303e429880d8800b04dc71280050e321a9c0f74005802238a402f8e270aca084467580051c4a10f40a28d7d021204a490a8c8d01be11c40f740df887a14344038fd50f2e121488493cd181e023405740898eba3f8428640059c4a10f40a28d7d09b2138c7108089181e1a9c0488471015e1d643b18fdd10020d8425d84c31c3e1214570800507e64d1c716408989c638846be812901fa4b346448719191a0224230846d037d02262718e2109ca136421e814502b6012c66a848520aa387c04489511c5a080c6ed80df041207f470b8e05060a0c5206fc04b028a080c01e843d265601ac7e387fb0fc61af426188fb0809022604481f508460fcc5c5405f842233ac71480111afa0424712855f1c56062406f8c0f01fa097471083ed00be13642448415255512266be8c890e321e1a20ac4451dfe0264264871087db3894246833c80bf06240848543103620743bf87eb0ed604c4033805f250212ec6448461255509760c48109086212242748543103620743bf87eb082a04c4644805f25964aaa108c0111afa38a409f81091c4a046c3b787751fba1d7c12e8e270aca10f47f684d909c638841b08e1f08da2b9460780fd259a1c6410885b086c3493c82a8c890e321214940425d827e00446be810902361de43e98e250abe38ac898853709d211842368e21037f282470f40119c4a04a40088e1f037e322438c8e291d9a0974675813f020a0c5c60782110db238ac2b288c11c42144c82a425d9d9a38a40df8c890022387c71284c91c4e15944ea8c0f08e20744710854720a906fe712876d072a4bcc0508c0f090a237c3538ceb027e04140df8e21086238a4117c47109764ed408d41bfa5e61284612401184ba33ac082813f1c4a04a41f680110eda303c0008e28802304a4712825d19d604fc08283ed045e10dc01e804b19121c6425d93750ff61fdc3fc81f50ee61f747ee8483080a100417481bf0022376c06891610326303c1b08e2a87db12149798c89091a38ac7148317181e0d8610886d8862f448c96b425d87fe056c12e8e2b0abe4bfa12ece25045e10dc29c8c2519121c640c9848d254908be230846f03e74fec60740d5832606246448d7d072a4bcc06a88de826f368c04a8da31c4a03cc90f40df8d4e0244238910b015d02566be80938126037c04a802d131a1a5c18b802d131a07cc1818ceb026e49e474e8d4283e706641f641378d2e136425e8d4309ea0b5c33e40df805a06642b78996812b024c01682e91dda33ac0a380951c4e067c3c5878d0ee23f848998d43297a1364286843d1c49025604a802d0a26265a04ad2791a86024c1748eed19d600b48098b9919d5024e0cc864f033200b49f4809307e20dfc1d08167131e458c16a83611f5e21ac04a89a1204a266204ac2e91d8607544cc89411311024e9f4802d0332193c1f883a107620ecc4c6898f1316268c1cb83990c52262406989a0805b06640168c8503e6350c0be8e2b1c4a037c5a8804b18822cbc5c88b8d026e38a47f2822f034a0974607878b0f1e11c47ea87eb172a02bc25d84c30bfa025404993990c3a4d8a12ec1fd06363812117c02d03321db46424137805a0664642813703e700dc0f7c76d181d04de0168d4302fa38ac0cc8c850e1e02845a88b2f034a1e243f28e171c4a037c0258b791bb61e340288c411fca2ddc0fa8b811c5a06cc1498c1111a207cc2bf8485065e161c710889b082e0fcc01a40df887a10c421b8e271c42387c031c4a109d64152016c02d1c5606040bb8183191235f470e8111063a02840cc864f02dd00b60318e27005a136427b8e2114ba33ac01c8b510866013c5978753005a08bc6be80df03de385c5c08b5b11a204dc3c841ef805a13e427b819912ae0c7419083190d2e3874702817f03ee07f46448ddb1c5a1b240f783ed0726020c12e8ffa845f018c713802d09ee3884219804f09b22cbc0ba8e1d063a04841178ceb08e6133470f803d16a2)) (q (ReplayFast.packedGroup 6 0x94e468867c849f1f3443a90f8846b13fc6709419099d0846198825c839f05340788b0682530814104864a82431cdc7db40b99b6e29bc6c440a381461f1a003c68d22361a4c094852d288e17a40908723146a001c7ae80b8824326c44cb81290a5a116c50a9447146e28ec2a08a6b10e21f2409081290732511a094c12928d628d2094c5390d2628dc28d8a3b0d364ffc43a88731ffa2064a128a3082430e3c4ef93f513e5037e1d589c5069e422c1c585e1046a297459640d58a2e011205cc69318b614ba055d09d06a22a6462e40a18d723e7c0f88e8b0c7207b4119841f12de25b409c90c681270c04469402d8ce2133a012c02d18e601c401180a1024e30ec448802519360bcc0494025804a324402a8c8100a6313c1df83d3194a09dc00240a1804a0d3c648402d804a324402a83df0792001414a845f1111009602a8c8100a6313c0a181fb015600940168c3b292e2f9a016c0b9015601540298c8103f6313c0a18057195e01bc01084fb017e028406a87830266000c3a7802d183a31ca06ac02500aa014c64081fb189e050c93240b9804a01540298c8103f6313c1a08057195e13ec5f78037014202e406a80ed11d2001206ac14324cd02e601b802500aa014c64081fb189e050c27d82db24cd02862178433195a132465b402580e2008c012807305d2028463c81cf0172096c64d82ef0b3102e603982e9004a028463c81cf015601540298c8103f6313c0a18057195e2fbc01b80b918762f9c17787811936094c00280ed12aa483c65e40a185d2028205cc2e904bd02ae0298c4f00ae32bc2748cbb09c632dc02a8c8103f6050c27d8cb5086202ac2af8cb918e6307405c8c3b09922ac465640b9820a513a055c0b905d2014c6278057195e138c65b84d90682009454886bb0d5a315c0558cad0992483c58440b981aa32b40298c4f00ae32bc2748cbb09c632dc26c8055190207ec038807509f632d405c85290abe1974639879f0dd903560298c4f00ae32bc2748cbb09c632dc26c8055190207ec038807509f632d421880b90a5213242af8c3b18e6041460e944e8173015c657843100a601541a08335189e32040fd814309f61aec35682b306761f0416b887b01723e12055ccb500a601541a08335189e015c6578c8103f6050c27d803d01560acc3e092d10173232438c83cd18e502ae029834100aa0cec16b8073014206dc63c40a180e2008c371409391da31e202fc43d02a21d3a016c02d25d22fa2016ccb50c2a462c0ad80fd0356297462784c9099a32dc0a2843d005a049c0498103219a1432016cb0d072e048c17484c9196e10f40ad80fd0356159420384cd0c2a02e452e8c4f09f63184084805f005a102c002871920d60f2401a8c9110f21b5a02fc0fd03564854440805e8127297462784d901fa056c0938031004600a496180bf00be32ec22984e109d232dc9598cae80bf118430a84d901fa13ec2af8cb7099e32d40a284e3081210f4657808b12ba108c3a381f50e3212141279375007631e2016c3cd0ab2102a002c02d1b46037c6a180050422017c6468d7d030e38741e48e17028603e402583c3164e2ef43b68e1919d6389c6078e250d4e0bbc5748039157a10f43ba8e2d19461d7c5ad9239047642cc847405f805a368c06f8d430422017c7158193191203546758105032a38741e48e17072a0a4c5c083c3024245da02fc02d1b46037c6a180931c4202ac714805f19121db497980a1072a303c2428e250d4e237c2188ceb027e08ba02fce29012638840168da3000a017c6758b9b181e38942388a4680bf00b46d180df1a8608440c88ed51c2e050c70e83c31c5202ac0498e21000a046c3ba805f27f603f45de84611c4a0744713405f8ebe00e40168da301be350c0a18c0f011e038c96a8b65252e017c230823b0486387c5988e2c8157024c7108211005a368c06f8d43000a0054082812d19d62e6c5938c0f01f238946448b5f24a61f9c7ea8128812700b46d180df1a8600145738c890156003400a810519d62e6c6078e2501262b8470f40ab842200b46d180df1a862b9c64481911c3a015c00280ab181e03f45cd93fb07922ef484183c319d6385c70c82ef12e2277a055ce29042200b46d180df1a862b9c6448191000a023c0718ed51c2e050c1318ceb164e5154712869708e24b5c3ae80931c3e10dc98d8ae116b60fcc2679291096d024e01b802d1b46037c6a1804b042206440028ed51c2e050c71280e31c524b5c3ae8b771c5a11c405584c907f6389c0498a051702459c8a686fe84c738a40168da301be350c09f83171c4909761948864805b00b4108c005132d080e2c8849f22a107de7f8813483e7549c1a341ef828243da0f1c4470afe165467740df81be3892090c2ef1c31037e0aa8005035604841e18e1d01be35f400280f91912062c4cb412181be35f452e8ceb033238640f188331c2e21bc3bb87c30241078e06f8d7d1c3238741ae83e91d5e0c6419281550e361fa443140df800a24b407c8c8901be385c18e83211daa381414a827b043d037e0aa80052a5e303c49680f91912037c3ae8129a5ae38a206fca5d19d605243df8fe1024238641e18e29000a24b407c8c8902aa3dbc06f952f181e3f4426c81ef222a1c5c9438e27087a1432090c14906fe0d0417783e902420d1a06fcc89090a12345af8e2b253e) (ReplayFast.packedGroup 6 0x10ee7668996883b265c03c89a1045a21847488869105e0b6c4d18f5707421cfc15f87af046e2bd45564415883a087c20a899d1056265a20ac41d043e01e44d0822d10c23a4416d89a3082a3d5c9ea899a882b266403c89a1045a21a440f82db1346186c20e821f044e17e41d08f9f13360ad420a8703105e3d342d281d90b160a5c31f8992883b47344c78079134208b44308ecb1d220b6c4d188f5074a26349e386a3128e265220ac079134208b44308e9105b6268c7ce899b239a263c1fd93d5043d0fee314948a80f301e44cb42bd87021682115d13f13350866745935d083a0af203cc68d00f21ccc4ce4079933e266416d89a30d3601e44c68ce313120704669885510421cdc2838e9119ea159203cd4bb132d01be11586971db601e43d990bd01fe0864037851d208108b64cb83fb133a08b47b4852d082a26442f885e9133e3a4ca408989070e0e144c689c5131d105639f80191d9d0fee16d89a3045a26647b48ecd0a5e14b49aa8991132617a4054801b082a266c21d89950a763d141fd8875133e1aa403d443ba3e624d220acecd13263da44c884b10a5a113c16d89a30b4a468c20a89950d2e24d220fc51f0ac9105616d89a31d9a264c53f89950a26134c52e8234845b08b44cb44058d2e133a116c97d05b62664202899d0a72268c373899f204a08b44c885490a8e264c4ca8a6b08a221d441794a3133618b4a408989070e0e1476e898d2922263a116c37f05b6268c4cf869b0e7e504c10f822d0c52264c382841513120b246859480882b21d4a09821f0c1a0dfc16d89a3133e1a6c4cc85ff0dce0e1c76e898d05ae113c482847f0b46512c42f44058a7240941fd899f0d1e10144c683830876263a013ceab02da009c00d44058a720fec2f6899e87f70b6c4d1869b0f264ffc4c683ed8d2e316216dc9970e5a51c44cb401b80360b6a13bc01b04ed028600d80a087af006c49743cb803627221e2c01b13a10aee00d82ba8453006c11440b5803602d21dfc01b0c750dae00d8b8686c3006c631435580360d521aec01b08b90d4600d8a60817b006c05e40a78036029a1a1c01b258d0cf600d88e085ef006c32f42c1803625c215ec01b12d909ae00d826a8523006c4b34279803649d20e6c01b1f11022e00d82bc80eb006c4ae40738036256a038c01b12b101be00d8f04806b006c01a40578036022a02acafd108d014e8ef829080a305f463440478c362a82012cafb1241008e26d89c680430e8474a401b804a0e8400d88c500e201bc011802100a2014c03980750a361a3446688bd0d36220402a804707320e6c1c7888d110a225c0b791ad076208fc7d7821f0a7221dc85b404780362314a14804680ab006c4628047004a0f0ca14404780e201bc0d5802507560094440802300420144029816f0e620f1400d8beb11890096023802500460084028805305822202023c06f00ea01c403980250036231428d8b17069e2234466889700aa01441ef83d507c60a5410f88af074a0bdc7618884804b006c85f88c480370d0c440802300420cf400d894f00a2014c11f83d1004a35940c28d8e80370cf41d5801b119a073445b861b06860cf41d0870b10e22204375807100de015c011802100a2014c44b816f01a617444428891072e011c0d58731079e1d0475584b3017e12a42ad4047803623340e688b70c360d0c19e83a10e1621c444b85d1004600840b7888110f2011c028805306a209e439883cf0796157438a85bd0d961c4c1028c4314bd0d4619e83a1003623340e688b70c36225c1a1870b10e217444488023004205bc440805100a60f442af83cd07922cdc002864706a2229c351833d0742006c46681cd116e186c069888506861c2c43885d111220e5c2fc805500a61c7416b88bd120a22ba1a8c05500a619e219ec3431102006c466807100de008c010805100a60cf444b816f074e102c4728c6d0ac206aa1a1c8810036233429f8541114e3a3444f433d91020144029833d0686317c443885086870cf4440807100de0144029807300ea2c5c8e6834f07aa0f8c4429199277d0cf6440807100de014419e81ab0ac200942a4889f019a222411889cf162d0cf6440801b039a1bac02880530b5e0cf460f8740867b22040288053003623340e688b70b5e186c2fc873d117a4b7c1bf8c53115d0a7e002829508be087a0e6c8a900ae01440e68f31113e1cfc47e41cd867a0734038806f053e229c2a381aa853f0734038806f0356073400d88cd00ae0144029856126a2220444f841314fe00946ac85a3032208dc1e68e58839b2204454853900362334011802100a20a7c0b793510a8e227c45386a3039a22cc1a190b71ef622221a1c343139a22f21a1c875105e528c457433d839a22ca14fc05100a61cfc398427980ae0144029836a839b015c02a862d21dd006e00d8a83116d006e0e688bd14ce22cc30c86eb00aa014400d8889076a247431e8295053e221415082311692331200dc07314ce190c03a81cd0b9622f419e8897116616ac2fc807100de015402880530766247c58b801b111a0f841eb838304f24cf219ec3af05be1acc7f141cd94ce014c03981cc8603181c2ee821e85cb453c2688a0909f90b6e08a82e502dd0ace34d91cf124109de34b89690cf9098e30a874684bf18bc477425d8c3a1144258849684b7150431380cd1385))) (q (q (ReplayFast.packedGroup 6 0x17fc48385852856289c1ff844f0c5a027424041eb935e27c45168385060212a451481e92826288a0f4ca2d095228a44f88a03144a15c43438467043e07a44d78385163621a4430882f1d220afc1d881eb0e760d5c3e783e9144e0e7c475865a83d70ec415f8223070a2c6c43489011426219c40c8a2b095a13043108a2722fa08cc10c41e9895228a45018467043e0adc30786330762506c7dc936f03d207ac955839703a611fa233c605095228a44f88b430e0e26bc4ee846714562b5c00c8a2288cf18144f8870713ba2d0c4d783a5144a1a1c66c890f10ea21c40dd8ffd28661d242c284671f7512ce1d380788953136c51189dd13e212a410f84b3145a2c143d8868d095912ce26d84a9043e27c42fc85890bb912a625484b3145512a630d869b097a27c42548a2309be277434283b100f20e9c46b905d11f228b44d783410e6e0e6c97c44df897a136e4f8861b092e015451689af0983122403c44bd944612f48e689ae897b422c4ee83ad097a28b42fc869b0c360e1c75492df10d2219c29c882f103212a43408c3519be1b0415085070682159c7cb87651fa2289c86e8334897b52d4511448f8d0a16b40e08822857b01e406689f10746121425e8a2d0a361a345178a2b1556125c1bd892113ba21d415e87f5135e097424744bd93e201e431584bd145e228c39389dc897b0e8c06988a3135e01544ee44a98b4616ac89f8a2680ab12cc515870115560e5c16b8a250bee12a42d68054896725f451144a9892e28b42fc82e90c361c0445088a514562aac2d6890f0da6192c0dd80f510aa23ec21e86d6892f52ec003448f958a280a244c3a701a50b9611a91fb05c911fe15b822727c511ae4e68d1d28a1117e89f86b726c22b1c7b6938d28fe2a5a22ec5ad1869005e00b923e88a7412419b443b8a2647142a38ecd046a107652e82e4852305b414843fb99820fea20ac6930df6134c7558d1329110efe3098b6918ed0c4e37d8f6285b70b5c34b831f223a2a5a154ccb521be20ec8178c2884ff0d3c9f783350d720c7a0edc6a1074a4f1c43a881f105e17e438386810b5615e42c69381056623e40ed82a908662b2a116c0cd0c4a14fc209885d0932168c2ed9089046d007e00f862d077d007e316801e84171cb44bc820a84571cec05041f1941e146c50840a186ae1ab462b82df0d8e425a03cc87f10fa0b6c4d18079134208b4434886710c21eac791881f10323a4420a89890c0e0c4c4ce861b083a266c2108507014207b410f8221054a2d0c326898f087e1adc16f886503e2267c340869b27fe248436185b307420d0419b85e103b2263413f8387068a12340748b4d048d07c6210841d133601e44d082db134607b410f86b7082a26245a1898f05be21940f892f7131907c603c89a1062626740f6821f082a10ec4c441ed8142168c11540a1883a266c189899d00f2268420a8989045a21a440f8a8d043e44fc16d89a300f226841168869103e0c4c4ce84151312181c42982a1151a087c30d84210a0e10744cd886710321adc0f8871f07620a549f781ed014249dc4c6839f1a022654344894b0d461b4435f899e884310744cd82db13460c4c4ce861b00f2268420a8989045a21a440f8ffd08421aa422985a3151a266410f90b9131a422c4c780d30742332a229c42100f22684189899d082a2624115821f0d22263421dd343133108ae20e822a884301e44d082db13460c4c4ce822d10c23a444cf93ff0a7210844ca8eb10b99108616d89a30626267403c89a1045a2184748899f12420e849ff841d1336186c20a89890c0e21a440f84210142087a210c41d133614e403c89a10626267420a8989045a21a440f82a5151a168c21089931ee63da44c8441d85b6268c189899d00f2268420a89890c0e08b44308e9110ce2064434881f105e21f443f86a11f3a10744cf8681273a16ac2bc938119be40a40a882ad0866137c3a9441d883a145c20e86ab05b6268c03c89a10626267411688611d223d5c1d08415131221a47fe843b131e2b7c4c68b01133110ee16d89a300f2268411688611d220c4c4ce8f9d0a7215cc30d84151312181c4348223284e113c339898d0a6a0c3220ec2db134601e44d0822d10c23a447ce899508761732189c2db134610744cd8079134208b44308e911eae114c03c89a1045a218416d89a30626087c314841d13361a847488869105e49247ce845d0b1e0764420885e88bb14e403c89a1045a218416d89a30626087c31484151312181c11086e7083a266c2b98837089e103424794991325114e2298079134208b443082db13461074436899a88a70b6c4d1841d133601e44d0822d10d220bc42c81d90626213c35088611d22219c40c83a124920b7c420899f0d02337c7ce86c109be0d042738994883b0c4c10f8079134210544c48607045a218474888691ffa0b6c4d1841d0b4616ec4cf89990d02336485c8583249233444c6441d85b6268c20a89890626087c03c89a11686263c80382210c52266478194b1131a11ac4c89495132d0c4e20e899b227e0c4c20e899b082a262403c89a1045a21847488867103221a47fe82db1346168c2dd899f13321a0434d90cb21720e842f7898c862710744cd8415131201e44d0822d10d23ff416d89a30876264c313853b132e26548e28991227e168c4cc85712172500c4c68313131d) (ReplayFast.packedGroup 6 0x228c51a4233808627cc15b8055146a186c244899684570e9c4cb40d58d660e8403dc16700aa28d49378eab004a2812021c055146a0adc8e689b10086087c06f89df268628c2021d1cd13620adc02a8a350bf208c41db80431476186c84589df1d5221a47fe881f1f3e28cc5808a3080873a7c1bf91cd1362015451a82b71dd2010c62581d9146601ec51b86810b1a478c58d407b8c7a274a02ac055150628ea02ac997056e01544f9807b146e03541d4821f239a037c38f89b113be28cc75488691ffa4cb451840d5946e01544f9899701aa277c1158f6b21963d5c50a853f1466154c511422b856e21c43a48ea925e9035602a80df13e501ee02a822b13e501564cb82b7074e015451b86810d3601ec06a8f571865035602a8997074e0adc51b86810d3601ec16b88710f921d2433389b1072e30f4518407b86b6001c15b89df12e64d2a02ac73b0d76265c1d382b700aa288c29f86a30e1221c43e487490ba2199c4ef89b1072e518c2928a9e80ab427c51b40478c36187455a4025849e01ec0238a5901aa295434d802508a20af42fd807904b64f7c10f887511e2168c2d58232808f0b64127807b01aa009430e85fb00aa011c4dc827104ba279c3448a37126a2aac3dc91cd12c9097616c805501aa009415e894714562aa45a28a48808f035402a82d9004a0af412e869705ae19f434c82710c3a17ec382804710ea21c41528749043e422c4fd8385280619947d6425d80aa0b6406a802513ce3aa44308e911e8a28ac49a8a3680ab0b640128451057a01541d7825d06fe0c442dc43af80aa0b641278025057a0eec5a283ae877700941388a6a875f114443a8871103e1d243698e930b560dfc188825880ab0b6434d80d5004a0af42fd83af07760dfc4a38b4505ae01547a28aa918aa28f21ddc6970c3a17ec74992df05ae21a429d867d103e015435a811f0da50ebe01282d9075e277c49a89dd1e8a21d440f893313c10ebe12e837f004a0b641278451057a09c43c9927d06233a7c03c825b043d097616c80250c3a17ec12e92de85b301ec06a8a57236601ec06a8a57049e0094228861d057a17ec9c88847108a1d24749837f062226f445a94ef21160b6403c821f26b603345788838862317ec1bf8a57239a54044a382d715562bf452243018a2615a2154c5410a7a28ba06ac97d01a909c612e802481ab01ec0128451057a035428b8a3b1446265c29d8f451552096c43a8a33199a087a06ac07b14760adc01284510c3a0af406a853b1e8a2aa443a87f5103e124c369840d0b46265c519825b0d52416410f40d59446118406a425d8a8201e206ac6ab01b61a3c52e8cf880f701ec06a86dc80f701ec180854b146d01ee180825d043e0c4415e80250a9618f429c824f08a215540228a2304e228cc357807b10d23a4c1bf8e8b20aa133c59e8697077625ca12ec301004a0af4137825d0a9e01e4066872d0551097629c802500f2033412e87f1108624cc51843118a960ada180c31106010e6e451807886230ecc7964301a94e009422882bd06020c44511839b0a7a265a1cdc27114650c46831915f076a0f441d7821f03d201e4066853d1962371c41d902f18a10c06a538a36849f093ca148006849f0dfc346802508a2187415e851b071e0e6c1cc8301049e26a44eb848f13e9093e228861d0bf60c4403c861d0a820e9c36685d910ae093a188c6e9137a27ac52282230ae21d54669430193f626e44f38a5714821ba41118f530f9a4fd403c40258602287c2278301143e009488d89ac804b107c23389ef14420c4415e85fb004a11dc10f4025874a0a940124477883e119c4f78a21057a17ec23b943f10863a4423fc4b31241119e20f8a210d360c441808a1f057a17ec8e689ad071e119c543441f8602146c50f43118602287c30d8310860328541808a1d057a107c29c854b14424ffc43a881f0da616b450b441f86022874a538a210d360af42fd841f13de11fc10f8477287e211c422874925c23a4c4ed837f05ae2bf450b447f8602287415e83a50d9a285a23bc5a30b5644fc50c441f86022874a538a210d360d6c1d591cd135a11fc10f8e9f293a107c1bf847713b511fe30d82bd0bf6119e152864d10863a449fb8078883f288430d8301143a0af42fd86d30c9a16ac1508a1922fe14b4038852e86032854180873d083d0c06180854b14290c061808539057a2884a328875103e1b4c34789871a310c06509854714290af62308b1309620af4510854b060212c415e915314410c0625882bd144211843968b12857b0c0425882bd1426251c2308b1309620c0415e89351425113e3468a1c860312c41808a1e8623146c510430188c22c4c37d831306021cdc2b7945516490c06a5d8b12857b12c4188861b057a287418088750d02501c9a98a168623218474883018c361a8c2e68704857b11844be8b12856f001c51c4233a27e292a10cc619236d003e025820105e22ccc24187610eea003c5e941eb97fa2fbc0bc8c04824b1cf41ac851f299e0c4429586e1233600b409294c3042e07320f4c1e9145202745418a2e83d307ac0f4821e83d7288c04e947d145d07a615e8a13013a4084517409d895228a4a3584a9145202744e68a22813b07ac2548a2903d2183451689f114561a04488821f074a336443a88711ffa17444ee839705ae243c51281bb0ae2)) (q (ReplayFast.packedGroup 6 0x2e0c56692e7119e08ec0e28b6081b31f640328b4b018a2ce428383ff25fd03163bd80331646016469840658132019205ec7e30fc200cc591804b00b215cc222897703ea01ac07a8b83191e084c5b9829916c1026621b8ba680cb1f8c3bc8033164601948998b0a80cb1f6401e80331646012c2bb857500ca040c0868743027a2ce2032c03d02b61f8c09380bd1756019404c40bd807a056c3f18127017a2ebc04c8561176502f63cf880700662c8c02c84e10a1902660198b23009601645938d0f01c22e0c035820503fe2e4c1828b6080f705dc03c406781222b3202ec099023900ce02c80c516e600cc0ab831d1742019c5d1805d03ea07f40fc8bb11706073408080fb01fe2d2c5758acd02fe09ec56d405d81b22c2c01c8067174600cc0ab80c516e6013402e8bab00b215dc2ba857303c21e9c3ab87a50fde01ec10a8ba7087a45b43a78acd01c203a46108aeb174a4424242841680f701745d5807b087a2e9a03dc5770ae603145b981e10f421e542b88b610c6a00cc06c87a7101e1e94585803900ce2e8c0ab804d00b21d3c07080bd176216d4156807a81b3019c5d18033064a0c64469406780660c745d08157018a2dcc02e8bab0aee15d42b985710872019c585810b033e07f40fc8bb11706100c3f087d90f4a1f940f2827b15d623fc2238ba50832136409d406780ba2eac21c8033063a2e840628b7300b215dc2b980670fc21f8c3d2877903c207940fc826f04f62e0c57580fb20760362019c0c516e601745d585770ae62e4c0fd81e10f421e7c0198139174500ce5c980c516e607ec2bb857303c21e8402e8bab0f4e203c0888bb104362c2c8598795043a2d849078033235e00bc0158217036e423c755816f126e236c980862d24d508762bb857105e2071a10dc05d17562e4c2bb8573018a2dcc0fd81e10f4e203c0888bb10216054c0cf8ba30126049a0dac21b0399024e2258add0126085c35692c8833f15dc2b980c516e607843d0879f00ba2eac09cc5750ae22be2062c32b0666094c19080c502a6042c56e8126818b0c845c9805d17562c2c85980c50f7a20c40888bb1286a09b45b041118ae615c435e8209088216da062cb0b172615c43b88795018a0c545b040678aea15c420140658ac62eca02ec05d161615dc2b980651696019c263895708e62e4c8598ba102722ee41788b61022207840da8b73286a2ec2088c7a10eae1dc43c4928916724a1c5d78183033d019e0328b4b00ba2c2c2bb85730ae22e8c033832116e6044411540679746019c0328b4b00ba2c2c2bb85730ae22e4c09c821d16e608ae0f087a10ee21e7c94482fb16722e942799278843b0c5464f8b60827307ec1008b7316c20cac1998252822307e403dcb8307c22eca033c05d00cd019602e806500cf1a5c4ab90b280cb017458580590aee15c403d8bb1067a2e0c08887e300ca2e8c263806712ae2d8468d8b9305e2071c3cc8ef0822301ec5d8805d161615c43bc879d043a2ce40888ba3098e019c4ab8b61018a2e4a088c11122522e947e884d90aea15cc032842f24e101ee09c805d161606d45d180650fb21f8c3bc821d0fca2ce403d8fd0843b016488f41b58aee15cc2638957172608240f08b7306560ccc33e413980ba2c2c02c85710f421e9c3b887950f3e1fbc0328ba3098e255c5c980c516c2019c5d8807b1fa2036688f8b3880f715d42b984d909e62e9421a841880cf112419e920f211e085c01981b506862f6c8d740658aea15c41a68ba680bb017449c8b9302b207ec032405da3f605642bb857300ba1d5c0f0806596e60ccc456405d92720ba45c9951500b301645a58147029e05340a08b0b17562e4c49c8b2280b301942bb85730ae201645d5814b028a05445858b2317260c845b981e10f421e548fd82e9060a01ea02cc05d00b201942bb85750ae6019c591813f02862c2c5c9813916e607843d0879501b22ce40848745027b025c0488aeb0eda2b3206cc5770ae2515441a80d88273019c5918143172604fc585813d064622b206cc2e900f7071c5b0406780ba016403285770aea15cc03d8aeb00ce040c088810b16722c2c04b81490e8a2e4c3d0832101ab07845b9406780ce019409e85770aea15cc8f891291e1a13645d284190fda1e940f080d880f7019c032813d0aea15cc07c80d523e244a478684d9174a10643f687a500f603665b9832106562e4c4328149161503560338065027a15dc2ba8573006200a409c8b35021603641378b0b090a05245c98321064a2dcc0ef87a70fde105c5d28445043a254a03dc5770ae6078202ac07f25cd010e0189258800f010c3938006808728ec003894700861a8c511404380aa28d451d8007056e251c511899728ea21c43a48a31204a0dfc00382b700aa28d42fc82d7146231542f68a36800f265c02189f3000e097410f400793be0adc02a8a350086001c4b9822b189a21a440f882f01aa175403d89b1044e17e41da8ed3123a28dc0ec858d1f3e28ca115c0d50baa01ec4d882b713be010c4f98a3b27aa28cc35088d7132d035615b8043000e25cc4f98055146a17e406a8a3b0c3608ac32c40d5808627cc4ef82d5000e25cc15b8055146a17e41868c4d10c23b2c06a835e80f7010c4f989df056e015451a85f9044608cc51d8271043e0c3435983bd00f509c603c804313e609764ef82b700aa) (ReplayFast.packedGroup 6 0x2c40a3893919fd02c6059827b0161016e6d880d9008652f46c180f10841010e08a8e4d01b236c40678e37029a010c72880d5025a12849279109063e392c7278c190222016c5a9412d8086394406a8db101b2033c27d831f0221010e6d88e37029a045472680d9019e05649438d83008606743c48fdd022e326c8798485256600c409d4117888a4964018926880874a1c6c1844501b236c40b992690086326a08acdb1009e04549438d83022e33fc01c812d1c6e04c40b9817524d2326c723802f0052044c198867d023a00140e787ff086a406c4868e56826304549438d83022e33fc0838db1019e4942096c115250e360c08b8cff020e36c406780f124a1045e06c831e822b036418f8e51086636c40a7804f01b2033c67f8111297a360c078819d0f161dc499140f182ea03c2088ccff0222394204cce3704020262088cdb10072053c7f28e371b62053c0d281371175026604c8dee81e30c7472340d99b62033c26c84ef09ee39340278e510866297467f80391b6239440a78fe70ea5035621e8e4e819f03cc72740999c6e07ec10282091c12386404c8e56818b013c27d924f1c9902f6242848b25e6326a058c3211c110266a1a845505ba048c78040678132019c1ef8e3681330cf4728810111a2084c0ad810b021a260c6a68d83234a3934727828b0512138c64d840b022d019e1a08029006206cc109835103a5019602683df0792001412186cf1c8d0166107911e807b118459840339faa20c200bc03d002e2d2c0198b2302fa2ebc0338bab00ca001a01ecba7002e2d2c01e8ba300ce2eac2648b0b00662c8c02c8a79278101962ae8bb2802f00f45d18067175611245d380331646012c02c85770aea058c04c8b390212005c566803701221d0c3b780b115d603e402b8065223e2c2a058c033164604240c280d480cb15d42bb80331646026459c8109002e2b3401b804b01221d143d08ba701de00f45d180671756112402c808103ea1d34032843f1761005e0338bab007a2e8c00b84c91615005e01e8ba300ce2eac5d680331646026459c8109009601642bb85750072046c00b8779011a025c3e98aeb0162136405e8baf09d214dc5d28461141102f601e8ba308920d0c07e855f14da2f6476980d6816300cc591804b00b215dc08480390aea005c04b8aeb02361dbc3f2808d0ae644c45d793cd259a121420d8ba48133019c5d5816301622b3404c85132a5d02c60338bab007a2e8c5d6803316461324585810502c611245d3804b00b215dc2b980ef062e046c575876f01f20e543ab805704de07d40ef916916e610fc6358bb08133019c5d5803d17461324585803908922e9c0198b23009601641a1876d27f64ba423a81f515d6101c0748099174a10c492d80d88133112482a8ed904c618dc11484ab022a44e2033cba700662c8c28380c5169602f40888067020a04240968b0b167202645d64067818a2d2c05e8033164603c45d380c5169602f406780b11672019c58580590eda4bcc5668485175a03bc21e822e816300cc59181870161019e5d68507022210f40198b2300b2026459c818515d619540198b23009615dc2ba87430eda019a04cc15b087a0164a2a82e901321432088c03d174600cc5918039007600dc5858b61159a03f43b68aeb030a2ce4a2a810d27f6026c26682c103920d82067c0bd018a2d2c0198b23019e03c6575819101632e841e88bb2813310f401e8ba300662c8c0258059100a201c40587e51faa1fac04c8ba5088603c413c8c21159a038408080f908e23e145c18aeb09860aac05840f1901a1e6c40180331646012c02c85770ae207d403581c701ea2d841098b82819f00cc59184e1019e2eba06ac0e9007a2e8c0198b23009601642bb85750e8a03543be8485091604c45d284d920a903562bb8575152503165d38033164602f40bc817d15d62ebc5d6876d159a0314067c03d174600cc59184d909c6493c5d240c580662c8c0bd8ba102e22ce40bc8aeb0cc22e0c0be80f3087a012c02c86690ba6175c332803708e2033c58388010fde200c25d830f0132143c24c86c110321fca05ecba7132e10f401e8ba300662c8c05e84d909c62e947669054817b00cc591805903ed02662ba857309c6106201ecba7007a15d42b8834c807b026401e40658aee15cc0af8a8101a900f60328b4b0fb21dec3f0879b0fc600f40198b23019e02f40708139022102f60788b0b007a1f8c0628bab00662c8c025805900d602f45c1820503f207fc5c98b7316c2234419184b6817b00cc591804b00b21f8c01e806b03ea03145d580f11616057c0328b4b019e1f643bd87e50aea15cc5d380bd15d603ec4bb8ba5082e12147fd811183de2ce205ec0c5175603c4585815f0fba1d743ec87e5007a03645d280bd01fe2b3404792c081b315d42b980d881e300f43f180651696033c3ec877b0066404c59140d98916105a067c0331646012c02c817102f205ec59c8aeb174219845c180f100d608140fc8b9306362dca062c06516961f8c3bc8033164603145858105266103162b9803316461f643f2813d174a00f43f180651696031459c877b1fba1f843ed879b0096016406c807f02ba2e4c0888bb1027201ac10081fb040a2d845b98b83036616542bf884904de0a2c5d08aeb02f624ec00680ce827b138c1c841398aee15c403080f101d6)))) (q (q (q (ReplayFast.packedGroup 6 0x306425080051c6e03bc726820529b5010e0088d4d0086058c0f680671b06061402d40678086058ca978c191ca600446a6800b19fe041409f811b0eea1f7c72780ef02c6012c18b8c9b01f22b9c7268431167645a472581f50892015a02dd5211935010e72780111a9a002c67f8db101e62b0a017c0111a9a002c17f8cfe803b002c67f801117823532005ce4f003a00bc0088d4d0016360c02180e1020203e407e8005193630640c280671ca2051421e806d090a122c72690551c96016c3be87811faa1dac4bd927b0546492a02dc00b1b06010c01780f91936019c72880111a9a051402d406d802212fc6a640678016360c017804301f203f46388c19193600740088d4d0992392c5b19187090a122c5708e4d07e64aca021c043005e056c033855f0355019e7298e550016360c0088d4d031204242648e4b086e11b40b4405b8212061409740439ca210f40088d4d028a002c6c1802f02b6012c7298043183200dc23880ef257e1d743b18fe10ea220040fa84c300ae143428884e30b6639342238e5680b32c7414980590009010e017815b00861a5c266812700521c44017815b024e00a42154043803a00bc728843d0016360c0ad80111a9a010c0938aa5005200b405f84610eda326c0c281d119aa2f2c72640438016048c75580bf00560d72005c02f28aa043434b804300162c9c2af805b1832026c9fd92e91a260d840e5806e80b7002c086802f0086515425c8c9b01d22c9c2af8e51087a00446a681451ca61a5c00e815b009600dc23881d11c9a3ecc02d8443099d016e02b842303ea12149ba400b805e010c72994550d2e0ba400e80111a9a020c070810101f203f40028c9b183200dc238805b0992157c725874b086e1aec1ac8e3702860814005405b802235340258e51028a10f40e88e4d1f66109c211848500b64dd2021c02f003a056c0088043199e159453281ab01f24efa021c02f197e306472a8e53021a51540088d4d0992392c21b8251193603e425c401d805e01ec00e8043080a5152021c07b1c9600747288439002235346c180430b263952021cd8300f6392c00e8e51087200446a6814509b21434033880718323f54036401d80f6392c02184eb1c9a0fd426586db09da144c0088d4d157612dc17e8def1c6e050c100802f002235340258b9b1c9e007460c40438a2600bc02180311935010e729807b1c9602246c18e4f08da10dc01794551caa13640088d4d091a09449398c191c9a026c021408982ce14ba03dc4c9002244840088d4d1ca2051426c802f0096019c60c80371c9e10f40778cf70a1a026440383df1faa001403681ff1b0620d46f7406d8122393c729847101de02ba033c02f01fa151c593405b840e07e472b85951c1100be00380111a9a36c40a080cf1ca600bc60c856f0992392c727843725424ac2017ce4f1ca615bc2648e4b08da144c28e8db1019e00bc0088d4d02821db4126805b07e60fd472685490845016e21b84010f3e1e2c0d1404389e24d5413b402f9caa36c40088d4d02fa01e2008c02f0022010c027c569000d00be01780070022010c180402f802236c40218e5524f201ec6c1401194ba00bc00884d91ca2393c21e8cff009e497c6c1404f805e394467f814b1c9e10f400884d902aa10840368c1900b60224027405b872a3a7c7fc404f9c9e03bc0178e51029600e421e80431caa004426c84fb1936023c0cb92c11c8e392c18e80990ea500460178e51063e33fc0a5803923e200a47e88d8300863954727843d002213ec64d8097031a03a424680d119aa1da42308751258a019c60c831d12ae0c8472380b11c11004602791f100523f44008405983f23822027d1f11fa2360c0218e55132e063c0c68e47193603e41d88b34805f010c0df85130df2394c60c802f09e6393426c80431caa4a6c727402f82aa04ec7e88d8302aa010c72a810b19fe1be416d802f006303e45de402f983200c464d818d005e4aec242849115d900be60c8c9b01c600bc3b48767009e3f5471b923907be08ec63e8242809f1dcc08181490235010e021805b1c6e01642af952924d233fc01881030226052489c8e4d009e393c21880670166306407e892c80cf38dc0fd82050412080404c8e091c32395c6f780671c9502ce077916880b3016405980bd983203bc72740b380b21db4032cc9b01d2393a02cce5100b2306452e80b31b0633fc083805b1c6e05440328e4d009e10cc8b48205040238646038dee80cb02cc6c18107008603f402d8e3702a2055496680d509f645a40fa820912a2395a02cc05b1c6e39440a880b31b06010c0aa80651c9a13dc06a929f063e040c67f8e4f00b211bc72580c5013245a2032c05b1c6e39440a88433006e013c0328f850eea02cc6c1911f14ba33fa032c0b31b06024402d809900ca393a059c04302aa3f440368c1914ba13dc726805b1c6e4a1c6768e5109b2394c7278471017a15f2036c0fd00da54ba058c27b03161a5c46a891504761da43d181dd072637ba02dc05b1936010c18e8e470642382413d821f07be0a5202dc04301f21db44968a5d079230645f98e530abe33fc1ef8e4f1ca210f4238814b00b601642a68fd11b0501965c28e4a80b7001460c80ed008603e44ab869701ba4f3404a802b18fa0c840328e08808703646d881151c9a010ca5e831d1b06391c02d81171936) (ReplayFast.packedGroup 6 0x3eec439881910ea1fd47fe86a300fa1afc4f0858107fe11b4268849323f6138c6af407d8b4602ac4f1862d00fa453c2688a090b3501f62d1856f195201f2055c0a513d63d1443a882f2946278203ed4550a65008e05289eb13b63d1443a882f0fea114429d84d90c4e1b9c44587390d1e147c30484cf09a6278c24a83ff23f601e453f8aa908264e4c311802307f203242d18c0d093235640fe81b1019604aa037c9db13ca009400380ab13ce02944f589d9238a27747a288710e921a04a038875103e14ec2fc86270a6e01e44f0881500de01f444e86cd11ee142c28484b502524c6a055c0a513d627944ed802513b2001c8e289dd1e8a21d44178ffd0bf23aac34780870a3e133c4f080db07fe52142c0810d206220b44f140a7804e1bd2052c0a50e5a001a052c6b3150627942ef802513b202944ee807913b614f4768821f019a001c4bf854b205e32ea052c00728de1ca44f28025238a276204bceab13c214e404c89eb14d621d441780968133513400340978a7229ac438874910ea3ff430684570d2627a48128097098e11e204bc69313d217fc306867f08ae025c31688ef014e2bdc1648908812f1a4c4f485ff090a19fc33889e3084a528c2d389dd0b02140c1ff91fb09a1024635c86b713ba528c4f140878d0e2782037c61b0bf21a8c29f83a9074e1ee410f8d2d13ad000639d80008073283c0128a50803302140438b111215000684b8039003200e4050868d073e000201cc06f0d2e474401c406f81420d5c356868d07625034034839f219201bc2934063873e018a01cc66b012100be06e86310149006600c860f0e7602841ab86ad005e2a0ca31909f241a24dc01c82e30596156c56c82290169006639d83570d5a170462b40018e760d5c01783f10032420c7b780a10d1a2ef41a180e11a0a4f7457b8000812737ac67d8e33016e3602048c3590d2e1cec35682d70122248c13340918d5a02aa045c1050b7d02262d7807880f7024c859403f873a00fa02cc4a300b101c6038829080df057c456406d82e207ba034c3e9003e0faa024c0e70091019e54c837880b303ec24e40438aa2265a01cc5230a4a015a017c3570e761ab41eb401f87be040400f8b27005e0f3458c8bbd09a500c68d98a56805f040400f892c805b0cf42b2401f80d20f64a14804312fa007c017802d07be0f341f28067042600e41e28a7b085a0b2412a825700b20e5486f88f3094a00c2033c043003e00b410f80790e4a01a41ec83df079a01940334069805e00b40d383df079a47ec09389171632330a033c043003e00b410f80790e4a0f64a14897d005e0f341f282a11116279c4f4888f13ae27ac66c82250c5221d40058df101a63c8c57b827d0592249c0ed89e480cb2dec2b64043805a069c1ef83cd07ca1ac43598043041a245c02d833e80c72bdc00540438d66010a02dc67109ad007e01681a707b20f7c1e68f6705be0ddc00f8c652796114c48b401f87b211642f283cd05be0ddc1ba802d034e0f7c1f282cd003e016c9eb833680b7412435b936680b301e410f8725001638e460d8d03194a13ec4b28ad32a0200dc177814901c6248430f89e924ce21d42fc881f0251010e3588fb111ba2fb201cc02d034e0f641ef83cd07ca1adc3598ac9066a4124757803180f2087c392800b1c72382c6c48d0303f60bbc9e8402f87b20f7c85981a707be00bc1e682c307b200b434b826904fe2b04694402f805e0f6433183cd1e0609fa017c3d907be0c2c54a81d6805b0f940d3808b0a3a159415a8031079a0f640178f0f057e00e41f2802d00162e5ca7881a70116147434b82b902020f7c29c84cf161e0a840da8c210b3e096408f857a8073082c017402d834e022c28e810107be0f94a6786e1036a00b2018c3d9285100be1ec9429056a0f640178e9f15ed00be1ec83e500150076289823480233c248e0400f83f606bc17682b11079002e00080650eda02f4000c02f000239440088d4d001633fc082804b001e49fc727400f802235340058cff020a04fc08d87791006000472884e31c9a333c26c80690a221aec0078db1003a38dc542820503f6111c70c8e090936078c1398285013d00760fa801d1cae081c1ef8e18803b05840088d4d001633fc082813f088e393c595827900d9003e0088d4d001633fc08292510332000472880111a9a138c7268ccf049a05c40bd84a11b06391c02c902e800300446a6800b19fe04fc0008db1019e4abc0008db1019e00446a6800b19fe04fc01c804b049a05c40bd8d831c8e198400280671fca00046d880111a9a393c0be8e55049a10c421b8e4d00c6392a000c01d002235340058cff027e00e402581630abe393c72a8e5300f24efc0c4819501f2360c72383950eda4bcc3308293183212140028e0901de11c400081f926ea392c218843f1c9a395c8b289831c6e37bc121800e803b007472a80111a9a00c46d8817d132d00c6018801d00224efc4cb401d9c9e00446a6800b19fe041409f804300b600740b183952a5e01b664d8c19062e394a00ec05b0086393c0088d4d001633fc082813f007236c400e824d02f64c5c8178e47000a128408d8e4d0eea2324033c1f9040a382418d8e3680b700446a6800b19fe360c02d8b9f1b61016e6c180431c9e00740088d4d001633fc082813f009606140c38c9b1c8e48f486f83cd0792)) (q (ReplayFast.packedGroup 6 0x1de00691be80e7024404b821f011201cc03b869b013a428c00d80a51356029c4e089ec814f3d4404e40a599e202760448073141602742d68a06813b01cc03b80891416025c10f869b223626ac15285fd16ba0ea403c4097800e1cdc34a809681330ec403440978e6e022404b809913da0e3c1d68ec481331cdc567871b0241025e03c87371d8601cc00d8097011201dc1d380990c22282c5038b751355026603b80730e6e006c04b83a705aa1a6c34686f70dfa19d41bf87cb103202641d8913f00de398a04cc01b0d0a170c1d8935c812f1cdc04480772826400c2d18f9113da3b0c50389ab00f20e9c9f84095875601a2044c693000e022403b8023049e01cc39b8ec10dee182c4db85e3143628fc4fc82231f4a15c4480809d10ea14ec5354089871e2c0c0034077a17e146c4ff8073092e006c04b8095049e1a3403b911b137901de522857100620b5434286e91196190c1c08b7519a61ea40448077151e1edc41383a110420aac156821f020e0d143fe8ca702361dbc22f8a4d0d3a15e4207866f0822131204bd46b0a36294a04ac6eb03e2024688d801881130b54669822307024fca03bc7ab1ffa15c411183811d3642e47ac82490c8a11a4a1340738d1a01cc39b8a3680e752cc346851b14ae27eca359065164a3de4527853902ce0dfc1cc801b0f5a01e2038c0450ad101260868077042a3c0201fc073069e006c03c83c903520f5400f83e30016024404b803f2a02012452e903128aa102c014876d012a035a024c34f07c60f541e4801b0122002c1ab801f03520d4c04b803f12ca00141aa842d00f20d0468182f505e637c4044809500e2306c378821f15a609846848629054e32941908d0d019a319c0244089869e01e41e4801f07c61db4044916323fd00fe1a98079285a0efc01f91190111025ea1480628123002c1a9834f239a116402a8b3f011b340c1798df080e70d3c03c83c907aa007c1f1800b00e6473474f8ec50be622d2039c00b069e006c1ab807906821c9410f808d28522bdc569950112ca02549ea8227074e1a1403991ed13ed023641586330e6a018a044c40b06420a7a043c349017100762898547083a0072040d42108d501f617790b3003500468fd801080e70a548da829680e30f541f186f126bd01be08f9213149d01567769031021e0dda021c15f00e6113416682cf12ee007c1e58055063e01bc53180430ab60ecc0444043859e01bc02a831f07960afc00f804280df0b340af82cf12ee0afc039844d07960154395865300e20f3c1ed806f0a5d01c6489855a80df04349aa88e706ea01c202ac5190a2a01ca023c10d1a262532013c6b90a0100667b484571d5614e400c89b3000e152c76691c5137a26b44d78027136e27349dc873313724c644dd868314d608e443a8ffd105e2424a51862d1369009e00c8f69000e152c4de8ecd135a47144d789b30a723aac22b8027135205b402389b9014e1aa44da816514fd011e44e90e707fe141c037402780323da4003854b137a47144d786a300f23b344d689b30a720d6c1d3892b082a21d44dd882f0d0e24fca428af7168a26d200cc007003252842048eab27724c6497380810e7e11aa00cceab08ae001c00c86111ec210545948313157e3bcc02a914c8033001c04c8f690a720064013804701be53c45cb8ae3014a02aa023c01b012e0e1c528402786fe3aac28f80db0e7a0494a2a856e8033001c755801922c6026404391c51d9a3da429c8461008e002c2b0855d00fa009c00d81d50382379c6ca8deb1bd203cc29b814f0fae4ac203ec079238a3b3475584610d76036c4b5810d14ba344c82a946d02de2f9464a808d0a6e205440b8fe10ebe02bc60a8c1710222fe2023c39f0bda009e0f48aab004e294c0588a50804f1a5c0138b45023e2a2c023807d143e29fc525404794b2295c81290372849006604c8087238a3b347b485391d5602441b4836f016600645558027008e295c66990670035011e30d807d14aa0e2c669801a804f20844098e9110ce409452c80470e090066755836f02da05ac013868f0a3e029c06d873d20820d84354830300323f1477985c7061206e2059c0871d9a3da429c84610165024604c80871d9a3da429c8461012202ce9d18a5314a21a8c058c36d00f90246013808700f247147668f690a72002c39e8aab20be087c48c82a5012201f41d4919314a9024652c845d14ad021e03c91c51ed214e45228a3f1486289430d85fd0d46122404887b913ea1cf434480870716002a055c9fb070a2952052c69b07da4ffa04bc0991ed214e400d88b5070e186c52a93ff148608f443a409194864b7c520407d8c0624a2037d2ff00fe4b72011cecd000d006e0038ecd003627a401189d9004a51ac4f24023803627a4003806f13ca008ca5a89d680df006ca3589e88047006c4f480070e5e279c05289eb06b64bbc4ed91c513ba14ec22b93ff158a21d443889a7105e1f24111941713c650b49a4853306fe29c41b1401b8036277401191c5000d008e00d89dd000e151c28982e48037001c4ed80a513d614ec0378023139a52849dc8eab1ed2279c203809b13c229ac04b801b10ea19f441780908047276c03780a513d61a8c4ec86051e8a21cc40c802313ce1cfc03e85070a42147466f85a305ed01f605289eb0c4e2764302853b08a23d1443887490d02) (ReplayFast.packedGroup 6 0x6c16b8080803b001c76680070e7e001c024807913f602ac4ff869b13de4f7c00e81e925de21d44178085008a27eca5189f4810b001c024807913f602ac4ff869b13de4f7c438874901e227b400e81e90d023eec228860510ea20bc3fa8f231ffa1b9410f8a7104b608b423689f70c5a27d476e90450cae26a2040cc5513e9012602480c513fd012676689ef238a07a40788f4510e21d24024902513e9012676689ef238a07a407889cd13f63d1443a8ffd29420ffc9dc84570d020dfc024801b023614cc20489110e7e0b244fa80791a2640bc10f80810bfe161406691d880930b5c9dc94a1010a3aac2048a890032012405d8056801f004400d820b001e006407a400f8022006c16b85f906fe003c4f78a21142e1a6c62a80a6801f004400d823b06fe198c0dd82d70d0217e430e800f112622544ff89f507121a6c2d688230fa2215447d8afd096a017c4238128801f03e4522800f00222d1400d40f98022006c1bf86630376190c2d6935910423a44053803081eb004400d837f0c8603d43408023004a02e44f6861d0cc606ec50385ad10464d64589882104163a440538a1081eb004400d837f107e004400d82d701e2044c1bf80dd0d360104048821f27f2315406c40a7801e4fe4048821e8023029c1c1801113da038e011802480230ba408d80a7070600444fb80e3021e3bac538933f13e9038e8ea8006814f0044174811b01de029c07183b3021d038e1d080f105aa190c49093d510e2087c3e48bf502ce038c5e2803881c70b5449088710f9250bc5fa40a781e20ba408d801101de0b5405393d5043e03749fc88710f922fd40b386431d56008c01c40118b0e0044020810f01570ecc053401181ea0044053d1e7000d004607a8383112a224c2fc82e902361a1408780ab0022410c05382750542087c11380e28023043c07a83830e3617e4174837f0d76190c1a08069020e03e4423887327024ffc15083e7034e158c03c84d30022033a07cc69d0b560ba479b88190b1a337c0ec850709a647ec19a40ab8bf21b9434e85ab0c321a1405540f58706225444985f90dca1a742d586190d0a0e841d9810f015724849e98b5d015623e4159887303f203d41a282eb15fe33da071c5ab20864e7487d81d910b60a5c417881f0c7e19ec4f7406b8bf21a742d586190dde014c434886701ea20bc3da88190b1a4e5466f939d009a07e42188151055e0be4449404181de16ac34d80e300d603c403c8101043e0eb402080ed27be29fc2a0887501f243ec41783410cee1632080d3f710ea207c080404180d603c422d83ad0c7e26042fa804110ea4ffc04ec53901390106417881f0b1a4e040ec82a10081040654691cd0205038e34180d880d716ac2b980e302161a6c30d86e701a601e41d38b5d1e7a43ac47c80ab0566081443a887310e210cc07a81510f922b2c03593f505aa1fbc15790a515fe50ac1fb848724a5034e2fb80d8801f1a6c32185f90d02003c0698101096646e2080c6bb06fe0e0c00d82d700de2bf451e400f801e034e439847e801f16ac2fc861b0d361a044098f37103216349ca93d919be4e740fd843302a2040425989a501a602ac1c1800f01ea4d644558aca820316ac2fc869b09662d7207ec2a50476187c08f80dd08ba2912059c5d110e20e0c87c8fa11d4900ce10f80fd14ae01e40198a2b0a7e04145a1934513ce037c4fd4033820a0ea44a389e7070e1b9c110861f054a17f47548689268621a482d82450f563c8c40f86690d4206f41238281151a193405992d5006629da07ec3b323ce28da04fc60f0c010266090902f06f9020e2f285e3227e027c8be4067968a4c947668b451442217452640318bda00c44a38aaa8063294c041821f0062295c1cb82e901ba17fc34388cb118e024448782d7149a06ec57e861900cd020e0188a57072e0ba406e85ff0d0e232c463861f121e0b5c0dd8afd00cf215447d8823108e054421e891a808b4d244fb402d863e01142b1802d053a1b54362815b04c90116016808302b601140d48528808b00b407e84c908f6132c08086ad16c6019c54c84b7048626aa016cb270a3e2c9c2b1855f0992007c18f8079024a11ec5b1800501d2280c50688990d021a7c01686511416011401f8a110132391430d8e711d0a30bc6b287b9086e09040a18c6e805b2c9c2b1855f005a14b2092cb270abe32fa091cb19066a31ac26a405183260142090c23120dd01ce766861680c701cc031411f80e653c201cc0730071046e0398af6822f01cc45a411580e65402089c073154504460398964821f01cca7f410b80e622fa083c0730e8104160398a54820701cc4dd40f980e628b2078c07313f903be0398a4a81db01cc50f40e980e6283a073c07314a1038e03988c281bb01cc52c40db80e60e7a06cc073148503561bd82a91441034618e831f2165030e34b8af30185033e1548ecd06f62882065c52d116240ba064c55100f1021603f80850a420b02062cb4104bd02fe979856e817b30bc65d88b903cd02e65008025143502de00c89aa806b0ff401a40b5814a293a058c159016102ce11087ab08ca091a053c69d014d02c63568a968157186c5778648805b15ac390802d1951029e2d58218814b0094506409d916214b204cca110a7e280a04bc34f013102461a782d70d6e0ec49c740538bf2014a044c31f2169))) (q (q (ReplayFast.packedGroup 6 0x499c07280eb190201746054001847601bc1e083cf00160f1c00f8d9905da08040008329065a0cc46cd808d10ca43946e6879502a20a6a000c06f079e007c69d81431b3208041e0800b05da08ec1a387bb0f7a1dec3ca81c300260004099409398f25474604409187820f3c005801f029a02441768201068e1eec3de877b0f2a070c009917700ca24ec66440919a7e31e449e8ce4810f0bb41a387bd0ee21e54043408d9b32366c66e8a5b0bce4392044cd3f243e35e2043c1c321ca004c91a8ce680eb366469f8c79071a35e2037c079078e0f3c0378c13003e36ac02e8c9102e635fc1e783c7003e36ac03a806f18260f040058661013632440728e43034a1e2c3eb83ab1a2633cc29b88bb08c20bcc0608de2810b0eac00b408189de005a037c3c7079e007c03780791a8e36aca5281710cc235fa037c3cf078e0f04005801f1b5603ac03a81a50f163f54037823b07562974859811a80eb053c2ab8bcf04223902037d239015a35fc0478661192101ae0af807480cb349466e4063a18a021a02dc643020d01662d7900f1539015602c8286809316bc9438086808f011c00b402d805a1d2a023c02d0e961a3c0588c1e805b00b4289801680633b34018402d8a26007c8e680230352157c2b18047005a178402483c300aa016c19a8fd123e23e5c59a829e80b7006c8eb8c2680ab033c03c40498ac60254023c0070792479c01f4031930a00c2022c05502350106046800a806329cc55c853d1565008e1dc91e6802f00040f440118bf2034a007c001128e07a2000c007004600c400080ab0046294c010801114ae037400b839700163b34007402380f2005c16480070082008c00d4041808a087c00e83a3000202ac0204045802e0044a06404181ba043c022401180221cfc00340118156000400b8011006300040558a530156000406e801d00360e6c00080ab022a006c06e802114ae1a0400b823b043e4f54526806b137d00864be8006802300c452240018d460074000801105a60b5c00d8689070612cc2e74011926e0042000c011002e0074010893706ae01e41d3853f0002039c30d86a510ea3c8c0ec8041064e001c39e83651cc2157c1f74021803a008400b801106ae011c10f82b5044e0ec414b8295066a17a47fc8532808f01e41d3801b0a7e0b5435683570d461ec456a837f02ce011c024833b05c60b84135853280930ca449b404780360d5c26c90fd066a016c17080b1063e3c7c907806480830a8415a9479043d00862f680118042005c26c8011072e09a40208089165901060088017072e42d41a7890f05ae001c351801d0042087c1d286291e7621d479180ab09b2034403c804105420f3c164801f058e095c8748f350192031c0ec8731067604341b986b70a921902020c01700220e5c85a826906d6001c00b802100220e5c03c853f004642d4351801d043e0e943148f3b10e21f2443a82250dd2059c023910107f617d430a866d104a010400b80ab003a12142288039016a282c07c8a0680833b3405c4023872e42d4307873f008e3482008c0070d460074010821f074a18a479d88710f9221d441787f51e46089400b84d900361ec48588367022200440b380e705921cfc04f80ed00f20334116828301de076435b859d0a65008600b8227004601041d893d5004203bca0d81d9128a2a6c07640418046005c11382b50d4602ac00e83b127aa001c020809f0c7e01e414b853f03b21c24059887500363ff4487806f03764d640244041803a005c011800727aa0ec415a80790a7e02cc00d83970e1a0d3c7ba806f0b860f9c2b08e5e804712cc00e402181ce00660208104802f007400b80810032008443884b3128500860428081002e007400c8b43043e008c003873f00c63d140488a1900f20e9c7ab40198046020400380850e7e018c0008017003a006405b89b9135a17141a786270a76114496f837f168a025c03489b523560082040c00701023b340764081802e00640404085810a024c00c80e88127021407180e6810b001c00b801d010a3b341b640858982019e4db8053816e3b340124017815626f406e811f000e005c529873f00c6000452b8681163621a44178066802f001c4be801d015626f4111811f0dd2295c07e821f002e014c9d480dd14ae1a0458d8867103213645558cdf0d82141c1a083b101224d7456391fb1ee1014e06e8a570d022c6c433881910d220bc43084d91556190c30388cb118e4a9c5268cdf0d82217430c89bf0b1a4bf4285850903f6014c156846326e9005e05589bd01ba047c52b86811636219c40c80fd043e136455586431196231c00e86e9002e4a9c5268cdf0d8218644df89250a1614240fd8aff055a0b549334017815626f406e811f0d022c6c4338819003a088c30386e90762024489f935d0036036c2d188d905a60c3400b8cdf0d82059c42684dd0682024c8fd8d488103189c351801d0dd2040c0748223010221d464b857101b1020600e892b00f1012652293d31479011616a933d0bfe50ec5228ad105cd0076003801d0a3e001c00e873d0e36518200ec04513de001c078801d13f227ec340800f1f5a2184748804903d23d144ff8869105e505c8ea89f6809300744fc8007008a00948e289ec808b011474681e8808b00744fc902113fe186c4fd869b01e217e403c868128ea14fc3dc837f0022) (ReplayFast.packedGroup 6 0x8fc0068369002d00362b38051004e0e8411f80551d9a005c1b8800d1e5e3da428f8010801b01740288c4500aa3b340128f69018602dc006803880bb473400b405580f200d40d08051805649e42b34027804e0142021c5e300aa010a015cec70029009e013802b188e0604697405180a2317a02bceed28aa193a008c025002202945038949142101464418850804f00ac0c18197187d005600380170a8e144c0138014809f087c1528102802b239c297400380060052026c083002900e6321803880970aec00a400980120052021c721002900f63218b2080772a0c00a40378c86451201ac73f002900c611b8014805f1a0434489e68047008c00340038a3a000a015c19500a1005600a8029928e24d40034015800e005c00a947712fa0d6c06f91cd0a0a3b3452980e7149e1a0434d80290e0a21c43a48067001a2c6a014c6270c4229f438f8aae802b005ca3b803101be473452980e700f2006c9a280668027037c00b400d870e006a004c01f000e0f2c001c73f0add00060018329066220a400f83cf0002084c0018009023a0a3c76f800d00564cdc12b80a3009d003601480fb060e4dc2004c00307820f1c00483ab0652084478083c1079e002c08d800302b2000410983c1079e002c1638977010223f4253801d00360e0c076400980de007c1e7800900060f0400583c714ba01f466e4009879e0f04005806f078e002408c807c80130f3c001800d00122974688400d879e01bc001832d03f629746734009801203941e784fb001a01bc0a6800107820f3c1e390b3034a1e343c787bf249a0d2c2a28d070d76345484782c924d5003652e800280130f3c0378003065a32041e0800b03f632ac52e8c3a80070004109806f07820f3c005801f1942002411d82b5058e095412b824b005e012c0018551001a05e402a801318061cc40f58931006e082400a81b315920c9c197808b00ca043401a8caf086a3c7435e8865196d00d62cb80a90069005610480370096328458a808b00ca0054657803b196e1104a6a403b82be25da00ac0371802498c3ae87848027000c017800d02f20f3c00f8009058e0ad42a880010496095c12a82c9047601bc65083c100160ecc02a8c030e6207ac00a8b1503f6022c0328013007a32dc65781fb006e012c21984e312c61d4403b401583660a34534400d879e007c00482c7056a000c2a8802f0002095c12a82c9047601bc65083c100160ecc6028055006e300c3988c73011e02b43ae87d50ee61dfc5748cdd001a37540098dcd007604cc00a803d1b8610cc2d4841903f6161c5648d9a807b00f424f8cfc807b043412b83728077136481f84470406126c4b04003805e0004004825505920ad411d801f079e01bc65083c100160ecc01d8c03000630146398037011e0b1405684850eba1dcc3bf8ae9026a337426c800d1baa004c81f8cfd268e0ff44b04013889a01aa006c04b16ee372a001c04b04aa08ec00580f70f121e2c3bd87570ee22ba40068bef17ee2f8449d91570006004c242803d181606cc193832f00860824618890d0cf9010e7c38c2d0a122194615403d89b207ec0f08f870b0e10442168429184500ee000800904aa0f3c01d84af079e00040048255003e00ec61c8dca8077198401780010012095411d806f079e007c01d8c051aee042491c8fcb127500ee01d921f17fd00ee07b800d8f163f543c4877b015a003449d402f8002002412a823b003e0f3c0378ca11a762ff4075802f03361e2c7ea80ad2476023c6938661189d00be1e7801f1a760004004825517fa03ac12b82c7056a08ec0378ca10aa20154627808f015a3f54958400980de0f3c017803b1a8207ec026801f1a7600245fe80eb006e32847f2802f00020f041e783c71abe10fc21b8d671aaa01ec847403b9e060002017c0011e0601bc02181fb0412018401d800900020f3c00f8e151816384c0178b15190203dc047878b1faa4b04057803d1c1d00be1e7806f008607ec1d882091c2a000410980fb05a24c9c017404380023e4c174803b0012007c1e7806f19420d1c3dd87bf0ef61e34036804301ee3c4c601866117fd010e00f83cf00de32840008f9305d20d1c3e193b100560f1c1e086f30076012c1d88009042605e402b82d101ae010c60181eb196e00dc02f8bf080af03847c1403b8762002400f83cf00de3284000803b00ae03ec00f8f931e064ec41748d9b005606b4649834680af07ec7818d9a8077007c1e78c05000201bc1e083c718e6023c6e5803b041207ec6ea8d9b0366475c2bf807b1b862e146de403b803e0f3c6028c031b96012c000806f0782002c0458cdd0076375402b843d086e37342648dbc80af00dc93382e9211d00ee00f83cf1b9630146398c03006e01bc5bb875d186e4b52004c00101fe31fc9d84001879e00041e0800b0756198c08d4001875601bc1e083cf00160004004803b00ae0bb4487801a80af015c0798dfa80af1984044403b801201bc000814d04760f041e7800b003e015c487803b1a7e31e403a817901ca344c0cd875b0125015e004806f000208ec048403b85da006a004c32d00de00040a6823b07820f3c005868b0012021c6558ce4801301bc1e7868b0002053416382c304760f04005815300ae10b400481f30f8a200c18f821109b214346fe4009829a00ec17683470f7a1e540e190e50012)) (q (ReplayFast.packedGroup 4 0x5400780a0803b00cc4dc400f8056003c06f801c801f00ac1ad800e805700548e6802b002a008c19c80390086087c30f8049006e016c025802f1371012e00a8023006e016c0248043043e187c0158039067200cc017c02f25bd0126021821f003600e400a8023137a4d0c52240478bd62912021c0150086008c4de801b005600e462688691ffa011c38f8a4c808f0054011801b16022912021c015075a00e400d861b046200ac62688611d2221a440f83391f3e010c01b802300b629240178f9c8087005401580390672186c04e92de807300ac00a8023003603740818021020a006406c81c112060a843b2804e805f14e4006402b805e00ac003402f80360e1c00a8023005e00de39e8006805f4734029805a8057005439e91cd020a0054081837f0036036466985ad1026211c74f8a8d043d009e15293e51379000e03c856f0a26005c00180051d9a05b47cd80010091000e015856f002e000c013402b802e01e48e6856f05424a1c3278053054a087c11883ad22fa00dc23e8bc702f62a9a001c00d0086002476680730a66000c03f80bf205e193c0258031075a013477e402780f20eac0244011805e1bba006c01508760b7c00683ab008e159400683dd1eed003621d801700563b3406580550022003403c40118e5a01c2006c051004e) (q (ReplayFast.packedGroup 3 0xec01480070042003400b80df1f16005c1d58001006a002400180570062069c016803f03523f440914001800e3b3401480170046003c00a8aab239a0ce403c80d50026002c1bf8001000a007411883ad0036186c38288710e9200448be80188037006c01480170046473406e8a57008e26f200ec029002e473419c8023043e0074013804e800301e40148017239a003c000801f05be01640128099007a018a012c26f003e002c1e980010052005c011807901aa00940078f97201e212c00180bc8017004c00d8029002e008c03c91cd001e002c08b802b00d20dd40228c7d156e0102015c0290109004e0148012802b) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29648 : (runProg 6 (evenMask 217) (s29648,get4 s29648 0) p29648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h48 h64 h78 h79 h91 h96 h104 h106 h109 h110 h114
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s29648 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),(R (R Z4838 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1734 u42 42),Z6781,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2759 53),(R Z7566 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z169 68),(R (R (R Z3976 u14 14) u78 78) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1153,(R Z5294 u48 48),Z1153,Z1153⟩,⟨(R Z1975 u110 110),(R Z6970 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2947 57),(R (R (R Z7839 u64 64) u104 104) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4190,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1322,Z6110,Z1322,Z1322⟩,⟨(R Z2238 u105 105),(R Z7139 u104 104),(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3211⟩,⟨⟨Z714,Z4714,Z714,Z714⟩,⟨Z1505,Z6450,Z1505,Z1505⟩,⟨Z2581,(R Z7358 u110 110),Z2581,Z2581⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R (R Z4858 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1808,(R Z6863 u104 104),Z1808,Z1808⟩,⟨(R u53 Z2817 53),(R Z7672 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4013 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R Z5695 u114 114),Z1182,Z1182⟩,⟨Z2021,Z7006,Z2021,Z2021⟩,(R u57 Z3010 57)⟩,⟨⟨(R u106 Z470 106),Z4303,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1375 91),Z6178,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2281 106),(R Z7182 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3263 u125 125)⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z4749 u14 14) u78 78) u79 79),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1553,Z6533,Z1553,Z1553⟩,⟨Z2665,Z7432,Z2665,Z2665⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R (R (R Z4891 u14 14) u78 78) u114 114),Z1090,Z1090⟩,⟨(R u4 Z1838 4),Z6905,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2857,(R Z7726 u64 64),Z2857,Z2857⟩⟩,⟨⟨Z277,(R (R Z4042 u14 14) u78 78),Z277,Z277⟩,⟨Z1218,(R Z5849 u48 48),Z1218,Z1218⟩,⟨(R Z2055 u48 48),Z7042,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z551 4),Z4510,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,Z6286,Z1394,Z1394⟩,⟨Z2421,(R Z7226 u64 64),Z2421,Z2421⟩,Z3311⟩,⟨⟨Z882,(R (R Z4770 u14 14) u78 78),Z882,Z882⟩,⟨(R u96 Z1634 96),Z6622,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2710,Z7472,Z2710,Z2710⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1122,(R (R Z5005 u48 48) u79 79),Z1122,Z1122⟩,⟨Z1924,(R Z6931 u64 64),Z1924,Z1924⟩,⟨(R Z2911 u104 104),(R Z7795 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z334,(R Z4106 u79 79),Z334,Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6038,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2196,Z7086,Z2196,Z2196⟩,Z3103⟩,⟨⟨(R u68 Z589 68),Z4620,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,Z6361,Z1470,Z1470⟩,⟨Z2490,(R Z7286 u64 64),Z2490,Z2490⟩,Z3378⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4793 u14 14) u78 78) u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1650 96),Z6702,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u117 Z2738 117),(R Z7516 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3727,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),(R (R Z4844 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z1749 106),(R Z6805 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2763 53),(R Z7596 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z3984 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,(R Z5399 u48 48),Z1160,Z1160⟩,⟨Z1982,(R Z6981 u64 64),Z1982,Z1982⟩,⟨(R u57 Z2953 57),(R Z7852 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4234,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,Z6126,Z1331,Z1331⟩,⟨Z2250,(R Z7152 u104 104),Z2250,Z2250⟩,(R Z3234 u64 64)⟩,⟨⟨Z718,(R (R (R Z4733 u14 14) u78 78) u79 79),Z718,Z718⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6478 u110 110),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2623,(R Z7369 u64 64),Z2623,Z2623⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R (R Z4872 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1816,(R (R Z6873 u64 64) u104 104),Z1816,Z1816⟩,⟨(R u53 Z2821 53),(R (R Z7684 u64 64) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4024 u14 14) u48 48) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1192,Z5721,Z1192,Z1192⟩,⟨(R Z2026 u104 104),(R Z7010 u104 104),(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u121 Z3027 121)⟩,⟨⟨Z493,(R Z4398 u114 114),Z493,Z493⟩,⟨(R u91 Z1379 91),Z6206,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2293,Z7190,Z2293,Z2293⟩,Z3298⟩,⟨⟨(R u96 Z804 96),(R (R Z4754 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1573,(R Z6546 u104 104),Z1573,Z1573⟩,⟨Z2670,Z7442,Z2670,Z2670⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R (R Z4895 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u68 Z1859 68),Z6910,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2880 u64 64),(R Z7742 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z290,(R (R Z4046 u14 14) u78 78),Z290,Z290⟩,⟨(R u96 Z1223 96),Z5982,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2177 106),(R Z7052 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3087⟩,⟨⟨(R u4 Z560 4),(R Z4528 u48 48),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u27 27),Z6306,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u109 Z2429 109),(R Z7253 u110 110),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3331⟩,⟨⟨Z892,(R (R (R Z4777 u14 14) u48 48) u78 78),Z892,Z892⟩,⟨(R u96 Z1638 96),(R Z6638 u110 110),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2716 u114 114),(R Z7477 u104 104),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1126,(R (R (R Z5036 u48 48) u79 79) u114 114),Z1126,Z1126⟩,⟨Z1931,Z6937,Z1931,Z1931⟩,⟨(R u57 Z2920 57),(R Z7805 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4122,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,Z6058,Z1288,Z1288⟩,⟨Z2207,(R Z7112 u104 104),Z2207,Z2207⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4658 u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1476,(R Z6378 u104 104),Z1476,Z1476⟩,⟨(R Z2503 u110 110),Z7295,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3385⟩,⟨⟨(R u91 Z948 91),(R (R Z4797 u14 14) u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u96 Z1654 96),Z6724,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u117 Z2744 117),Z7526,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3742,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R (R Z4848 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1773,(R Z6833 u104 104),Z1773,Z1773⟩,⟨(R u117 Z2787 117),(R Z7620 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z3988 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1165,(R Z5568 u48 48),Z1165,Z1165⟩,⟨Z1995,(R Z6991 u64 64),Z1995,Z1995⟩,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z424 65),Z4250,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,Z6142,Z1338,Z1338⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7166 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3244⟩,⟨⟨Z722,(R (R (R Z4739 u14 14) u78 78) u79 79),Z722,Z722⟩,⟨Z1531,(R Z6491 u64 64),Z1531,Z1531⟩,⟨Z2645,(R Z7397 u64 64),Z2645,Z2645⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z4883 u14 14) u48 48) u78 78) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),(R Z6883 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2835 117),(R Z7691 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z251,(R (R Z4030 u14 14) u78 78),Z251,Z251⟩,⟨(R Z1207 u32 32),Z5746,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2033,(R Z7024 u104 104),Z2033,Z2033⟩,(R u121 Z3037 121)⟩,⟨⟨Z515,Z4470,Z515,Z515⟩,⟨(R u91 Z1386 91),Z6234,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7195,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,(R u96 Z3303 96)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4761 u14 14) u48 48) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6561,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2681,(R Z7452 u64 64),Z2681,Z2681⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R (R Z4899 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u53 Z1874 53),Z6917,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2898,(R Z7762 u64 64),Z2898,Z2898⟩⟩,⟨⟨Z303,(R Z4066 u79 79),Z303,Z303⟩,⟨Z1231,Z6002,Z1231,Z1231⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z7068,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,Z3095⟩,⟨⟨(R u4 Z566 4),Z4550,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1424 91),(R Z6326 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,Z7263,Z2435,Z2435⟩,Z3353⟩,⟨⟨(R Z913 u114 114),(R (R Z4781 u14 14) u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u96 Z1642 96),(R (R Z6658 u104 104) u110 110),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u53 Z2725 53),Z7486,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1130,(R Z5048 u79 79),Z1130,Z1130⟩,⟨Z1939,Z6944,Z1939,Z1939⟩,⟨(R u121 Z2930 121),(R Z7816 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4146,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,(R Z6077 u104 104),Z1302,Z1302⟩,⟨Z2223,Z7126,Z2223,Z2223⟩,Z3183⟩,⟨⟨Z706,(R Z4679 u114 114),Z706,Z706⟩,⟨Z1485,Z6402,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7301 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3413⟩,⟨⟨(R u91 Z961 91),(R (R Z4817 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1658 96),Z6734,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u117 Z2751 117),(R Z7538 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R Z4854 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,(R Z6847 u64 64),Z1789,Z1789⟩,⟨(R u53 Z2807 53),(R Z7651 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4003 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1178,Z5658,Z1178,Z1178⟩,⟨Z2003,Z6999,Z2003,Z2003⟩,Z2999⟩,⟨⟨Z440,(R Z4290 u114 114),Z440,Z440⟩,⟨(R u91 Z1370 91),Z6162,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2272 106),Z7176,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3257⟩,⟨⟨Z758,(R (R (R (R Z4745 u14 14) u78 78) u79 79) u114 114),Z758,Z758⟩,⟨(R u96 Z1539 96),(R Z6509 u104 104),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2659,(R Z7410 u64 64),Z2659,Z2659⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,(R (R (R Z4887 u14 14) u48 48) u78 78),Z1070,Z1070⟩,⟨(R u4 Z1833 4),Z6899,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2845 117),(R Z7704 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z264,(R (R Z4038 u14 14) u78 78),Z264,Z264⟩,⟨(R u96 Z1213 96),Z5813,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2051 u48 48),(R (R Z7033 u64 64) u110 110),(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z535 91),Z4494,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1390 91),Z6253,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z7200,Z2401,Z2401⟩,Z3307⟩,⟨⟨Z859,(R (R Z4765 u14 14) u78 78),Z859,Z859⟩,⟨(R u91 Z1592 91),(R Z6578 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2691,Z7461,Z2691,Z2691⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1116,(R (R Z4903 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u117 Z1907 117),Z6925,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2907,(R Z7781 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z329 u79 79),(R Z4086 u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1268 121),Z6022,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z7076 u104 104),Z2189,Z2189⟩,Z3099⟩,⟨⟨(R u68 Z581 68),Z4602,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1433 96),Z6342,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2444,(R Z7277 u64 64),Z2444,Z2444⟩,Z3372⟩,⟨⟨Z917,(R (R Z4787 u14 14) u78 78),Z917,Z917⟩,⟨(R u96 Z1646 96),(R Z6674 u110 110),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2732 53),(R Z7500 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3894 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,(R Z5261 u48 48),Z1137,Z1137⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6958 u64 64),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2938 121),(R Z7826 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4174,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1313,Z6094,Z1313,Z1313⟩,⟨Z2234,Z7132,Z2234,Z2234⟩,(R Z3206 u125 125)⟩,⟨⟨Z710,Z4694,Z710,Z710⟩,⟨(R Z1497 u125 125),(R Z6426 u104 104),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7319 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3420⟩,⟨⟨(R u4 Z976 4),(R (R Z4822 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1680,Z6754,Z1680,Z1680⟩,⟨(R u53 Z2755 53),(R Z7555 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),(R (R Z4840 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1736 u42 42),(R Z6787 u104 104),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2760 53),Z7568,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z3978 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1155,(R Z5356 u48 48),Z1155,Z1155⟩,⟨(R (R Z1976 u104 104) u110 110),Z6972,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2948 57),(R Z7840 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,Z4198,Z387,Z387⟩,⟨Z1326,Z6114,Z1326,Z1326⟩,⟨(R Z2239 u105 105),(R Z7144 u64 64),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3230⟩,⟨⟨Z715,Z4718,Z715,Z715⟩,⟨Z1507,Z6453,Z1507,Z1507⟩,⟨Z2582,(R Z7361 u64 64),Z2582,Z2582⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4869 u14 14) u48 48) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,(R Z6868 u64 64),Z1813,Z1813⟩,⟨(R u53 Z2818 53),(R Z7676 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4014 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1183,(R Z5696 u114 114),Z1183,Z1183⟩,⟨Z2023,Z7007,Z2023,Z2023⟩,(R u57 Z3011 57)⟩,⟨⟨(R u106 Z476 106),Z4310,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1376 91),Z6193,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2282 106),Z7185,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3292⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R (R Z4750 u14 14) u78 78) u79 79),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1567,Z6537,Z1567,Z1567⟩,⟨Z2666,(R Z7433 u64 64),Z2666,Z2666⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1093,Z1093⟩,⟨(R u68 Z1848 68),Z6906,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2859,(R (R Z7729 u64 64) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4043 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1219 96),Z5962,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2056 u48 48),Z7044,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z554 4),Z4518,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1409,Z6294,Z1409,Z1409⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z7237 u64 64),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3317⟩,⟨⟨Z885,(R (R Z4772 u14 14) u78 78),Z885,Z885⟩,⟨(R u96 Z1635 96),(R Z6626 u64 64),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2713 u114 114),(R Z7473 u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1123,(R Z5008 u79 79),Z1123,Z1123⟩,⟨Z1926,Z6934,Z1926,Z1926⟩,⟨(R u57 Z2914 57),(R Z7796 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4108 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6042,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,(R Z7089 u104 104),Z2198,Z2198⟩,Z3104⟩,⟨⟨(R u68 Z590 68),(R (R Z4650 u48 48) u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,Z6362,Z1471,Z1471⟩,⟨Z2499,Z7290,Z2499,Z2499⟩,Z3380⟩,⟨⟨(R Z942 u27 27),(R (R Z4794 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u96 Z1651 96),(R Z6710 u64 64),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u117 Z2740 117),(R Z7521 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R (R Z4845 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1761 u114 114),(R Z6817 u64 64),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2781 117),(R Z7604 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3985 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R Z5525 u48 48),Z1161,Z1161⟩,⟨Z1984,Z6983,Z1984,Z1984⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z415 65),Z4238,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,Z6129,Z1335,Z1335⟩,⟨Z2252,(R Z7160 u104 104),Z2252,Z2252⟩,(R Z3235 u64 64)⟩,⟨⟨Z719,(R (R (R Z4734 u14 14) u78 78) u79 79),Z719,Z719⟩,⟨(R u96 Z1527 96),Z6486,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2634,(R Z7385 u104 104),Z2634,Z2634⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R (R Z4873 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1817,(R Z6877 u64 64),Z1817,Z1817⟩,⟨(R u53 Z2822 53),(R Z7686 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,(R (R (R Z4025 u14 14) u78 78) u114 114),Z228,Z228⟩,⟨Z1195,(R Z5734 u48 48),Z1195,Z1195⟩,⟨(R Z2027 u104 104),Z7013,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u121 Z3028 121)⟩,⟨⟨Z500,Z4406,Z500,Z500⟩,⟨(R u91 Z1381 91),(R Z6210 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u109 Z2336 109),Z7191,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R u96 Z3299 96)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4756 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6549,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2671,(R Z7443 u64 64),Z2671,Z2671⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R (R Z4896 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u68 Z1860 68),(R Z6911 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2881 u64 64),(R Z7747 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z296,(R (R Z4047 u14 14) u78 78),Z296,Z296⟩,⟨Z1224,Z5986,Z1224,Z1224⟩,⟨(R u106 Z2178 106),Z7061,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3090⟩,⟨⟨(R u4 Z561 4),Z4534,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6309,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u109 Z2430 109),Z7254,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3341⟩,⟨⟨Z895,(R (R (R Z4778 u14 14) u78 78) u114 114),Z895,Z895⟩,⟨(R u96 Z1639 96),Z6642,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2717,(R (R Z7478 u64 64) u104 104),Z2717,Z2717⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1127,(R (R Z5038 u48 48) u79 79),Z1127,Z1127⟩,⟨Z1933,Z6939,Z1933,Z1933⟩,⟨(R u57 Z2922 57),(R Z7806 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4126,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1289,Z6061,Z1289,Z1289⟩,⟨Z2220,(R Z7117 u64 64),Z2220,Z2220⟩,Z3158⟩,⟨⟨(R u109 Z644 109),(R Z4670 u48 48),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1478,(R Z6386 u110 110),Z1478,Z1478⟩,⟨(R (R Z2504 u104 104) u110 110),Z7296,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3386⟩,⟨⟨(R u91 Z954 91),(R (R Z4798 u14 14) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u96 Z1655 96),(R Z6725 u104 104),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u117 Z2745 117),(R Z7527 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3743,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R (R Z4850 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,(R Z6838 u64 64),Z1782,Z1782⟩,⟨(R u117 Z2788 117),(R (R Z7622 u64 64) u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z3993 u14 14) u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1172,Z5583,Z1172,Z1172⟩,⟨Z1998,(R Z6995 u104 104),Z1998,Z1998⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u65 Z427 65),Z4258,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R Z6145 u104 104),Z1339,Z1339⟩,⟨(R u106 Z2269 106),(R Z7171 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3245⟩,⟨⟨Z723,(R (R (R Z4740 u14 14) u78 78) u79 79),Z723,Z723⟩,⟨Z1533,Z6493,Z1533,Z1533⟩,⟨Z2646,Z7400,Z2646,Z2646⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z4884 u14 14) u48 48) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z6884,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2836 117),(R Z7693 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4032 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1208 u32 32),Z5749,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2034,(R Z7025 u104 104),Z2034,Z2034⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z517 u27 27),Z4478,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1387 91),Z6238,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7196 u104 104),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3304⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z6565 u64 64),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2684,Z7458,Z2684,Z2684⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,(R (R Z4900 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u117 Z1900 117),Z6920,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2900,(R (R Z7765 u64 64) u110 110),Z2900,Z2900⟩⟩,⟨⟨Z304,(R Z4074 u79 79),Z304,Z304⟩,⟨Z1235,(R Z6006 u104 104),Z1235,Z1235⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z7070,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,Z3096⟩,⟨⟨(R u68 Z574 68),Z4552,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6330,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u109 Z2438 109),(R Z7264 u64 64),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3355⟩,⟨⟨(R Z914 u114 114),(R (R Z4782 u14 14) u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u96 Z1643 96),(R Z6662 u104 104),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2726 53),(R Z7487 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1132,(R Z5053 u79 79),Z1132,Z1132⟩,⟨Z1942,(R Z6945 u64 64),Z1942,Z1942⟩,⟨(R u121 Z2932 121),(R Z7817 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4154,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,(R Z6078 u104 104),Z1305,Z1305⟩,⟨Z2224,(R Z7127 u64 64),Z2224,Z2224⟩,Z3197⟩,⟨⟨Z707,(R Z4682 u114 114),Z707,Z707⟩,⟨Z1487,Z6409,Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7304,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3415⟩,⟨⟨Z966,(R (R (R Z4819 u14 14) u48 48) u78 78),Z966,Z966⟩,⟨Z1659,Z6738,Z1659,Z1659⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7540 u104 104),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R (R Z4855 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1791,(R Z6855 u64 64),Z1791,Z1791⟩,⟨(R u53 Z2808 53),(R Z7654 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4004 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1179,Z5660,Z1179,Z1179⟩,⟨Z2014,(R Z7000 u64 64),Z2014,Z2014⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4291 u114 114),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1372 91),(R Z6166 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2274,Z7177,Z2274,Z2274⟩,(R Z3258 u125 125)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z4746 u14 14) u78 78) u79 79),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1541 96),(R Z6510 u104 104),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2660,(R Z7422 u64 64),Z2660,Z2660⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3805,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R (R (R Z4888 u14 14) u48 48) u78 78),Z1076,Z1076⟩,⟨(R u4 Z1834 4),(R Z6900 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2846 117),(R Z7706 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z270,(R (R Z4039 u14 14) u78 78),Z270,Z270⟩,⟨Z1215,(R (R Z5838 u48 48) u114 114),Z1215,Z1215⟩,⟨(R Z2052 u48 48),(R Z7035 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3052⟩,⟨⟨(R Z541 u79 79),Z4498,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1391 91),Z6262,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,(R Z7201 u64 64),Z2418,Z2418⟩,(R u96 Z3308 96)⟩,⟨⟨Z864,(R (R Z4766 u14 14) u78 78),Z864,Z864⟩,⟨Z1594,Z6602,Z1594,Z1594⟩,⟨Z2697,(R Z7462 u104 104),Z2697,Z2697⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3862,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1119,(R Z4938 u79 79),Z1119,Z1119⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6926 u104 104),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R Z2908 u104 104),(R Z7785 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z330,(R Z4088 u79 79),Z330,Z330⟩,⟨(R u121 Z1270 121),(R Z6026 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2191,Z7080,Z2191,Z2191⟩,Z3100⟩,⟨⟨(R u68 Z583 68),Z4606,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,(R Z6346 u64 64),Z1447,Z1447⟩,⟨(R Z2452 u79 79),(R Z7280 u104 104),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3373⟩,⟨⟨Z924,(R (R Z4788 u14 14) u78 78),Z924,Z924⟩,⟨(R u96 Z1647 96),Z6682,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 Z2735 53),(R Z7511 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3910,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,Z5263,Z1146,Z1146⟩,⟨(R (R Z1972 u104 104) u110 110),Z6961,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2943 121),(R Z7831 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4178,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,(R Z6098 u64 64),Z1316,Z1316⟩,⟨Z2235,(R Z7133 u110 110),Z2235,Z2235⟩,(R (R Z3207 u110 110) u125 125)⟩,⟨⟨Z711,Z4695,Z711,Z711⟩,⟨(R Z1498 u125 125),Z6430,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7337 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3422⟩,⟨⟨(R u4 Z978 4),(R (R Z4823 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1689 65),(R Z6758 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2756 53),(R (R Z7556 u64 64) u104 104),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3725,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4842 u14 14) u48 48) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1738 u42 42),(R Z6792 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2761 53),(R Z7577 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z3980 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1156,(R Z5366 u48 48),Z1156,Z1156⟩,⟨Z1977,(R Z6976 u104 104),Z1977,Z1977⟩,⟨(R u57 Z2950 57),(R (R Z7841 u64 64) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,Z6118,Z1328,Z1328⟩,⟨(R Z2241 u105 105),(R Z7146 u104 104),(R Z2241 u105 105),(R Z2241 u105 105)⟩,(R Z3232 u64 64)⟩,⟨⟨Z716,Z4720,Z716,Z716⟩,⟨Z1509,Z6466,Z1509,Z1509⟩,⟨Z2585,(R Z7364 u104 104),Z2585,Z2585⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4870 u14 14) u78 78) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,(R Z6871 u104 104),Z1814,Z1814⟩,⟨(R u53 Z2819 53),(R (R Z7677 u64 64) u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4015 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,Z5698,Z1186,Z1186⟩,⟨(R Z2024 u104 104),(R Z7008 u64 64),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u106 Z482 106),Z4374,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1377 91),Z6194,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2284 106),Z7186,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u96 Z3294 96)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4751 u14 14) u78 78),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1568,Z6541,Z1568,Z1568⟩,⟨Z2667,Z7434,Z2667,Z2667⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1098,Z1098⟩,⟨(R u68 Z1853 68),Z6907,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2866,(R Z7731 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4044 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1221,Z5970,Z1221,Z1221⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z7047 u104 104),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,Z3084⟩,⟨⟨(R u4 Z555 4),Z4520,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1410,Z6298,Z1410,Z1410⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z7242 u104 104),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3319⟩,⟨⟨Z887,(R (R Z4773 u14 14) u78 78),Z887,Z887⟩,⟨(R u96 Z1636 96),(R Z6630 u104 104),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R Z2714 u114 114),(R (R Z7475 u104 104) u110 110),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1124,(R (R Z5022 u48 48) u79 79),Z1124,Z1124⟩,⟨Z1928,Z6935,Z1928,Z1928⟩,⟨(R u57 Z2916 57),(R Z7797 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4118 u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),Z6046,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2199,(R Z7094 u64 64),Z2199,Z2199⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z4652 u48 48) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,Z6374,Z1472,Z1472⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7291 u64 64),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3382⟩,⟨⟨(R Z943 u27 27),(R (R Z4795 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u96 Z1652 96),Z6716,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u117 Z2741 117),Z7522,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3730,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R (R Z4846 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1765,(R Z6823 u104 104),Z1765,Z1765⟩,⟨(R u117 Z2782 117),(R Z7606 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z175,(R (R Z3986 u14 14) u78 78),Z175,Z175⟩,⟨Z1162,(R Z5535 u48 48),Z1162,Z1162⟩,⟨Z1986,(R Z6986 u104 104),Z1986,Z1986⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z418 65),Z4242,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,Z6130,Z1336,Z1336⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7161 u104 104),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3237⟩,⟨⟨Z720,(R (R (R Z4735 u14 14) u78 78) u79 79),Z720,Z720⟩,⟨(R u96 Z1528 96),(R Z6489 u64 64),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2635,(R (R Z7387 u64 64) u104 104),Z2635,Z2635⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R (R Z4874 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,(R (R Z6880 u64 64) u110 110),Z1818,Z1818⟩,⟨(R u117 Z2833 117),(R Z7687 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4026 u14 14) u78 78) u114 114),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1198,(R Z5736 u48 48),Z1198,Z1198⟩,⟨(R Z2028 u104 104),(R Z7015 u64 64),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z506,Z4410,Z506,Z506⟩,⟨(R u91 Z1384 91),(R Z6218 u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z7192,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,(R u96 Z3300 96)⟩,⟨⟨Z811,(R (R Z4757 u14 14) u78 78),Z811,Z811⟩,⟨(R u96 Z1581 96),(R Z6553 u110 110),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2677,(R Z7449 u110 110),Z2677,Z2677⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1107,(R (R Z4897 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u68 Z1864 68),Z6914,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R Z7753 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z301,(R (R Z4048 u14 14) u78 78),Z301,Z301⟩,⟨(R u96 Z1226 96),Z5989,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2182 106),(R Z7062 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3092⟩,⟨⟨(R u4 Z563 4),Z4538,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),Z6318,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2432,(R Z7256 u64 64),Z2432,Z2432⟩,Z3351⟩,⟨⟨Z901,(R (R Z4779 u14 14) u78 78),Z901,Z901⟩,⟨(R u96 Z1640 96),Z6646,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2718 u114 114),(R Z7482 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3880,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1128,(R (R Z5042 u79 79) u114 114),Z1128,Z1128⟩,⟨Z1935,(R Z6940 u104 104),Z1935,Z1935⟩,⟨(R u57 Z2927 57),(R (R Z7807 u64 64) u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4134,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,Z6070,Z1299,Z1299⟩,⟨Z2221,Z7119,Z2221,Z2221⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 Z645 109),(R Z4674 u114 114),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1479,Z6394,Z1479,Z1479⟩,⟨(R Z2505 u104 104),Z7298,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3390⟩,⟨⟨Z956,(R (R Z4814 u14 14) u78 78),Z956,Z956⟩,⟨(R u96 Z1656 96),Z6728,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u117 Z2747 117),Z7529,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3745,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4852 u14 14) u48 48) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,Z6841,Z1787,Z1787⟩,⟨(R u117 Z2789 117),(R Z7632 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z3995 u14 14) u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1176,(R Z5656 u48 48),Z1176,Z1176⟩,⟨Z2000,(R Z6997 u110 110),Z2000,Z2000⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z430 65),Z4266,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R Z6146 u104 104),Z1340,Z1340⟩,⟨(R u106 Z2270 106),(R Z7172 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3247⟩,⟨⟨Z724,(R (R (R Z4742 u14 14) u78 78) u79 79),Z724,Z724⟩,⟨Z1535,Z6494,Z1535,Z1535⟩,⟨Z2649,Z7401,Z2649,Z2649⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4885 u14 14) u48 48) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z6892,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2843 117),Z7695,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z257,(R (R Z4034 u14 14) u78 78),Z257,Z257⟩,⟨(R u96 Z1210 96),Z5752,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2040,(R (R Z7026 u64 64) u104 104),Z2040,Z2040⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z518 u27 27),(R Z4486 u48 48),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1388 91),Z6242,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7197,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,(R u96 Z3305 96)⟩,⟨⟨(R u65 Z843 65),(R (R Z4763 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1588 96),(R Z6566 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2689,Z7459,Z2689,Z2689⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R (R Z4901 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u117 Z1903 117),Z6921,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2903,(R Z7767 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z323,(R Z4078 u79 79),Z323,Z323⟩,⟨(R u57 Z1242 57),Z6010,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z7071,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3097⟩,⟨⟨(R u68 Z577 68),(R Z4596 u48 48),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6334 u110 110),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u109 Z2439 109),(R Z7271 u64 64),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3357⟩,⟨⟨(R Z915 u114 114),(R (R Z4783 u14 14) u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u96 Z1644 96),(R Z6666 u104 104),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2729 53),(R Z7488 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,(R Z5131 u48 48),Z1134,Z1134⟩,⟨Z1957,(R Z6953 u104 104),Z1957,Z1957⟩,⟨(R u121 Z2934 121),(R Z7821 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4166 u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1307,Z6082,Z1307,Z1307⟩,⟨Z2225,Z7128,Z2225,Z2225⟩,Z3199⟩,⟨⟨Z708,(R Z4683 u114 114),Z708,Z708⟩,⟨(R Z1495 u125 125),Z6422,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7305,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3417⟩,⟨⟨Z970,(R (R (R Z4820 u14 14) u78 78) u114 114),Z970,Z970⟩,⟨(R u1 Z1663 1),(R Z6742 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2753,(R Z7546 u104 104),Z2753,Z2753⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R Z4856 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1803,(R Z6857 u104 104),Z1803,Z1803⟩,⟨(R u53 Z2809 53),(R Z7659 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4006 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1180,(R Z5693 u114 114),Z1180,Z1180⟩,⟨Z2018,Z7001,Z2018,Z2018⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z464 u42 42),Z4298,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1373 91),Z6170,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2279 106),Z7179,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3259 u125 125)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R (R Z4747 u14 14) u78 78) u79 79),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1544,(R Z6518 u110 110),Z1544,Z1544⟩,⟨Z2661,Z7423,Z2661,Z2661⟩,Z3496⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1087,Z1087⟩,⟨(R u4 Z1836 4),Z6901,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2847 117),(R Z7720 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4040 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1216 96),(R (R Z5839 u48 48) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2053,(R Z7036 u64 64),Z2053,Z2053⟩,Z3072⟩,⟨⟨Z546,Z4502,Z546,Z546⟩,⟨(R u91 Z1392 91),Z6266,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2419,(R Z7209 u104 104),Z2419,Z2419⟩,(R u96 Z3309 96)⟩,⟨⟨Z875,(R (R Z4767 u14 14) u78 78),Z875,Z875⟩,⟨(R u91 Z1597 91),(R Z6606 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2698,(R Z7467 u64 64),Z2698,Z2698⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3866,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1120,(R Z4975 u79 79),Z1120,Z1120⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6929,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R Z2909 u104 104),(R (R Z7786 u64 64) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4094 u48 48) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1271 121),Z6030,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,(R Z7081 u64 64),Z2193,Z2193⟩,Z3101⟩,⟨⟨(R u68 Z586 68),Z4610,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,Z6350,Z1450,Z1450⟩,⟨Z2486,(R Z7281 u104 104),Z2486,Z2486⟩,Z3375⟩,⟨⟨(R Z938 u27 27),(R (R Z4790 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 Z1648 96),(R Z6694 u110 110),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u53 Z2736 53),Z7512,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3973 u14 14) u78 78) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,Z5264,Z1151,Z1151⟩,⟨(R Z1973 u104 104),(R Z6965 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7832 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u68 Z371 68),Z4182,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,Z6102,Z1317,Z1317⟩,⟨(R Z2236 u105 105),Z7135,(R Z2236 u105 105),(R Z2236 u105 105)⟩,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z712,Z4698,Z712,Z712⟩,⟨(R Z1499 u125 125),(R Z6434 u110 110),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3424⟩,⟨⟨(R u4 Z980 4),(R (R Z4824 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1698 65),(R Z6763 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2757 53),(R Z7560 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4843 u14 14) u78 78) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z1743 106),(R Z6800 u104 104),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2762 53),(R Z7587 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z3982 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,Z5368,Z1158,Z1158⟩,⟨Z1978,Z6980,Z1978,Z1978⟩,⟨(R u57 Z2951 57),(R (R Z7842 u64 64) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4230 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,Z6122,Z1329,Z1329⟩,⟨Z2242,(R Z7151 u64 64),Z2242,Z2242⟩,(R Z3233 u64 64)⟩,⟨⟨Z717,Z4722,Z717,Z717⟩,⟨Z1518,(R Z6470 u104 104),Z1518,Z1518⟩,⟨Z2613,Z7367,Z2613,Z2613⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R (R Z4871 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,(R Z6872 u104 104),Z1815,Z1815⟩,⟨(R u53 Z2820 53),(R Z7681 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4016 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1189,Z5699,Z1189,Z1189⟩,⟨(R Z2025 u104 104),Z7009,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z487 u78 78),Z4386,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1378 91),Z6202,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2285,(R Z7187 u64 64),Z2285,Z2285⟩,(R u96 Z3297 96)⟩,⟨⟨(R u96 Z803 96),(R (R Z4752 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1569,(R Z6545 u104 104),Z1569,Z1569⟩,⟨Z2668,(R Z7438 u104 104),Z2668,Z2668⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨Z1100,(R (R Z4894 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u68 Z1854 68),Z6908,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2878,(R Z7740 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z281,(R (R Z4045 u14 14) u78 78),Z281,Z281⟩,⟨(R u96 Z1222 96),Z5974,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2176 106),Z7051,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3086⟩,⟨⟨(R u4 Z557 4),(R Z4526 u48 48),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6302,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u109 Z2428 109),(R Z7247 u64 64),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3323⟩,⟨⟨Z888,(R (R Z4775 u14 14) u78 78),Z888,Z888⟩,⟨(R u96 Z1637 96),Z6634,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2715 u114 114),(R Z7476 u104 104),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1125,(R Z5025 u79 79),Z1125,Z1125⟩,⟨Z1929,Z6936,Z1929,Z1929⟩,⟨(R u57 Z2918 57),Z7800,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4120 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),Z6054,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,(R Z7106 u64 64),Z2204,Z2204⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z599,(R Z4654 u48 48),Z599,Z599⟩,⟨Z1473,(R Z6377 u104 104),Z1473,Z1473⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7292 u64 64),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3384⟩,⟨⟨(R u91 Z945 91),(R (R Z4796 u14 14) u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u96 Z1653 96),Z6722,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2742 117),(R Z7525 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R (R Z4847 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1768,(R Z6828 u64 64),Z1768,Z1768⟩,⟨(R u117 Z2783 117),(R Z7611 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3987 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,Z5538,Z1163,Z1163⟩,⟨Z1988,Z6990,Z1988,Z1988⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u65 Z421 65),Z4246,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z6138,Z1337,Z1337⟩,⟨(R Z2267 u48 48),(R (R Z7162 u64 64) u104 104),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3243⟩,⟨⟨Z721,(R (R (R Z4737 u14 14) u78 78) u79 79),Z721,Z721⟩,⟨(R u96 Z1530 96),(R Z6490 u64 64),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2639,(R Z7396 u64 64),Z2639,Z2639⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R Z4875 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),(R Z6882 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2834 117),Z7688,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4028 u14 14) u78 78) u114 114),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1203 u32 32),Z5743,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2029,(R Z7021 u64 64),Z2029,Z2029⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z514 u27 27),Z4418,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1385 91),Z6226,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7193,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3302⟩,⟨⟨(R u1 Z814 1),(R (R Z4759 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1583 96),Z6557,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2679,Z7450,Z2679,Z2679⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3839,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R (R Z4898 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1871,(R Z6916 u64 64),Z1871,Z1871⟩,⟨Z2892,(R (R Z7758 u64 64) u104 104),Z2892,Z2892⟩⟩,⟨⟨Z302,(R Z4054 u79 79),Z302,Z302⟩,⟨(R u96 Z1228 96),Z5998,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z7066,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,Z3093⟩,⟨⟨(R u4 Z564 4),Z4542,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6322,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2433,Z7262,Z2433,Z2433⟩,Z3352⟩,⟨⟨Z911,(R (R Z4780 u14 14) u78 78),Z911,Z911⟩,⟨(R u96 Z1641 96),(R Z6654 u104 104),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2721 53),(R (R Z7485 u64 64) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,(R (R Z5044 u79 79) u114 114),Z1129,Z1129⟩,⟨Z1937,Z6943,Z1937,Z1937⟩,⟨(R u57 Z2929 57),(R (R Z7814 u64 64) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4142,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z6074,Z1300,Z1300⟩,⟨Z2222,(R Z7122 u104 104),Z2222,Z2222⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4678 u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1481,(R Z6398 u64 64),Z1481,Z1481⟩,⟨(R (R Z2506 u104 104) u110 110),Z7300,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3412⟩,⟨⟨(R u91 Z958 91),(R (R Z4815 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u96 Z1657 96),(R Z6730 u64 64),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u117 Z2748 117),(R Z7530 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4853 u14 14) u78 78) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1788,Z6843,Z1788,Z1788⟩,⟨(R Z2805 u114 114),(R Z7642 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3996 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1177,(R Z5657 u114 114),Z1177,Z1177⟩,⟨Z2001,Z6998,Z2001,Z2001⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z436 u105 105),Z4272,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u91 Z1368 91),Z6158,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2271 106),Z7173,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3256⟩,⟨⟨Z725,(R (R (R (R Z4744 u14 14) u48 48) u78 78) u79 79),Z725,Z725⟩,⟨(R u96 Z1537 96),Z6506,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2658,(R Z7405 u104 104),Z2658,Z2658⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4886 u14 14) u48 48) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),(R Z6895 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2844 117),(R Z7696 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z258,(R (R Z4036 u14 14) u78 78),Z258,Z258⟩,⟨Z1212,(R Z5798 u48 48),Z1212,Z1212⟩,⟨Z2046,(R Z7030 u64 64),Z2046,Z2046⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z529 91),(R Z4490 u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1389 91),Z6250,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R (R Z2370 u14 14) u42 42) u45 45) u48 48),Z7199,(R (R (R (R Z2370 u14 14) u42 42) u45 45) u48 48),(R (R (R (R Z2370 u14 14) u42 42) u45 45) u48 48)⟩,(R u96 Z3306 96)⟩,⟨⟨(R u65 Z845 65),(R (R Z4764 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1590 91),(R Z6577 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2690,(R Z7460 u64 64),Z2690,Z2690⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,(R (R Z4902 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6923,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R Z2906 u104 104),(R Z7768 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4080 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6014 u110 110),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z7072,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,Z3098⟩,⟨⟨(R u68 Z580 68),(R Z4598 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6338,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u109 Z2441 109),(R Z7272 u104 104),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3359⟩,⟨⟨(R Z916 u114 114),(R (R Z4785 u14 14) u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u96 Z1645 96),(R (R Z6670 u64 64) u104 104),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u53 Z2731 53),(R Z7495 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3627⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R Z5251 u48 48),Z1135,Z1135⟩,⟨Z1969,Z6957,Z1969,Z1969⟩,⟨(R u121 Z2936 121),(R (R Z7822 u64 64) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4170,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,(R Z6086 u110 110),Z1310,Z1310⟩,⟨Z2233,(R Z7131 u104 104),Z2233,Z2233⟩,(R (R Z3205 u110 110) u125 125)⟩,⟨⟨Z709,(R Z4690 u114 114),Z709,Z709⟩,⟨(R Z1496 u125 125),(R Z6425 u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7306 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3418⟩,⟨⟨(R u4 Z973 4),(R (R Z4821 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1674 1),(R Z6747 u64 64),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2754 53),(R Z7554 u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4857 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1805,(R Z6862 u64 64),Z1805,Z1805⟩,⟨(R u53 Z2810 53),(R Z7666 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4008 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1181,(R Z5694 u114 114),Z1181,Z1181⟩,⟨Z2020,(R Z7003 u104 104),Z2020,Z2020⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4302,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1374 91),Z6174,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2280 106),Z7181,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R Z3260 u125 125)⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z4748 u14 14) u78 78) u79 79),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R Z1551 u78 78),Z6526,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2662,(R Z7428 u104 104),Z2662,Z2662⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3809,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R (R Z4890 u14 14) u78 78) u114 114),Z1088,Z1088⟩,⟨(R u4 Z1837 4),Z6902,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2848 117),(R Z7721 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4041 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1217 96),(R Z5843 u48 48),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2054 u48 48),Z7038,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z548 4),Z4506,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1393 91),(R Z6270 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,(R Z7214 u64 64),Z2420,Z2420⟩,(R u96 Z3310 96)⟩,⟨⟨Z879,(R (R Z4768 u14 14) u78 78),Z879,Z879⟩,⟨(R u96 Z1633 96),(R Z6614 u110 110),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2709,(R Z7468 u104 104),Z2709,Z2709⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1121,(R (R Z4995 u48 48) u79 79),Z1121,Z1121⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6930,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R Z2910 u104 104),Z7794,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4098 u79 79) u114 114),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6034,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2194,Z7084,Z2194,Z2194⟩,Z3102⟩,⟨⟨(R u68 Z587 68),Z4618,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,Z6358,Z1469,Z1469⟩,⟨Z2487,(R (R Z7282 u64 64) u104 104),Z2487,Z2487⟩,Z3376⟩,⟨⟨Z940,(R (R (R Z4792 u14 14) u48 48) u78 78),Z940,Z940⟩,⟨(R u96 Z1649 96),(R (R Z6698 u64 64) u110 110),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2737 117),Z7513,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z3975 u14 14) u78 78) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1152,Z5267,Z1152,Z1152⟩,⟨(R (R Z1974 u104 104) u110 110),Z6969,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2946,(R (R Z7838 u104 104) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z372 68),Z4186,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1320,Z6106,Z1320,Z1320⟩,⟨(R Z2237 u105 105),(R Z7136 u64 64),(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R (R Z3209 u110 110) u125 125)⟩,⟨⟨Z713,Z4706,Z713,Z713⟩,⟨Z1500,Z6442,Z1500,Z1500⟩,⟨Z2576,(R Z7352 u64 64),Z2576,Z2576⟩,Z3425⟩,⟨⟨(R u4 Z982 4),(R (R Z4825 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1712,(R Z6778 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2758 53),(R Z7565 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29648 ok29648)
